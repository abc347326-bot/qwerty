"""Wayback Guessr v8

起動:
  pip install streamlit maxminddb
  # 同じ場所に置くファイル:
  #   ipinfo_lite.mmdb        （GeoIP。無くても動く）
  #   obscure_pool_curlie.txt （無名サイトプール。無くても動く）
  #   obscure_pool_tranco.txt （同上）
  streamlit run wayback_guessr_v8.py

v8 の変更（SNS共有）
- 終了画面にSNS共有ボタン（X / LINE / Facebook / Bluesky / Threads）を追加。
  スコア・称号・難易度・同じ問題への共有URL・#WaybackGuessr を含む文面で
  各SNSの投稿画面を開く。コピー用テキストも従来通り表示。
- サイドバーにも招待用の共有ボタンを追加（スコアなし、同じコードの問題へ）。
- 共有URLは環境変数 APP_PUBLIC_URL が必要。未設定だと相対URLになり
  LINE/Facebookのボタンは出ない（X等は文面のみで共有可能）。

v7 までの変更（無名サイトプール、GeoIP言語・重み付け、再検索
クールダウン、セッション別エラー履歴、段階拡大、早期打ち切り等）は
v7 ヘッダ参照。APP_ID は互換のため wbg5 のまま。
"""
from __future__ import annotations

import codecs
import html
import ipaddress
import inspect
import json
import logging
import math
import os
import hashlib
import uuid
import random
import re
import threading
import time
import traceback
import zlib
from collections import OrderedDict, deque
from concurrent.futures import Future, ThreadPoolExecutor, as_completed
from concurrent.futures import TimeoutError as FutureTimeout
from datetime import date, datetime, timedelta, timezone
from html.parser import HTMLParser
from pathlib import Path
from types import SimpleNamespace
from urllib.error import HTTPError, URLError
from urllib.parse import urlencode, urlparse
from urllib.request import Request, urlopen

import streamlit as st

try:
    import maxminddb
except ImportError:  # GeoIPなしでも動く（言語はlocale判定、重み付けは中立）
    maxminddb = None

# ───────────────────────── 設定 ─────────────────────────
APP_ID = "wbg5"
# 公開環境の環境変数 APP_PUBLIC_URL にデプロイ先URLを設定（末尾の / は不要）。
# 未設定時は相対URLを表示し、壊れたプレースホルダーURLを生成しない。
APP_PUBLIC_URL = os.getenv("APP_PUBLIC_URL", "").strip().rstrip("/")
# 同時アクセスがこの数を超えた場合、次ラウンドの先読みを停止
HIGH_TRAFFIC_SESSION_THRESHOLD = int(os.getenv("HIGH_TRAFFIC_SESSION_THRESHOLD", "30"))
USER_AGENT = "WaybackGuessr/8.0 (educational prototype)"
log = logging.getLogger("wayback_guessr")
CDX_API_URL = "https://web.archive.org/cdx/search/cdx"

ROUNDS = 5
MIN_YEAR = 1998
# 年が変わると同じコードでも出題年の分布が変わる（同一暦年内なら再現可能）
MAX_YEAR = date.today().year
MAX_POINTS = 5000
MIN_BYTES = 900            # 現代のページ用。古い年代は min_bytes_for_year() で緩める
MIN_TEXT_CHARS = 150        # 表示テキストの最小文字数

CDX_LIMIT = 250              # ワイルドカード1ページあたりの行数上限（旧1000。100ではトップ候補が切れる例あり）
CDX_TIMEOUT = 10             # 再試行しない。遅いクエリは捨てて並列の他で補う
CDX_MAX_BYTES = 512_000      # ワイルドカード応答の上限（旧4MB。limit=250なら実測で数十KB）
CDX_SEED_MAX_BYTES = 65_536  # seed（limit=1）応答の上限（実測は約130バイト）
CDX_PAGE_SIZE = 50           # 500は1クエリが重くタイムアウトする（実測）。50を並列に引く
SEED_DOMAINS_PER_STAGE = 6   # 段階ごとに問い合わせるseed枠の総数
POOL_CURLIE_PER_STAGE = 3    # うちCurlieプール（実測命中率89%）
POOL_TRANCO_PER_STAGE = 1    # うちTrancoプール（実測命中率44%、現代寄りの補完）
# 残り（2件）は有名seed。プールファイルが無ければ有名seedで埋める
WILD_PAGES_PER_STAGE = 4     # 段階ごとに引くワイルドカードのページ数
ENOUGH_TOP_ROWS = 12         # トップページ候補がこれだけ集まればページ引きを早期打ち切り
VALIDATE_MIN_CANDIDATES = 4  # 候補がこれだけ集まれば検証に進む（全滅したら次の段階へ）
BATCH_SIZE = 8               # 並列に検証する候補数（seed/ワイルドカード交互）
HTML_TIMEOUT = 8
MAX_HTML_BYTES = 1_000_000
BATCH_TIMEOUT = HTML_TIMEOUT * 2 + 4
STAGE_DEADLINE = 16          # 1段階のCDX収集の上限（秒）。超えたら集まった分で進む
MAX_ATTEMPTS = 4             # 1回の中で3段階まで窓を広げるので、試行回数は少なめ
YEAR_STICKY_ATTEMPTS = 3     # この回数までは同じ正解年で粘り、以降は±3年ずらす
JOB_DEADLINE = 90            # 1問あたりの探索上限（秒）
RESEARCH_COOLDOWN_SEC = float(os.getenv("RESEARCH_COOLDOWN_SEC", "7"))  # 再検索はこの秒数に1回まで
GEO_SUFFIX_BOOST = 4.0       # アクセス元の国のサフィックス（*.co.jp等）の重み倍率
GEO_SEED_BOOST = 3.0         # アクセス元の国のseedドメインの重み倍率

MAX_CONCURRENT_HTTP = 16    # 全セッション合計の同時接続上限
FETCH_WORKERS = 12  # seed 6 + ワイルドカード 4 を同時進行させるため
JOB_WORKERS = 16
CACHE_MAX_ENTRIES = 300
CACHE_TTL = 24 * 3600
PAGES_TTL = 7 * 24 * 3600
DAILY_JOB_TTL = 48 * 3600
DAILY_MAX_ENTRIES = 100
RETRY_CODES = {429, 500, 502, 503, 504}

# 候補は2階層ドメイン（公開サフィックス）のみ。
# 単一TLD全体（*.com / *.jp / *.fi 等）の検索は CDX が403で拒否する（実測）。
# ここに単一TLDを足してはいけない。重みはインデックスの厚さの目安。
WEIGHTED_SUFFIXES = [
    ("co.jp", 4), ("ne.jp", 1), ("or.jp", 1), ("ac.jp", 1), ("go.jp", 1),
    ("co.uk", 3), ("org.uk", 2), ("ac.uk", 1), ("gov.uk", 1),
    ("com.au", 3), ("net.au", 1), ("org.au", 1), ("edu.au", 1), ("gov.au", 1),
    ("co.nz", 1), ("org.nz", 1), ("govt.nz", 1),
    ("com.br", 2), ("org.br", 1), ("gov.br", 1),
    ("co.kr", 2), ("or.kr", 1), ("ac.kr", 1), ("go.kr", 1),
    ("com.tw", 1), ("org.tw", 1), ("edu.tw", 1),
    ("com.cn", 2), ("org.cn", 1), ("edu.cn", 1),
    ("co.in", 2), ("com.in", 1), ("org.in", 1), ("ac.in", 1),
    ("co.za", 1), ("org.za", 1),
    ("com.mx", 1), ("org.mx", 1),
    ("com.sg", 1), ("org.sg", 1),
    ("com.hk", 1), ("org.hk", 1),
    ("com.my", 1), ("org.my", 1),
    ("co.id", 1), ("or.id", 1), ("ac.id", 1),
    ("co.th", 1), ("ac.th", 1),
    ("com.vn", 1),
    ("com.ph", 1), ("org.ph", 1),
    ("com.tr", 1), ("org.tr", 1),
    ("co.il", 1), ("org.il", 1),
    ("com.pl", 1), ("org.pl", 1),
    ("com.ar", 1), ("org.ar", 1),
    ("com.co", 1), ("org.co", 1),
]

# ───────────────────── ドメイン一覧 ─────────────────────
# 「ドメイン 初出年」。初出年より前の年が出題されたとき、そのドメインは候補から外す（無駄打ち防止）。
# 初出年はおおよその目安で、外れていても害はない（キャプチャが無ければ空振りするだけ）。
DOMAIN_SEEDS = """
yahoo.com 1996
cnn.com 1996
nytimes.com 1996
washingtonpost.com 1996
usatoday.com 1996
time.com 1996
newsweek.com 1998
forbes.com 1996
npr.org 1996
pbs.org 1996
salon.com 1996
theonion.com 1996
wired.com 1996
cnet.com 1996
zdnet.com 1996
slashdot.org 1998
weather.com 1996
mapquest.com 1996
expedia.com 1996
travelocity.com 1996
monster.com 1996
nationalgeographic.com 1996
discovery.com 1996
bbc.co.uk 1997
guardian.co.uk 1998
telegraph.co.uk 1997
ox.ac.uk 1996
cam.ac.uk 1996
parliament.uk 1997
spiegel.de 1998
zeit.de 1996
lemonde.fr 1997
lefigaro.fr 1998
elpais.com 1996
corriere.it 1997
repubblica.it 1997
abc.net.au 1997
smh.com.au 1999
nzherald.co.nz 1998
cbc.ca 1996
theglobeandmail.com 1999
lenta.ru 1999
rambler.ru 1997
sina.com.cn 1998
sohu.com 1998
naver.com 1999
daum.net 1999
mit.edu 1996
stanford.edu 1996
harvard.edu 1996
berkeley.edu 1996
cmu.edu 1996
nasa.gov 1996
whitehouse.gov 1996
cdc.gov 1997
nih.gov 1996
noaa.gov 1996
si.edu 1997
loc.gov 1996
archive.org 1996
w3.org 1996
ietf.org 1996
eff.org 1996
gnu.org 1996
kernel.org 1997
debian.org 1997
freebsd.org 1996
mozilla.org 1998
python.org 1997
perl.org 1998
php.net 1998
sourceforge.net 1999
tucows.com 1997
download.com 1997
apple.com 1996
microsoft.com 1996
ibm.com 1996
intel.com 1996
oracle.com 1996
sun.com 1996
adobe.com 1996
macromedia.com 1996
netscape.com 1996
opera.com 1997
real.com 1996
winamp.com 1998
aol.com 1996
lycos.com 1996
excite.com 1996
geocities.com 1997
tripod.com 1997
angelfire.com 1997
hotmail.com 1997
google.com 1998
amazon.com 1998
ebay.com 1998
craigslist.org 1996
netflix.com 1998
paypal.com 1999
blogger.com 1999
livejournal.com 1999
napster.com 1999
wikipedia.org 2001
myspace.com 2003
linkedin.com 2003
skype.com 2003
wordpress.org 2003
flickr.com 2004
facebook.com 2004
reddit.com 2005
youtube.com 2005
twitter.com 2006
dropbox.com 2007
tumblr.com 2007
github.com 2008
stackoverflow.com 2008
spotify.com 2008
pinterest.com 2010
instagram.com 2010
imdb.com 1996
espn.com 1998
nba.com 1996
nfl.com 1996
mlb.com 1998
fifa.com 1998
mtv.com 1996
billboard.com 1998
rollingstone.com 1998
ign.com 1998
gamespot.com 1996
gamefaqs.com 1998
blizzard.com 1998
ea.com 1996
idsoftware.com 1996
valvesoftware.com 1999
starwars.com 1998
pokemon.com 1998
lego.com 1996
mattel.com 1997
hasbro.com 1998
marvel.com 1998
cartoonnetwork.com 1998
disney.com 1996
nintendo.com 1998
sega.com 1998
sony.com 1996
nike.com 1996
walmart.com 1998
target.com 1998
bestbuy.com 1998
ikea.com 1998
toyota.com 1998
ford.com 1996
honda.com 1998
pepsi.com 1998
mcdonalds.com 1998
starbucks.com 1998
sony.co.jp 1996
toyota.co.jp 1996
honda.co.jp 1996
nissan.co.jp 1996
nintendo.co.jp 1998
sega.co.jp 1998
capcom.co.jp 1997
fujitsu.com 1996
nec.co.jp 1996
hitachi.co.jp 1996
toshiba.co.jp 1996
sharp.co.jp 1996
canon.co.jp 1996
panasonic.com 1998
softbank.co.jp 1998
nttdocomo.co.jp 1999
jal.co.jp 1996
ana.co.jp 1996
yahoo.co.jp 1997
excite.co.jp 1997
infoseek.co.jp 1997
goo.ne.jp 1999
nifty.com 1996
biglobe.ne.jp 1997
asahi.com 1996
yomiuri.co.jp 1996
mainichi.co.jp 1997
nikkei.com 1996
nhk.or.jp 1996
itmedia.co.jp 1999
impress.co.jp 1996
ascii.co.jp 1996
2ch.net 1999
hatena.ne.jp 2001
livedoor.com 2002
u-tokyo.ac.jp 1996
kyoto-u.ac.jp 1996
osaka-u.ac.jp 1996
titech.ac.jp 1996
keio.ac.jp 1996
waseda.jp 1998
kantei.go.jp 1996
mofa.go.jp 1996
cao.go.jp 1998
"""


def _load_domains():
    text = DOMAIN_SEEDS
    path = os.getenv("DOMAIN_LIST_PATH", "").strip()
    if path:
        try:
            with open(path, encoding="utf-8") as fh:
                text += "\n" + fh.read()
        except OSError as e:
            print("DOMAIN_LIST_PATH を読めません:", e, flush=True)
    out = {}
    for line in text.splitlines():
        parts = line.split("#")[0].split()
        if not parts:
            continue
        dom = parts[0].lower().removeprefix("www.")
        since = int(parts[1]) if len(parts) > 1 and parts[1].isdigit() else MIN_YEAR
        out[dom] = since
    return sorted(out.items())  # 並びを決定的にして、同じシードなら同じ抽選にする


DOMAINS = _load_domains()

DIFFICULTIES = {
    "easy": {"label": "かんたん", "label_en": "Easy", "scale": 5.0, "hints": 3, "hint_cost": 0.10},
    "normal": {"label": "ふつう", "label_en": "Normal", "scale": 3.5, "hints": 2, "hint_cost": 0.15},
    "hard": {"label": "むずかしい", "label_en": "Hard", "scale": 2.5, "hints": 0, "hint_cost": 0.0},
}
RANKS = [  # (最終スコア率の下限, 称号ja, 称号en)
    (0.75, "インターネット考古学者", "Internet Archaeologist"),
    (0.50, "Web文化研究家", "Web Culture Researcher"),
    (0.30, "レトロWeb探検家", "Retro Web Explorer"),
    (0.00, "新人ネット探検家", "Novice Net Explorer"),
]


def difficulty_label(key, lang):
    cfg = DIFFICULTIES[key]
    return cfg["label"] if lang == "ja" else cfg["label_en"]

CODE_ALPHABET = "ABCDEFGHJKLMNPQRSTUVWXYZ23456789"  # 紛らわしい文字を除外

# ───────────────────── 判定用パターン ─────────────────────
BAD_TITLE = re.compile(
    r"(404\s*not\s*found|403\s*forbidden|500\s*internal|502\s*bad\s*gateway|"
    r"503\s*service|wayback\s*machine|page\s*not\s*found|access\s*denied|"
    r"ドメイン.*取得|お探しのページ|account\s*suspended)", re.I)
BAD_TEXT = re.compile(
    r"(domain\s+(is\s+)?(for\s+sale|parked)|buy\s+this\s+domain|domain\s+may\s+be\s+for\s+sale|"
    r"このドメインは|ドメイン.{0,8}(売|取得|パーキング)|アクセスできません|"
    r"site\s+(is\s+)?(currently\s+)?(unavailable|suspended))", re.I)
UNSAFE = re.compile(
    r"(porn|xxx|hentai|escort|casino|gambl|poker|viagra|cialis|\bnude|\bsex|"
    r"アダルト|エロ|出会い系|無修正|カジノ|風俗|ギャンブル)", re.I)

# ───────────────── 日付の伏せ字化ルール ─────────────────
_Y = r"(?:19[89]\d|20[0-2]\d)"
_M = (r"(?:Jan(?:uary)?|Feb(?:ruary)?|Mar(?:ch)?|Apr(?:il)?|May|Jun(?:e)?|Jul(?:y)?|"
      r"Aug(?:ust)?|Sep(?:t(?:ember)?)?|Oct(?:ober)?|Nov(?:ember)?|Dec(?:ember)?)")
MASK_RULES = [(re.compile(p, re.I), r) for p, r in [
    (rf"((?:©|\(c\)|copyright|copr\.?)\s*(?:©|\(c\))?\s*){_Y}(?:\s*[-–~,]\s*{_Y})*", r"\1[XXXX]"),
    (r"(?:平成|令和|昭和)\s*(?:元|\d{1,2})\s*年", "[和暦]年"),
    (r"(?<![A-Za-z0-9])[HRS]\s*\d{1,2}\s*[./年]\s*\d{1,2}\s*[./月]\s*\d{1,2}\s*日?", "[日付]"),
    (rf"{_Y}\s*年", "[XXXX]年"),
    (rf"(?<!\d){_Y}\s*[/.\-]\s*\d{{1,2}}(?:\s*[/.\-]\s*\d{{1,2}})?(?!\d)", "[XXXX/XX]"),
    (rf"(?<!\d)\d{{1,2}}\s*[/.\-]\s*\d{{1,2}}\s*[/.\-]\s*{_Y}(?!\d)", "[XX/XX/XXXX]"),
    (rf"\b{_M}\.?\s+(?:\d{{1,2}}(?:st|nd|rd|th)?,?\s+)?{_Y}\b", "[Date XXXX]"),
    (rf"\b\d{{1,2}}(?:st|nd|rd|th)?\s+{_M}\.?,?\s+{_Y}\b", "[Date XXXX]"),
    (rf"((?:updated?|last\s+modified|posted|since|est\.?|更新|作成|開設)\W{{0,8}}){_Y}\b", r"\1[XXXX]"),
]]


def mask_visible_dates(text: str) -> str:
    for pat, repl in MASK_RULES:
        text = pat.sub(repl, text)
    return text


# ───────────────── 無名サイトプール（Curlie中心＋Tranco少量） ─────────────────
def _load_pool(env_name, filename):
    """プールファイルを読み込む。無ければ空タプル（有名seedのみで動く）。"""
    candidates = []
    env = os.getenv(env_name, "").strip()
    if env:
        candidates.append(Path(env))
    here = Path(globals().get("__file__", "wayback_guessr_v7.py")).resolve().parent
    candidates += [here / filename, Path.cwd() / filename]
    path = next((p for p in candidates if p.is_file()), None)
    if path is None:
        log.warning("obscure pool not found: %s (set %s or place it next to the script)",
                    filename, env_name)
        return ()
    try:
        domains = [line.strip().lower() for line in path.read_text(encoding="utf-8").splitlines()]
    except OSError as e:
        log.warning("obscure pool read failed: %s: %s", path, e)
        return ()
    return tuple(d for d in domains if d and not d.startswith("#"))


POOL_CURLIE = _load_pool("POOL_CURLIE_PATH", "obscure_pool_curlie.txt")
POOL_TRANCO = _load_pool("POOL_TRANCO_PATH", "obscure_pool_tranco.txt")


# ───────────────── UI言語（ja/en） ─────────────────
TEXT = {
    "ja": {
        "hero_sub": "過去のWebサイトを観察して、アーカイブされた年代を当てよう。",
        "public_url_warn": "共有URLの公開ドメインが未設定です。デプロイ環境の環境変数 APP_PUBLIC_URL に https://公開ドメイン を設定してください。",
        "game_status": "🎮 ゲーム状況", "round": "ラウンド", "total_score": "合計スコア",
        "points": "{n:,} 点",
        "difficulty_line": "難易度：{label}　/　ヒント {hints} 回（1回 −{pct}%）",
        "game_code": "ゲームコード",
        "same_code": "同じコードなら同じ出題年と抽選条件です（国による重み付け・混雑時の早期打ち切り・Wayback側の変動で候補が変わることがあります）。共有URL：{url}",
        "daily": "デイリーチャレンジ：{day}（日付ごとに全員共通）",
        "restart_same": "🔁 同じコードでやり直す", "new_game": "🎲 新しいゲーム",
        "code_input": "ゲームコード（空欄でランダム）", "difficulty": "難易度",
        "start_with_code": "このコードで開始",
        "language": "言語 / Language",
        "geo": "アクセス元の国：{country}（抽選の重み付けに反映）",
        "geo_unknown": "アクセス元の国：不明（重み付けは中立）",
        "game_over": "🏁 ゲーム終了", "final_score": "最終スコア：{score:,} / {max:,} 点",
        "rank": "称号：{rank}", "share_text": "シェア用テキスト",
        "share_line": "Wayback Guessr {score:,}/{max:,}点（{label}）称号「{rank}」\n同じ問題に挑戦 → {url}\n#WaybackGuessr",
        "share_sns": "SNSで共有", "share_invite": "この問題を共有",
        "invite_line": "Wayback Guessr🕰️ 過去のWebサイトを見て、保存された年代を当てるゲーム。同じ問題に挑戦 → {url}\n#WaybackGuessr",
        "play_again_new": "もう一度プレイ（新しいコード）",
        "searching": "アーカイブを検索中…", "search_done": "出題ページを取得しました！",
        "search_failed": "条件に合うアーカイブが見つかりませんでした",
        "not_found": "条件に合うアーカイブが見つかりませんでした。",
        "research_info": "再検索すると、別の基準日・ドメイン区分・期間で試します。",
        "diag_log": "診断ログ（このセッションのCDX通信エラー）",
        "no_errors": "このセッションではCDXの通信エラーは記録されていません（応答は返ったが、条件に合う候補が無かった可能性があります）。",
        "research": "再検索",
        "research_wait": "再検索は{cool:.0f}秒に1回までです（あと{wait:.0f}秒）",
        "question": "このWebサイトが保存されたのは何年でしょう？",
        "question_caption": "デザイン、文章、画像、サービス内容、当時の流行などから推理してください。（出題ページはJS無効の隔離表示です。古いページは画像やCSSが欠けることがあります）",
        "guess": "保存された年を予想してください",
        "hint_button": "💡 ヒントを見る（残り {left} 回 / −{pct}%）",
        "answer": "回答する", "result": "結果発表",
        "your_guess": "あなたの予想", "correct": "正解", "this_score": "今回の得点",
        "year_suffix": "{y}年", "exact": "🎯 完全正解！", "diff": "正解との差は {n} 年です。",
        "hint_adjust": "基本点 {base:,} × ヒント補正 {mult:.2f}（ヒント {n} 回使用）",
        "site_name": "**対象サイト名：** {v}", "original_url": "**元URL：** {v}",
        "saved_at": "**保存日時：** {v}",
        "period": "**検索期間：** {period}（{attempt}回目）",
        "open_archive": "[🔓 アーカイブを別タブで開く]({url})",
        "final_result": "最終結果を見る →", "next_round": "次のラウンドへ →",
        "footer": "v8.0 | CDX の length は圧縮済みアーカイブ記録のサイズで、HTML本文の厳密なサイズとは一致しません。無名サイト候補: With content from Curlie.org (CC BY 3.0) / Tranco。",
        "progress_preparing": "検索の準備中…",
        "progress_waiting": "ラウンド {n} の確定を待機中…",
        "progress_searching": "アーカイブを検索中…（{attempt}/{max}回目・窓 {win} / .{suffix} + seed）",
        "progress_fetching": "候補ページを取得中…（{count}件 / {attempt}/{max}回目・窓 {win}）",
        "win_full": "その年全体", "win_days": "基準日±{half}日",
        "period_label": "基準日 {pivot} / 窓 {win}（.{suffix} + seed）",
        "hint_domain": "ドメイン", "hint_domain_text": "このサイトのドメインは「{tld}」系です。",
        "hint_era": "おおよその年代", "hint_era_text": "保存されたのは {lo}〜{hi} 年のどこかです。",
        "hint_narrow": "さらに絞り込み", "hint_narrow_text": "保存されたのは {lo}〜{hi} 年の範囲です。",
        "hist_round": "ラウンド", "hist_site": "対象サイト名", "hist_guess": "予想年",
        "hist_correct": "正解年", "hist_error": "誤差", "hist_hints": "ヒント", "hist_points": "得点",
        "hist_year": "{y}年", "hist_diff": "{n}年",
    },
    "en": {
        "hero_sub": "Look at a website from the past and guess the year it was archived.",
        "public_url_warn": "The public domain for share URLs is not set. Set APP_PUBLIC_URL to https://your-domain in the deployment environment.",
        "game_status": "🎮 Game status", "round": "Round", "total_score": "Total score",
        "points": "{n:,} pts",
        "difficulty_line": "Difficulty: {label} / {hints} hints (−{pct}% each)",
        "game_code": "Game code",
        "same_code": "The same code gives the same target years and draw conditions (candidates may differ by country weighting, early cutoff under congestion, or Wayback changes). Share URL: {url}",
        "daily": "Daily challenge: {day} (same for everyone today)",
        "restart_same": "🔁 Restart with same code", "new_game": "🎲 New game",
        "code_input": "Game code (blank = random)", "difficulty": "Difficulty",
        "start_with_code": "Start with this code",
        "language": "言語 / Language",
        "geo": "Your country: {country} (reflected in draw weighting)",
        "geo_unknown": "Your country: unknown (neutral weighting)",
        "game_over": "🏁 Game over", "final_score": "Final score: {score:,} / {max:,}",
        "rank": "Title: {rank}", "share_text": "Share text",
        "share_line": "Wayback Guessr {score:,}/{max:,} ({label}) Title: {rank}\nTry the same questions → {url}\n#WaybackGuessr",
        "share_sns": "Share on SNS", "share_invite": "Share these questions",
        "invite_line": "Wayback Guessr🕰️ Guess the year an archived website was saved. Try the same questions → {url}\n#WaybackGuessr",
        "play_again_new": "Play again (new code)",
        "searching": "Searching the archive…", "search_done": "Got a page!",
        "search_failed": "No matching archive found",
        "not_found": "No matching archive found.",
        "research_info": "Re-searching tries a different reference date, domain group, and window.",
        "diag_log": "Diagnostics (CDX errors in this session)",
        "no_errors": "No CDX communication errors recorded in this session (responses arrived, but no candidate matched).",
        "research": "Re-search",
        "research_wait": "Re-search is limited to once per {cool:.0f}s ({wait:.0f}s left)",
        "question": "In what year was this website archived?",
        "question_caption": "Use the design, text, images, services, and trends of the time. (The page is shown isolated with JS disabled; old pages may miss images or CSS.)",
        "guess": "Guess the year it was archived",
        "hint_button": "💡 Show hint ({left} left / −{pct}%)",
        "answer": "Answer", "result": "Result",
        "your_guess": "Your guess", "correct": "Correct", "this_score": "Points",
        "year_suffix": "{y}", "exact": "🎯 Exactly right!", "diff": "Off by {n} years.",
        "hint_adjust": "Base {base:,} × hint factor {mult:.2f} ({n} hints used)",
        "site_name": "**Site:** {v}", "original_url": "**Original URL:** {v}",
        "saved_at": "**Archived at:** {v}",
        "period": "**Search window:** {period} (attempt {attempt})",
        "open_archive": "[🔓 Open the archive in a new tab]({url})",
        "final_result": "See final result →", "next_round": "Next round →",
        "footer": "v8.0 | CDX length is the compressed archive record size, not the exact HTML size. Obscure-site pool: With content from Curlie.org (CC BY 3.0) / Tranco.",
        "progress_preparing": "Preparing search…",
        "progress_waiting": "Waiting for round {n} to be decided…",
        "progress_searching": "Searching the archive… (attempt {attempt}/{max}, window {win} / .{suffix} + seed)",
        "progress_fetching": "Fetching candidate pages… ({count} candidates / attempt {attempt}/{max}, window {win})",
        "win_full": "full year", "win_days": "reference date ±{half}d",
        "period_label": "Reference date {pivot} / window {win} (.{suffix} + seed)",
        "hint_domain": "Domain", "hint_domain_text": "This site's domain is a “{tld}” domain.",
        "hint_era": "Rough era", "hint_era_text": "It was archived sometime in {lo}–{hi}.",
        "hint_narrow": "Narrower", "hint_narrow_text": "It was archived in {lo}–{hi}.",
        "hist_round": "Round", "hist_site": "Site", "hist_guess": "Guess",
        "hist_correct": "Correct", "hist_error": "Off by", "hist_hints": "Hints", "hist_points": "Points",
        "hist_year": "{y}", "hist_diff": "{n} yr",
    },
}


def tr(lang, key, **kw):
    text = TEXT.get(lang, TEXT["ja"]).get(key, TEXT["ja"].get(key, key))
    return text.format(**kw) if kw else text


def _win_label(half, lang):
    return tr(lang, "win_full") if half is None else tr(lang, "win_days", half=half)


def format_progress(progress, lang):
    """job.progress は言語非依存のタプルで持ち、表示時に言語化する。"""
    if isinstance(progress, str):
        return progress
    kind = progress[0]
    if kind == "preparing":
        return tr(lang, "progress_preparing")
    if kind == "waiting_round":
        return tr(lang, "progress_waiting", n=progress[1])
    if kind == "searching":
        _, attempt, half, suffix = progress
        return tr(lang, "progress_searching", attempt=attempt, max=MAX_ATTEMPTS,
                  win=_win_label(half, lang), suffix=suffix)
    if kind == "fetching":
        _, count, attempt, half = progress
        return tr(lang, "progress_fetching", count=count, attempt=attempt, max=MAX_ATTEMPTS,
                  win=_win_label(half, lang))
    return str(progress)


def format_period(q, lang):
    info = q.get("period_info")
    if not info:
        return q.get("period", "")
    pivot, half, suffix = info
    return tr(lang, "period_label", pivot=pivot, win=_win_label(half, lang), suffix=suffix)


def hint_text(hint, lang):
    if isinstance(hint, (list, tuple)):  # 旧形式（ラベル, 本文）
        return hint[0], hint[1]
    kind = hint["kind"]
    if kind == "domain":
        return tr(lang, "hint_domain"), tr(lang, "hint_domain_text", tld=hint["tld"])
    if kind == "era":
        return tr(lang, "hint_era"), tr(lang, "hint_era_text", lo=hint["lo"], hi=hint["hi"])
    return tr(lang, "hint_narrow"), tr(lang, "hint_narrow_text", lo=hint["lo"], hi=hint["hi"])


# ───────────────── GeoIP（国判定と重み付け） ─────────────────
# 国コード -> 優遇するseedドメインのTLD（未登録の国は自国ccTLDを優遇）
COUNTRY_SEED_TLDS = {
    "US": ("com", "org", "edu", "gov", "net"),
    "GB": ("uk",), "JP": ("jp",), "AU": ("au",), "NZ": ("nz",), "CA": ("ca",),
    "DE": ("de",), "FR": ("fr",), "ES": ("es",), "IT": ("it",), "NL": ("nl",),
    "BR": ("br",), "KR": ("kr",), "TW": ("tw",), "CN": ("cn",), "IN": ("in",),
    "SG": ("sg",), "HK": ("hk",), "MY": ("my",), "ID": ("id",), "TH": ("th",),
    "VN": ("vn",), "PH": ("ph",), "TR": ("tr",), "IL": ("il",), "PL": ("pl",),
    "AR": ("ar",), "CO": ("co",), "MX": ("mx",), "ZA": ("za",), "IE": ("ie",),
    "CH": ("ch",), "AT": ("at",), "SE": ("se",), "NO": ("no",), "FI": ("fi",),
    "DK": ("dk",), "BE": ("be",), "RU": ("ru",),
}


def geo_profile(country):
    """国コードから言語と重み付けを作る。country=None は中立。"""
    if not country:
        return {"country": None, "lang": "ja", "suffix_boost": {}, "seed_tld_boost": {}}
    cc = country.upper()
    suffix_cc = {"GB": "uk"}.get(cc, cc.lower())  # 国コードとccTLDがずれる国
    suffix_boost = {s: GEO_SUFFIX_BOOST for s, _ in WEIGHTED_SUFFIXES
                    if s.rsplit(".", 1)[-1] == suffix_cc}
    seed_tlds = COUNTRY_SEED_TLDS.get(cc, (cc.lower(),))
    return {
        "country": cc,
        "lang": "ja" if cc == "JP" else "en",
        "suffix_boost": suffix_boost,
        "seed_tld_boost": {t: GEO_SEED_BOOST for t in seed_tlds},
    }


NEUTRAL_PROFILE = geo_profile(None)


def _geoip_path():
    candidates = []
    env = os.getenv("GEOIP_MMDB_PATH", "").strip()
    if env:
        candidates.append(Path(env))
    here = Path(globals().get("__file__", "wayback_guessr_v6.py")).resolve().parent
    for name in ("ipinfo_lite.mmdb", "ipinfo_lite_0_uxd8.mmdb"):
        candidates += [here / name, Path.cwd() / name]
    return next((p for p in candidates if p.is_file()), None)


def _open_geo_reader():
    if maxminddb is None:
        return None
    path = _geoip_path()
    if path is None:
        log.warning("GeoIP MMDB not found (set GEOIP_MMDB_PATH or place ipinfo_lite.mmdb next to the script)")
        return None
    try:
        return maxminddb.open_database(str(path), mode=maxminddb.MODE_MMAP)
    except Exception as e:
        log.warning("GeoIP MMDB open failed: %s: %s", path, e)
        return None


def _public_ip(text):
    try:
        ip = ipaddress.ip_address((text or "").strip())
    except ValueError:
        return None
    return str(ip) if ip.is_global else None


def client_ip():
    """アクセス元IP。st.context.ip_address（1.45+）を優先し、無ければ
    プロキシ系ヘッダにフォールバックする（後者は信頼できるプロキシ配下のみ）。"""
    ctx = getattr(st, "context", None)
    if ctx is not None:
        ip = _public_ip(getattr(ctx, "ip_address", None))
        if ip:
            return ip
        headers = getattr(ctx, "headers", None) or {}
        try:
            forwarded = headers.get("x-forwarded-for") or headers.get("X-Forwarded-For")
            real = headers.get("x-real-ip") or headers.get("X-Real-Ip")
        except Exception:
            forwarded = real = None
        for candidate in ((forwarded or "").split(",")[0], real):
            ip = _public_ip(candidate)
            if ip:
                return ip
    return None


def detect_country(reader):
    ip = client_ip()
    if not ip or reader is None:
        return None
    try:
        record = reader.get(ip) or {}
    except Exception:
        return None
    return record.get("country_code") or None


def init_session_geo(session_state, reader):
    """初回だけ国判定し、session_state に国・言語・重み付けを保存する（IPは保存しない）。"""
    if "geo_profile" in session_state:
        return
    country = detect_country(reader)
    profile = geo_profile(country)
    lang = profile["lang"]
    if country is None:  # ローカル実行やMMDB無しではブラウザlocaleで言語だけ決める
        locale = getattr(getattr(st, "context", None), "locale", "") or ""
        lang = "ja" if str(locale).lower().startswith("ja") else "en"
    override = ""
    try:
        override = (st.query_params.get("lang", "") or "").lower()
    except Exception:
        pass
    if override in ("ja", "en"):
        lang = override
    session_state["geo_country"] = country
    session_state["geo_profile"] = profile
    session_state["lang"] = lang


def research_cooldown_remaining(session_state, now=None):
    """再検索できるまでの残り秒数（0なら可能）。"""
    now = time.time() if now is None else now
    last = max(session_state.get("last_search_at", 0) or 0,
               session_state.get("last_research_at", 0) or 0)
    return max(0.0, RESEARCH_COOLDOWN_SEC - (now - last)) if last else 0.0


def weighted_sample(rng, items, weights, k):
    """重み付き非復元抽選（指数レース法）。全て等重みなら rng.sample と同じ。"""
    if k >= len(items):
        return list(items)
    if all(w == weights[0] for w in weights):
        return rng.sample(items, k)
    keyed = sorted(zip(items, weights),
                   key=lambda iw: rng.random() ** (1.0 / iw[1]), reverse=True)
    return [item for item, _ in keyed[:k]]


# ───────────────── 共有ランタイム（キャッシュ等） ─────────────────
class TTLCache:
    """スレッドセーフな LRU + TTL キャッシュ（st.cache_data はワーカースレッドで使いにくいため自前）"""

    def __init__(self, ttl, max_entries):
        self.ttl, self.max = ttl, max_entries
        self._d: OrderedDict = OrderedDict()
        self._lock = threading.Lock()

    def get(self, key):
        with self._lock:
            item = self._d.get(key)
            if item is None:
                return None
            expires, value = item
            if expires < time.time():
                del self._d[key]
                return None
            self._d.move_to_end(key)
            return value

    def set(self, key, value, ttl=None):
        with self._lock:
            self._d[key] = (time.time() + (ttl or self.ttl), value)
            self._d.move_to_end(key)
            while len(self._d) > self.max:
                self._d.popitem(last=False)


def _make_runtime():
    return SimpleNamespace(
        gate=threading.BoundedSemaphore(MAX_CONCURRENT_HTTP),
        fetch_pool=ThreadPoolExecutor(FETCH_WORKERS, thread_name_prefix="wbg-fetch"),
        job_pool=ThreadPoolExecutor(JOB_WORKERS, thread_name_prefix="wbg-job"),
        cache=TTLCache(CACHE_TTL, CACHE_MAX_ENTRIES),
        daily_jobs=OrderedDict(),
        daily_plans=OrderedDict(),
        daily_lock=threading.Lock(),
        active_sessions={},
        sessions_lock=threading.Lock(),
        geo_reader=_open_geo_reader(),
    )


get_runtime = st.cache_resource(_make_runtime)
RT = get_runtime()  # メインスレッドで1回だけ生成され、以後は全セッションで共有される


# ───────────────────────── HTTP ─────────────────────────
class FetchError(Exception):
    pass


def _gunzip(data: bytes, limit):
    if data[:2] != b"\x1f\x8b":
        return data, False
    d = zlib.decompressobj(31)
    try:
        out = d.decompress(data, limit or 0)
    except zlib.error as e:
        raise FetchError(f"gzip: {e}") from e
    return out, bool(d.unconsumed_tail)


def http_get(url, timeout, max_bytes=None, retries=1):
    """(最終URL, Content-Type, 本文bytes, 途中で切れたか)。429/5xxは指数バックオフで再試行。"""
    err, retry_after, err_detail = None, None, ""
    for attempt in range(retries + 1):
        try:
            with RT.gate:
                req = Request(url, headers={"User-Agent": USER_AGENT, "Accept-Encoding": "gzip"})
                with urlopen(req, timeout=timeout) as res:
                    wire = res.read(max_bytes) if max_bytes else res.read()
                    final_url = res.geturl()
                    ctype = res.headers.get("Content-Type", "")
            body, cut = _gunzip(wire, max_bytes)
            return final_url, ctype, body, cut or bool(max_bytes and len(wire) >= max_bytes)
        except HTTPError as e:
            err = e
            try:
                detail = e.read(512).decode("utf-8", "replace")
                detail = " ".join(re.sub(r"<[^>]+>", " ", detail).split())
            except Exception:
                detail = ""
            err_detail = f"HTTP {e.code} {detail}".strip()
            if e.code not in RETRY_CODES:
                break
            retry_after = e.headers.get("Retry-After") if e.headers else None
        except FetchError:
            raise
        except (URLError, TimeoutError, OSError) as e:
            err = e
        if attempt < retries:
            delay = min(4.0, 0.8 * 2 ** attempt)
            if retry_after and retry_after.isdigit():
                delay = min(5.0, float(retry_after))
            time.sleep(delay + random.random() * 0.3)
    raise FetchError(err_detail or str(err))


# ───────────────────── 文字コード判定 ─────────────────────
ENC_ALIASES = {"shift_jis": "cp932", "shift-jis": "cp932", "x-sjis": "cp932", "sjis": "cp932",
               "windows-31j": "cp932", "iso-8859-1": "cp1252", "euc_jp": "euc-jp", "x-euc-jp": "euc-jp"}


def decode_html(raw: bytes, content_type: str = "", truncated: bool = False) -> str:
    declared = []
    if raw.startswith(codecs.BOM_UTF8):
        declared.append("utf-8-sig")
    m = re.search(r"charset=([^\s;\"']+)", content_type, re.I)
    if m:
        declared.append(m.group(1))
    m = re.search(rb"charset\s*=\s*[\"']?([A-Za-z0-9_\-]+)", raw[:4096], re.I)
    if m:
        declared.append(m.group(1).decode("ascii", "ignore"))

    def attempt(enc, errors="strict"):
        dec = codecs.getincrementaldecoder(enc)(errors)
        return dec.decode(raw, final=not truncated)  # 途中切断の末尾マルチバイトは許容

    fallback = None
    for enc in dict.fromkeys(declared + ["utf-8", "cp932", "euc-jp"]):
        enc = ENC_ALIASES.get(enc.lower(), enc)
        try:
            codecs.lookup(enc)
        except LookupError:
            continue
        try:
            return attempt(enc)
        except UnicodeDecodeError:
            fallback = fallback or enc
    return attempt(fallback or "cp1252", "replace")


# ─────────────────── HTMLサニタイザ ───────────────────
SKIP_CONTENT = {"script", "iframe", "frameset", "object", "applet", "noembed", "template", "audio", "video"}
DROP_TAGS = {"html", "head", "meta", "base", "frame", "embed", "source", "track", "param"}
URL_ATTRS = {"href", "src", "background", "poster", "data", "lowsrc", "longdesc", "cite", "codebase", "xlink:href"}
BAD_ATTRS = {"srcdoc", "formaction", "action", "ping", "integrity", "crossorigin", "nonce", "http-equiv"}
NAME_OK = re.compile(r"[a-z_:][a-z0-9_:.\-]*")
INERT_HREF = "https://example.invalid/"  # ホバー表示で年が漏れないよう無害なURLに差し替え
CSP = ("default-src 'none'; img-src https://web.archive.org data:; "
       "style-src 'unsafe-inline' https://web.archive.org; font-src https://web.archive.org data:; "
       "media-src 'none'; script-src 'none'; frame-src 'none'; object-src 'none'; connect-src 'none'; "
       "form-action 'none'; base-uri https://web.archive.org")


class PageSanitizer(HTMLParser):
    """イベント駆動で再構築するので、正規表現置換のような属性内 '>' 等での崩れが起きにくい"""

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.head, self.body = [], []
        self.body_attrs = ""
        self.doctype = ""
        self.skip = None
        self.in_style = self.in_title = False
        self.title = []
        self.text_len = 0
        self.sample = []
        self.sample_len = 0
        self.saw_frameset = False

    # --- 属性 ---
    def _attrs(self, tag, attrs):
        out = []
        link_like = tag in ("a", "area")
        for name, value in attrs:
            n = (name or "").lower()
            if not NAME_OK.fullmatch(n) or n.startswith("on") or n in BAD_ATTRS:
                continue
            if link_like and n in ("target", "rel"):
                continue
            if value is None:
                out.append(f" {n}")
                continue
            v = value.replace("http://web.archive.org/", "https://web.archive.org/")
            if n in URL_ATTRS:
                if re.match(r"\s*(javascript|vbscript|data:text/html)", v, re.I):
                    continue
                if link_like and n == "href":
                    v = INERT_HREF
            elif n in ("alt", "title"):
                v = mask_visible_dates(v)
            out.append(f' {n}="{html.escape(v, quote=True)}"')
        if link_like:
            out.append(' target="_blank" rel="noopener noreferrer"')
        return "".join(out)

    # --- パーサのイベント ---
    def _start(self, tag, attrs, selfclosing):
        if self.skip or not re.fullmatch(r"[a-z][a-z0-9:\-]*", tag):
            return
        if tag in ("frameset", "frame"):
            self.saw_frameset = True
        if tag in SKIP_CONTENT:
            if not selfclosing:
                self.skip = tag
            return
        if tag in DROP_TAGS:
            return
        if tag == "title":
            self.in_title = not selfclosing
            return
        if tag == "body":
            self.body_attrs = self._attrs(tag, attrs)
            return
        if tag == "link":
            d = {k.lower(): (v or "") for k, v in attrs}
            href = d.get("href", "")
            if "stylesheet" in d.get("rel", "").lower() and href \
                    and "/_static/" not in href and "web-static.archive.org" not in href:
                href = href.replace("http://web.archive.org/", "https://web.archive.org/")
                media = f' media="{html.escape(d["media"], quote=True)}"' if d.get("media") else ""
                self.head.append(f'<link rel="stylesheet" href="{html.escape(href, quote=True)}"{media}>')
            return
        if tag == "style":
            if not selfclosing:
                self.in_style = True
                self.head.append("<style>")
            return
        self.body.append(f"<{tag}{self._attrs(tag, attrs)}{' /' if selfclosing else ''}>")

    def handle_starttag(self, tag, attrs):
        self._start(tag, attrs, False)

    def handle_startendtag(self, tag, attrs):
        self._start(tag, attrs, True)

    def handle_endtag(self, tag):
        if self.skip:
            if tag == self.skip:
                self.skip = None
            return
        if tag == "title":
            self.in_title = False
        elif tag == "style":
            if self.in_style:
                self.in_style = False
                self.head.append("</style>")
        elif tag in DROP_TAGS or tag in ("body", "link") or tag in SKIP_CONTENT:
            return
        elif re.fullmatch(r"[a-z][a-z0-9:\-]*", tag):
            self.body.append(f"</{tag}>")

    def handle_data(self, data):
        if self.skip:
            return
        if self.in_title:
            self.title.append(data)
        elif self.in_style:
            self.head.append(data.replace("http://web.archive.org/", "https://web.archive.org/"))
        else:
            norm = " ".join(data.split())
            self.text_len += len(norm)
            if self.sample_len < 3000:
                self.sample.append(norm)
                self.sample_len += len(norm)
            self.body.append(html.escape(mask_visible_dates(data), quote=False))

    def handle_decl(self, decl):
        if decl.lower().startswith("doctype") and not self.doctype:
            self.doctype = "<!" + re.sub(r"[<>]", "", decl) + ">"  # quirks/standards モードを元のまま維持

    # コメント・処理命令・CDATA は破棄
    def handle_comment(self, data): pass
    def handle_pi(self, data): pass
    def unknown_decl(self, data): pass


def sanitize_page(raw_html: str, timestamp: str, original: str):
    """(表示用HTML文書, 品質情報) を返す。品質が不十分なら None。"""
    p = PageSanitizer()
    p.feed(raw_html)
    p.close()

    title = " ".join("".join(p.title).split())
    sample = " ".join(p.sample)
    if (p.saw_frameset or p.text_len < MIN_TEXT_CHARS or BAD_TITLE.search(title)
            or BAD_TEXT.search(sample[:1500]) or UNSAFE.search(title + " " + sample[:1500])):
        return None

    path_part = original.split("://", 1)[-1]
    base_dir = original.rsplit("/", 1)[0] + "/" if "/" in path_part else original + "/"
    base_href = f"https://web.archive.org/web/{timestamp}if_/{base_dir}"
    head = (f'<meta charset="utf-8"><meta http-equiv="Content-Security-Policy" content="{CSP}">'
            f'<base href="{html.escape(base_href, quote=True)}">' + "".join(p.head))
    return (f"{p.doctype}<html><head>{head}</head><body{p.body_attrs}>{''.join(p.body)}</body></html>",
            {"title": title})


def render_sandboxed(doc: str, height: int = 680):
    """JS無効・opaque origin の sandbox iframe に入れて表示する。
    外側（Streamlit が作る iframe）は同一オリジン＋JS許可なので、信頼できない文書を直接渡してはいけない。"""
    inner = (
        '<body style="margin:0"><iframe sandbox="" referrerpolicy="no-referrer" '
        f'style="width:100%;height:{height - 12}px;border:1px solid rgba(128,128,128,.35);'
        f'border-radius:10px;background:#fff" srcdoc="{html.escape(doc, quote=True)}"></iframe></body>'
    )
    if hasattr(st, "iframe"):
        st.iframe(inner, height=height)
    else:  # 旧バージョン
        import streamlit.components.v1 as components
        components.html(inner, height=height)


# ───────────────── 出題計画（再現可能な乱数） ─────────────────
def new_code() -> str:
    sr = random.SystemRandom()
    return "".join(sr.choice(CODE_ALPHABET) for _ in range(6))


def normalize_code(s: str) -> str:
    return re.sub(r"[^A-Z0-9]", "", (s or "").upper())[:12]


def daily_code(today: date | None = None) -> str:
    """日付から決定的に生成するデイリーチャレンジ用コード。"""
    day = (today or date.today()).isoformat()
    digest = hashlib.sha256(f"{APP_ID}|daily|{day}".encode()).digest()
    value = int.from_bytes(digest[:8], "big")
    out = []
    for _ in range(6):
        out.append(CODE_ALPHABET[value % len(CODE_ALPHABET)])
        value //= len(CODE_ALPHABET)
    return "".join(out)


def register_active_session(session_state):
    """直近90秒以内に動作したセッション数で高負荷を推定する。"""
    sid = session_state.setdefault("_traffic_sid", uuid.uuid4().hex)
    now = time.time()
    with RT.sessions_lock:
        RT.active_sessions[sid] = now
        for key, seen in list(RT.active_sessions.items()):
            if now - seen > 90:
                RT.active_sessions.pop(key, None)
        return len(RT.active_sessions)


def public_share_url(code: str, difficulty: str) -> str:
    query = f"?code={code}&d={difficulty}"
    return f"{APP_PUBLIC_URL}/{query}" if APP_PUBLIC_URL else query


def sns_share_urls(text, url):
    """SNSごとの共有URL（投稿画面を開くリンク）。
    LINE/Facebookは絶対URLが必須のため、相対URLの場合は含めない。"""
    urls = {
        "X": "https://twitter.com/intent/tweet?" + urlencode({"text": text}),
        "Bluesky": "https://bsky.app/intent/compose?" + urlencode({"text": text}),
        "Threads": "https://www.threads.net/intent/post?" + urlencode({"text": text}),
    }
    if url.startswith(("http://", "https://")):
        urls["LINE"] = ("https://social-plugins.line.me/lineit/share?"
                        + urlencode({"url": url, "text": text}))
        urls["Facebook"] = ("https://www.facebook.com/sharer/sharer.php?"
                            + urlencode({"u": url, "quote": text}))
    return urls


def render_sns_share(text, url, lang):
    """SNS共有ボタンを横一列に表示する（UIスレッド専用）。"""
    labels = {"X": "𝕏 X", "LINE": "LINE", "Facebook": "Facebook",
              "Bluesky": "Bluesky", "Threads": "Threads"}
    urls = sns_share_urls(text, url)
    cols = st.columns(len(urls))
    for col, (name, share_url) in zip(cols, urls.items()):
        col.link_button(labels[name], share_url, **BTN)


def rng_for(code: str, *parts) -> random.Random:
    """文字列シードは Python バージョンに依らず決定的"""
    return random.Random("|".join([APP_ID, code, *map(str, parts)]))


def year_plan(code: str):
    """各ラウンドの正解年を一様分布から独立に抽選（『各時代1回ずつ』という事前情報を与えない）"""
    rng = rng_for(code, "plan")
    return [rng.randint(MIN_YEAR, MAX_YEAR) for _ in range(ROUNDS)]


def target_year(code, round_no, attempt, plan=None):
    base = (plan if plan is not None else year_plan(code))[round_no - 1]
    if attempt <= YEAR_STICKY_ATTEMPTS:
        return base
    delta = rng_for(code, round_no, "shift", attempt).choice([-3, -2, -1, 1, 2, 3])
    return min(MAX_YEAR, max(MIN_YEAR, base + delta))


def pick_day(rng, year):
    """その年の中で一様に選んだ有効な基準日（date）。うるう年も今日以降も
    date 演算で正しく処理する。時間軸方式の乱数 r に相当する。"""
    first = date(year, 1, 1)
    last = min(date(year, 12, 31), date.today())
    return first + timedelta(days=rng.randrange((last - first).days + 1))


def stage_half_widths(year):
    """検索窓の半幅（日）の段階。短めから広げ、最後はその年全体（None）。
    古い年代は候補が薄いので最初から広めにする。実測では ±7日は候補が
    激減し、±30日で実用域だった。"""
    if year <= 2004:
        return [30, 90, None]
    if year <= 2012:
        return [21, 60, None]
    return [14, 45, None]


def wild_window(pivot, half):
    """ワイルドカード用: pivot±half をその年の中に収めた (from, to)。"""
    year = pivot.year
    if half is None:
        lo, hi = date(year, 1, 1), min(date(year, 12, 31), date.today())
    else:
        lo = max(date(year, 1, 1), pivot - timedelta(days=half))
        hi = min(date(year, 12, 31), date.today(), pivot + timedelta(days=half))
    return lo.strftime("%Y%m%d"), hi.strftime("%Y%m%d")


def seed_window(pivot, half):
    """seed用: pivot 以降 half 日（limit=1 で最初の1件）。最終段階は年末まで。"""
    hi = min(date(pivot.year, 12, 31), date.today())
    if half is not None:
        hi = min(hi, pivot + timedelta(days=half))
    return pivot.strftime("%Y%m%d"), hi.strftime("%Y%m%d")


def choose_suffix(rng, profile=None):
    boost = (profile or NEUTRAL_PROFILE)["suffix_boost"]
    suffixes = [s for s, _ in WEIGHTED_SUFFIXES]
    weights = [w * boost.get(s, 1.0) for s, w in WEIGHTED_SUFFIXES]
    return rng.choices(suffixes, weights=weights, k=1)[0]


def min_bytes_for_year(year):
    """古いページは単純で小さい。length下限を年代で緩める（2000年の実測では
    条件に合う行が118〜1362バイトで、2500固定だと全件落選した）。"""
    return 500 if year <= 2004 else 600 if year <= 2008 else 750 if year <= 2012 else MIN_BYTES




def site_name(url):
    return (urlparse(url).hostname or url).lower().removeprefix("www.")


def tld_label(host):
    parts = host.split(".")
    if len(parts) >= 3 and len(parts[-1]) == 2 and parts[-2] in {"co", "ne", "or", "ac", "go", "com", "org", "gov", "edu"}:
        return "." + ".".join(parts[-2:])
    return "." + parts[-1]


def archive_url(ts, original):
    return f"https://web.archive.org/web/{ts}if_/{original}"


# ───────────────────────── CDX ─────────────────────────
def record_cdx_error(errors, message):
    """エラー履歴はジョブごとのリストに集める（全セッション共有にしない）。
    複数スレッドから append されるが、list.append はスレッドセーフで、
    上限の切り詰めが競合しても実害はない。"""
    if errors is None:
        return
    errors.append(message)
    if len(errors) > 50:
        del errors[:-50]


def cdx_text(params, max_bytes=CDX_MAX_BYTES, errors=None):
    # 再試行しない: 遅いクエリは捨てて、並列に引いた他で補う
    url = CDX_API_URL + "?" + urlencode(params)
    try:
        _, _, body, _ = http_get(url, CDX_TIMEOUT, max_bytes, retries=0)
    except FetchError as e:
        record_cdx_error(errors, f"{datetime.now():%H:%M:%S} {e} | {url[:170]}")
        raise
    return body.decode("utf-8", "replace")


def _parse_cdx_rows(text):
    data = json.loads(text) if text.strip() else []
    if isinstance(data, list) and len(data) > 1 and isinstance(data[0], list):
        header = data[0]
        return [dict(zip(header, r)) for r in data[1:] if isinstance(r, list) and len(r) == len(header)]
    return []


def _cdx_base_params(suffix, date_from, date_to):
    return [
        ("url", f"*.{suffix}"),  # 2階層ドメインのみ（単一TLDは403）
        ("pageSize", str(CDX_PAGE_SIZE)),
        ("gzip", "false"),
        ("filter", "statuscode:200"),
        ("filter", "mimetype:text/html"),
        # original正規表現とcollapseはサーバ走査を重くするので付けない。
        # トップページ判定は pick_candidates / is_top_page で行う
        ("from", date_from),
        ("to", date_to),
    ]


def cdx_num_pages(suffix, errors=None):
    """*.{suffix} 区間全体の断片数。日付・フィルタで変わらない（実測）ため
    サフィックス単位でキャッシュし、窓を広げるたびに引き直さない。"""
    key = ("pages", suffix, CDX_PAGE_SIZE)
    hit = RT.cache.get(key)
    if hit is not None:
        return hit
    params = [("url", f"*.{suffix}"), ("pageSize", str(CDX_PAGE_SIZE)), ("showNumPages", "true")]
    try:
        n = int(cdx_text(params, max_bytes=CDX_SEED_MAX_BYTES, errors=errors).strip())
    except (FetchError, ValueError) as e:
        log.warning("CDX showNumPages failed: *.%s: %s", suffix, e)
        return None
    if n < 0:
        return None
    RT.cache.set(key, n, ttl=PAGES_TTL)
    return n


def cdx_query(suffix, date_from, date_to, page, errors=None):
    """成功すれば行のリスト（空も可）、失敗すれば None。失敗はキャッシュしない。"""
    key = ("rows", suffix, date_from, date_to, page, CDX_PAGE_SIZE, CDX_LIMIT)
    hit = RT.cache.get(key)
    if hit is not None:
        return hit
    params = _cdx_base_params(suffix, date_from, date_to) + [
        ("output", "json"),
        ("fl", "timestamp,original,statuscode,mimetype,length"),
        ("limit", str(CDX_LIMIT)),
    ]
    if page is not None:
        params.append(("page", str(page)))
    try:
        rows = _parse_cdx_rows(cdx_text(params, errors=errors))
    except (FetchError, json.JSONDecodeError) as e:
        if isinstance(e, json.JSONDecodeError):
            record_cdx_error(errors, f"{datetime.now():%H:%M:%S} JSON解析失敗 | *.{suffix} {date_from}-{date_to} page={page}")
        log.warning("CDX query failed: *.%s %s-%s page=%s: %s", suffix, date_from, date_to, page, e)
        return None
    if rows:  # 空結果は一時的な失敗の可能性もあるためキャッシュしない
        RT.cache.set(key, rows)
    return rows


def _top_candidate_count(rows, min_bytes):
    n = 0
    for r in rows:
        try:
            length = int(r.get("length") or 0)
        except (TypeError, ValueError):
            continue
        orig = r.get("original") or ""
        if length >= min_bytes and orig.startswith(("http://", "https://")) and is_top_page(orig):
            n += 1
    return n


def sample_cdx_rows(suffix, date_from, date_to, rng, deadline, min_bytes, errors=None):
    """インデックスのランダムな断片（ページ）を並列に引く。

    ページ数は期間で絞った後の数ではなく区間全体の断片数なので、引いた
    ページが空のことも多い。トップページ候補が ENOUGH_TOP_ROWS 集まった
    時点、または段階の期限で打ち切り、残りのページは待たない。
    pageなしクエリは区間全体を走査してタイムアウト／接続切断になるため
    フォールバックには使わない。"""
    pages = cdx_num_pages(suffix, errors=errors)
    if not pages:
        return []
    chosen = rng.sample(range(pages), min(WILD_PAGES_PER_STAGE, pages))
    futs = [RT.fetch_pool.submit(cdx_query, suffix, date_from, date_to, page, errors) for page in chosen]
    rows = []
    try:
        for f in as_completed(futs, timeout=max(1.0, deadline - time.monotonic())):
            try:
                rows += f.result() or []
            except Exception:
                pass
            if _top_candidate_count(rows, min_bytes) >= ENOUGH_TOP_ROWS:
                break
    except FutureTimeout:
        pass
    finally:
        for f in futs:
            f.cancel()
    return rows


# ───────────────── CDX（seedドメイン・時間軸方式） ─────────────────
def cdx_first_capture(domain, date_from, date_to, errors=None):
    """完全一致ドメインで date_from 以降の最初の『200のHTML』を limit=1 で取得。
    成功すれば行リスト（無ければ空）、通信/解析失敗なら None。失敗・空はキャッシュしない。"""
    key = ("first", domain, date_from, date_to)
    hit = RT.cache.get(key)
    if hit is not None:
        return hit
    params = [
        ("url", domain),  # 完全一致＝トップページ（www有無・http/httpsはCDX側で同一視）
        ("output", "json"),
        ("fl", "timestamp,original,statuscode,mimetype,length"),
        ("filter", "statuscode:200"),
        ("filter", "mimetype:text/html"),
        ("from", date_from),
        ("to", date_to),
        ("limit", "1"),
    ]
    try:
        rows = _parse_cdx_rows(cdx_text(params, max_bytes=CDX_SEED_MAX_BYTES, errors=errors))
    except (FetchError, json.JSONDecodeError) as e:
        if isinstance(e, json.JSONDecodeError):
            record_cdx_error(errors, f"{datetime.now():%H:%M:%S} JSON解析失敗 | {domain} {date_from}-{date_to}")
        log.warning("CDX seed query failed: %s %s-%s: %s", domain, date_from, date_to, e)
        return None
    if rows:
        RT.cache.set(key, rows)
    return rows


def _draw_from_pool(pool, count, rng, excluded, chosen_set):
    """プールから重複・除外を避けて count 件引く（プールは最大数万件なので
    全件フィルタせず、当たりを引くまで試行する）。"""
    drawn = []
    if not pool or count <= 0:
        return drawn
    for _ in range(count * 20):
        if len(drawn) >= count:
            break
        domain = pool[rng.randrange(len(pool))]
        if domain not in excluded and domain not in chosen_set:
            chosen_set.add(domain)
            drawn.append(domain)
    return drawn


def submit_seed_queries(year, date_from, date_to, pool_from, pool_to,
                        rng, excluded, profile=None, errors=None):
    """seed枠を Curlieプール / Trancoプール / 有名seed に配分して並列投入する。

    プール経路は無名サイト用で、窓は基準日〜年末（pool_from/pool_to）と
    最初から広い。有名seedは段階窓（date_from/date_to）を使う。
    アクセス元の国のTLDの有名seedは重み付けで選ばれやすくする。
    収集は collect_seed_rows で行う。"""
    boost = (profile or NEUTRAL_PROFILE)["seed_tld_boost"]
    chosen_set = set()
    futs = []
    for pool, count in ((POOL_CURLIE, POOL_CURLIE_PER_STAGE),
                        (POOL_TRANCO, POOL_TRANCO_PER_STAGE)):
        for domain in _draw_from_pool(pool, count, rng, excluded, chosen_set):
            futs.append(RT.fetch_pool.submit(cdx_first_capture, domain,
                                             pool_from, pool_to, errors))
    famous_pool = [d for d, since in DOMAINS
                   if since <= year and d not in excluded and d not in chosen_set]
    famous_count = min(SEED_DOMAINS_PER_STAGE - len(futs), len(famous_pool))
    if famous_count > 0:
        weights = [boost.get(d.rsplit(".", 1)[-1], 1.0) for d in famous_pool]
        for domain in weighted_sample(rng, famous_pool, weights, famous_count):
            futs.append(RT.fetch_pool.submit(cdx_first_capture, domain,
                                             date_from, date_to, errors))
    return futs


def collect_seed_rows(futs, deadline):
    """投入済みseedクエリを、段階の期限まで収集する（遅い分は捨てる）。"""
    rows = []
    if not futs:
        return rows
    try:
        for f in as_completed(futs, timeout=max(1.0, deadline - time.monotonic())):
            try:
                rows += f.result() or []
            except Exception:
                pass
    except FutureTimeout:
        pass
    finally:
        for f in futs:
            f.cancel()
    return rows


def is_top_page(original):
    u = urlparse(original)
    return not u.query and re.fullmatch(r"/(index\.[a-z]{3,5})?", u.path or "/", re.I) is not None


def pick_candidates(rows, rng, used_domains, limit, min_bytes=MIN_BYTES):
    good = []
    for r in rows:
        try:
            length = int(r.get("length") or 0)
        except (TypeError, ValueError):
            continue
        ts, orig = r.get("timestamp") or "", r.get("original") or ""
        if (len(ts) >= 8 and ts[:4].isdigit() and length >= min_bytes and r.get("statuscode") == "200"
                and (r.get("mimetype") or "").lower() == "text/html"
                and orig.startswith(("http://", "https://")) and is_top_page(orig)):
            good.append((ts, orig, length))
    good.sort()          # サーバ返却順に依存しない
    rng.shuffle(good)    # → 同じシードなら同じ並び
    seen, out = set(), []
    for ts, orig, length in good:
        d = site_name(orig)
        if d in used_domains or d in seen or UNSAFE.search(d):
            continue
        seen.add(d)
        out.append({"timestamp": ts, "original": orig, "length": length})
        if len(out) >= limit:
            break
    return out


def merge_candidates(seed_cands, wild_cands, rng, limit):
    """seed / ワイルドカードの候補を交互に並べる。どちらか一方の候補数に
    押されて他方が出なくなるのを防ぐ。先頭は乱数で決める。"""
    pair = [seed_cands, wild_cands] if rng.random() < 0.5 else [wild_cands, seed_cands]
    out = []
    for i in range(max(len(pair[0]), len(pair[1]))):
        for lst in pair:
            if i < len(lst):
                out.append(lst[i])
                if len(out) >= limit:
                    return out
    return out

# ───────────────── 候補の取得・検証・出題生成 ─────────────────
def fetch_and_validate(cand):
    ts, orig = cand["timestamp"], cand["original"]
    wb_url = archive_url(ts, orig)
    try:
        final_url, ctype, raw, cut = http_get(wb_url, HTML_TIMEOUT, MAX_HTML_BYTES, retries=1)
    except FetchError as e:
        log.info("candidate fetch failed: %s %s: %s", ts, orig, e)
        return None
    m = re.search(r"/web/(\d{4})", final_url)
    if not m or m.group(1) != ts[:4]:  # 別年のキャプチャへリダイレクトされたら不採用
        return None
    try:
        result = sanitize_page(decode_html(raw, ctype, cut), ts, orig)
    except Exception:
        return None
    if result is None:
        return None
    doc, _ = result
    return {"year": int(ts[:4]), "timestamp": ts, "original_url": orig, "site_name": site_name(orig),
            "capture_length": cand["length"], "wayback_url": wb_url, "doc": doc}


def first_valid(cands):
    """候補順に決定的に採用する（並列取得しつつ、先頭側の結果が確定した時点で返す）。"""
    futs = [RT.fetch_pool.submit(fetch_and_validate, c) for c in cands]
    index = {f: i for i, f in enumerate(futs)}
    results = {}
    try:
        for f in as_completed(futs, timeout=BATCH_TIMEOUT):
            try:
                results[index[f]] = f.result()
            except Exception:
                results[index[f]] = None
            i = 0
            while i in results:
                if results[i] is not None:
                    return results[i]
                i += 1
    except FutureTimeout:
        pass
    finally:
        for f in futs:
            f.cancel()
    return next((results[i] for i in sorted(results) if results[i] is not None), None)


def make_hints(q, code, round_no):
    """段階的ヒント（後ろほど強い）。範囲は正解を含み、入れ子になるよう決定的に作る。"""
    rng = rng_for(code, round_no, "hint")
    y = q["year"]
    lo = rng.randint(max(MIN_YEAR, y - 9), min(y, MAX_YEAR - 9))
    hi = lo + 9
    lo2 = rng.randint(max(lo, y - 4), min(y, hi - 4))
    # 言語非依存の構造で持ち、表示時に hint_text() で言語化する
    # （デイリーの共有ジョブでも各自の言語で表示できる）
    return [
        {"kind": "domain", "tld": tld_label(q["site_name"])},
        {"kind": "era", "lo": lo, "hi": hi},
        {"kind": "narrow", "lo": lo2, "hi": lo2 + 4},
    ]


def _entry_day(key, entry):
    day = getattr(entry, "day", None)
    if isinstance(day, str):
        return day
    if isinstance(key, tuple) and key and isinstance(key[0], str):
        return key[0]
    if isinstance(key, str):
        return key
    return None


def _is_daily_expired(key, entry, now, today):
    last_accessed = getattr(entry, "last_accessed", getattr(entry, "created_at", now))
    created_at = getattr(entry, "created_at", last_accessed)
    if now - last_accessed > DAILY_JOB_TTL or now - created_at > DAILY_JOB_TTL:
        return True
    day = _entry_day(key, entry)
    if day:
        try:
            if (today - date.fromisoformat(day)).days > 2:
                return True
        except ValueError:
            pass
    return False


def _cancel_daily_job(job):
    job.cancelled = True
    on_cancel = getattr(job, "_on_cancel", None)
    if on_cancel is not None:
        on_cancel()


def _cleanup_daily_jobs_locked(now=None, today=None, keep_key=None, keep_plan_key=None):
    """RT.daily_lock を保持した状態で呼び出すこと。"""
    now = time.time() if now is None else now
    today = date.today() if today is None else today

    for key in [k for k, job in RT.daily_jobs.items() if k != keep_key and _is_daily_expired(k, job, now, today)]:
        job = RT.daily_jobs.pop(key, None)
        if job is not None:
            _cancel_daily_job(job)

    if len(RT.daily_jobs) > DAILY_MAX_ENTRIES:
        overflow = len(RT.daily_jobs) - DAILY_MAX_ENTRIES
        oldest_keys = sorted(
            RT.daily_jobs,
            key=lambda k: (
                k == keep_key,
                getattr(
                    RT.daily_jobs[k],
                    "last_accessed",
                    getattr(RT.daily_jobs[k], "created_at", 0.0),
                ),
            ),
        )[:overflow]
        for key in oldest_keys:
            job = RT.daily_jobs.pop(key, None)
            if job is not None:
                _cancel_daily_job(job)

    active_plan_keys = {
        getattr(job, "plan_key", None)
        for job in RT.daily_jobs.values()
        if getattr(job, "plan_key", None) is not None
    }
    if keep_plan_key is not None:
        active_plan_keys.add(keep_plan_key)
    for pkey in [
        k for k, plan in RT.daily_plans.items()
        if k not in active_plan_keys and _is_daily_expired(k, plan, now, today)
    ]:
        RT.daily_plans.pop(pkey, None)

    if len(RT.daily_plans) > DAILY_MAX_ENTRIES:
        overflow = len(RT.daily_plans) - DAILY_MAX_ENTRIES
        candidates = sorted(
            RT.daily_plans,
            key=lambda k: (
                k == keep_plan_key,
                k in active_plan_keys,
                getattr(
                    RT.daily_plans[k],
                    "last_accessed",
                    getattr(RT.daily_plans[k], "created_at", 0.0),
                ),
            ),
        )[:overflow]
        for pkey in candidates:
            RT.daily_plans.pop(pkey, None)
            for key in [k for k, j in RT.daily_jobs.items() if getattr(j, "plan_key", None) == pkey]:
                job = RT.daily_jobs.pop(key, None)
                if job is not None:
                    _cancel_daily_job(job)


def cleanup_daily_jobs(now=None, today=None):
    """期限切れまたは件数上限超過のデイリージョブ・共有計画を削除する。"""
    with RT.daily_lock:
        _cleanup_daily_jobs_locked(now=now, today=today)


def _get_or_create_daily_plan_locked(day, code, now):
    plan_key = (day, code)
    daily_plan = RT.daily_plans.get(plan_key)
    if daily_plan is None:
        daily_plan = SimpleNamespace(
            day=day,
            code=code,
            year_plan=tuple(year_plan(code)),
            used_domains=set(),
            round_domains={},
            latest_round_jobs={},
            created_at=now,
            last_accessed=now,
        )
        RT.daily_plans[plan_key] = daily_plan
    else:
        daily_plan.last_accessed = now
        RT.daily_plans.move_to_end(plan_key)
    return plan_key, daily_plan


def _daily_excluded_domains(daily_plan, round_no, base_used):
    if daily_plan is None:
        return base_used
    with RT.daily_lock:
        return set(base_used) | set(daily_plan.used_domains) | {
            d for r, d in daily_plan.round_domains.items() if r != round_no
        }


def _prepare_chained_job(job, code, round_no, used_domains, salt, daily_plan, profile=None):
    """前ラウンド完了後にスレッドプールへ投入するための非ブロッキングな Future 連鎖を構築する。"""
    wait_future = Future()
    job.future = wait_future
    dispatch_lock = threading.Lock()
    dispatched = [False]

    def _on_cancel():
        with dispatch_lock:
            if dispatched[0]:
                return
            dispatched[0] = True
        if not wait_future.done():
            try:
                wait_future.set_result(None)
            except Exception:
                pass

    job._on_cancel = _on_cancel

    def _start_worker(_done_fut=None):
        with dispatch_lock:
            if dispatched[0]:
                return
            dispatched[0] = True
        if job.cancelled:
            if not wait_future.done():
                try:
                    wait_future.set_result(None)
                except Exception:
                    pass
            return
        try:
            worker_fut = RT.job_pool.submit(
                run_question_job, job, code, round_no, used_domains, salt, daily_plan, profile
            )
        except Exception as exc:
            if not wait_future.done():
                try:
                    wait_future.set_exception(exc)
                except Exception:
                    pass
            return

        def _relay(f):
            if wait_future.done():
                return
            try:
                exc = f.exception()
                if exc is not None:
                    wait_future.set_exception(exc)
                else:
                    wait_future.set_result(f.result())
            except Exception:
                pass

        worker_fut.add_done_callback(_relay)

    return _start_worker


def run_question_job(job, code, round_no, used_domains, salt, daily_plan=None, profile=None):
    """ワーカースレッドで動く。st.* には触らず、進捗は job.progress 経由でメインに渡す。

    1回の試行の中で、基準日 pivot のまわりの検索窓を短い順に3段階まで
    広げる。各段階で seedドメイン（limit=1）とワイルドカードのページを
    並列に引き、候補が VALIDATE_MIN_CANDIDATES 集まれば検証に進む。
    検証が全滅したら、試したドメインを除いて次の段階へ進む。"""
    deadline = time.monotonic() + JOB_DEADLINE
    profile = profile or NEUTRAL_PROFILE
    errors = getattr(job, "errors", None)
    if errors is None:
        errors = job.errors = []  # このジョブ（＝このセッションの検索）のエラー履歴
    tried = set()  # 検証して落ちたドメイン（同じ候補を再検証しない）
    try:
        plan = None
        if daily_plan is not None:
            with RT.daily_lock:
                plan = daily_plan.year_plan
        for attempt in range(1, MAX_ATTEMPTS + 1):
            if job.cancelled or time.monotonic() > deadline:
                return None
            rng = rng_for(code, round_no, "a", attempt, salt)
            year = target_year(code, round_no, attempt, plan=plan)
            pivot = pick_day(rng, year)
            min_bytes = min_bytes_for_year(year)
            suffix = choose_suffix(rng, profile)
            halves = stage_half_widths(year)
            for stage, half in enumerate(halves):
                if job.cancelled or time.monotonic() > deadline:
                    return None
                if stage == len(halves) - 1:
                    suffix = choose_suffix(rng, profile)  # 最終段階は別サフィックスに切り替える
                excluded = _daily_excluded_domains(daily_plan, round_no, used_domains) | tried
                stage_deadline = min(deadline, time.monotonic() + STAGE_DEADLINE)
                job.progress = ("searching", attempt, half, suffix)
                s_from, s_to = seed_window(pivot, half)
                p_from, p_to = seed_window(pivot, None)  # プール経路は最初から年末まで
                w_from, w_to = wild_window(pivot, half)
                seed_futs = submit_seed_queries(year, s_from, s_to, p_from, p_to,
                                                rng, excluded, profile, errors)
                wild_rows = sample_cdx_rows(suffix, w_from, w_to, rng, stage_deadline, min_bytes, errors)
                seed_rows = collect_seed_rows(seed_futs, stage_deadline)
                seed_cands = pick_candidates(seed_rows, rng, excluded, BATCH_SIZE, min_bytes)
                wild_cands = pick_candidates(wild_rows, rng, excluded, BATCH_SIZE, min_bytes)
                cands = merge_candidates(seed_cands, wild_cands, rng, BATCH_SIZE)
                if len(cands) < VALIDATE_MIN_CANDIDATES and stage < len(halves) - 1:
                    continue  # 候補が薄い。検証せず窓を広げて引き直す
                if not cands:
                    continue
                job.progress = ("fetching", len(cands), attempt, half)
                q = first_valid(cands)
                tried |= {site_name(c["original"]) for c in cands}
                if not q:
                    continue
                if daily_plan is not None:
                    with RT.daily_lock:
                        if job.cancelled:
                            return None
                        site = q["site_name"]
                        already_used = (
                            site in daily_plan.used_domains
                            or any(d == site for r, d in daily_plan.round_domains.items() if r != round_no)
                        )
                        if already_used:
                            q = None
                        else:
                            daily_plan.used_domains.add(site)
                            daily_plan.round_domains[round_no] = site
                            daily_plan.last_accessed = time.time()
                    if q is None:
                        continue
                q.update(period_info=(pivot.isoformat(), half, suffix),
                         attempt=attempt, hints=make_hints(q, code, round_no))
                return q
    except Exception:
        log.exception("question job failed")
    return None


# ───────────────────────── スコア ─────────────────────────
def score_for(error, difficulty, hints_used):
    cfg = DIFFICULTIES[difficulty]
    base = round(MAX_POINTS * math.exp(-error / cfg["scale"]))
    mult = max(0.0, 1.0 - cfg["hint_cost"] * hints_used)
    return base, mult, round(base * mult)


def rank_for(score, lang="ja"):
    ratio = score / (ROUNDS * MAX_POINTS)
    return next((ja if lang == "ja" else en) for floor, ja, en in RANKS if ratio >= floor)


# ═══════════════════════ UI ═══════════════════════
st.set_page_config(page_title="Wayback Guessr", page_icon="🕰️", layout="wide")
st.markdown(
    """<style>
.block-container{max-width:1120px;padding-top:1.7rem}
.hero{padding:1.2rem 1.4rem;border:1px solid rgba(128,128,128,.28);border-radius:16px;margin-bottom:1rem}
.muted{opacity:.72;font-size:.9rem}
</style>""",
    unsafe_allow_html=True,
)
ss = st.session_state
# use_container_width は新しい Streamlit で非推奨 → width="stretch" へ（旧版は従来の引数）
BTN = {"width": "stretch"} if "width" in inspect.signature(st.button).parameters else {"use_container_width": True}
DF = ({"width": "stretch"} if "width" in inspect.signature(st.dataframe).parameters
      else {"use_container_width": True})


def start_game(code, difficulty, is_daily=False):
    with RT.daily_lock:
        shared_daily_jobs = {id(j) for j in RT.daily_jobs.values()}
    for job in ss.get("jobs", {}).values():
        if id(job) not in shared_daily_jobs:
            job.cancelled = True  # 個別ゲームの古い先読みのみ打ち切る
    ss.update(code=code, difficulty=difficulty, is_daily=is_daily, round_no=1, total_score=0, history=[], question=None,
              answered=False, hints_used=0, jobs={}, salts={}, used_domains=set(), failed=False)
    st.query_params["code"] = code
    st.query_params["d"] = difficulty
    if is_daily:
        st.query_params["daily"] = "1"
    else:
        st.query_params.pop("daily", None)


def start_job(round_no):
    salt = ss.salts.get(round_no, 0)
    if ss.get("is_daily", False):
        # 再検索ごとに salt を変え、失敗した探索結果を同じ日付キーで再利用しない。
        now = time.time()
        today = date.today()
        day = today.isoformat()
        code = ss.code
        key = (day, code, round_no, salt)
        dispatch_starter = None
        prev_job = None
        with RT.daily_lock:
            _cleanup_daily_jobs_locked(now, today)
            plan_key, daily_plan = _get_or_create_daily_plan_locked(day, code, now)
            job = RT.daily_jobs.get(key)
            if job is not None and not getattr(job, "cancelled", False):
                job.last_accessed = now
                RT.daily_jobs.move_to_end(key)
            else:
                job = SimpleNamespace(
                    progress=("preparing",),
                    cancelled=False,
                    future=None,
                    errors=[],  # 共有ジョブのエラー履歴（デイリー参加者で共有）
                    is_daily=True,
                    day=day,
                    plan_key=plan_key,
                    created_at=now,
                    last_accessed=now,
                )
                prev_entry = daily_plan.latest_round_jobs.get(round_no - 1) if round_no > 1 else None
                prev_job = prev_entry[1] if prev_entry is not None else None
                if prev_job is not None and (prev_job.cancelled or prev_job.future.done()):
                    prev_job = None

                # デイリーは全員共通の問題にするため重み付けは中立
                if prev_job is None:
                    job.future = RT.job_pool.submit(
                        run_question_job, job, code, round_no, frozenset(), salt, daily_plan,
                        NEUTRAL_PROFILE
                    )
                else:
                    job.progress = ("waiting_round", round_no - 1)
                    dispatch_starter = _prepare_chained_job(
                        job, code, round_no, frozenset(), salt, daily_plan, NEUTRAL_PROFILE
                    )
                ss.last_search_at = time.time()  # 前回の検索時刻（再検索の頻度制限用）

                cur = daily_plan.latest_round_jobs.get(round_no)
                if cur is None or salt >= cur[0] or cur[1].cancelled:
                    daily_plan.latest_round_jobs[round_no] = (salt, job)
                RT.daily_jobs[key] = job
                RT.daily_jobs.move_to_end(key)

            _cleanup_daily_jobs_locked(now, today, keep_key=key, keep_plan_key=plan_key)

        if dispatch_starter is not None:
            prev_job.future.add_done_callback(dispatch_starter)

        ss.jobs[round_no] = job
        return job

    job = SimpleNamespace(progress=("preparing",), cancelled=False, future=None,
                          errors=[], is_daily=False)
    ss.last_search_at = time.time()  # 前回の検索時刻（再検索の頻度制限用）
    job.future = RT.job_pool.submit(run_question_job, job, ss.code, round_no,
                                    frozenset(ss.used_domains), salt, None, ss.geo_profile)
    ss.jobs[round_no] = job
    return job


for _key, _default in [("last_search_at", 0.0), ("last_research_at", 0.0),
                       ("error_history", []), ("errors_by_round", {})]:
    ss.setdefault(_key, _default)
init_session_geo(ss, RT.geo_reader)
LANG = ss.lang


def T(key, **kw):
    return tr(LANG, key, **kw)


if "round_no" not in ss:
    diff = st.query_params.get("d", "normal")
    requested_code = normalize_code(st.query_params.get("code", ""))
    is_daily = st.query_params.get("daily") == "1" or not requested_code
    start_game((requested_code if requested_code else daily_code()), diff if diff in DIFFICULTIES else "normal",
               is_daily=is_daily)

active_session_count = register_active_session(ss)
high_traffic = active_session_count >= HIGH_TRAFFIC_SESSION_THRESHOLD

cfg = DIFFICULTIES[ss.difficulty]

st.markdown(f'<div class="hero"><h1>🕰️ Wayback Guessr</h1><div class="muted">{T("hero_sub")}</div></div>',
            unsafe_allow_html=True)
if not APP_PUBLIC_URL:
    st.warning(T("public_url_warn"))

with st.sidebar:
    st.header(T("game_status"))
    st.metric(T("round"), f"{min(ss.round_no, ROUNDS)} / {ROUNDS}")
    st.metric(T("total_score"), T("points", n=ss.total_score))
    st.caption(T("difficulty_line", label=difficulty_label(ss.difficulty, LANG),
                 hints=cfg["hints"], pct=int(cfg["hint_cost"] * 100)))
    st.text(T("game_code"))
    st.code(ss.code, language=None)
    st.caption(T("same_code", url=public_share_url(ss.code, ss.difficulty)))
    if ss.get("is_daily"):
        st.caption(T("daily", day=date.today().isoformat()))
    lang_in = st.selectbox(T("language"), ["ja", "en"], index=["ja", "en"].index(LANG),
                           format_func=lambda k: "日本語" if k == "ja" else "English")
    if lang_in != LANG:
        ss.lang = lang_in
        st.rerun()
    st.caption(T("geo", country=ss.geo_country) if ss.geo_country else T("geo_unknown"))
    st.text(T("share_invite"))
    _invite_url = public_share_url(ss.code, ss.difficulty)
    render_sns_share(T("invite_line", url=_invite_url), _invite_url, LANG)
    st.divider()
    if st.button(T("restart_same"), **BTN):
        start_game(ss.code, ss.difficulty, is_daily=ss.get("is_daily", False))
        st.rerun()
    with st.expander(T("new_game")):
        code_in = st.text_input(T("code_input"), max_chars=12)
        diff_in = st.selectbox(T("difficulty"), list(DIFFICULTIES),
                               index=list(DIFFICULTIES).index(ss.difficulty),
                               format_func=lambda k: difficulty_label(k, LANG))
        if st.button(T("start_with_code"), type="primary", **BTN):
            start_game(normalize_code(code_in) or new_code(), diff_in, is_daily=False)
            st.rerun()

# ─── 終了画面 ───
if ss.round_no > ROUNDS:
    st.balloons()
    st.title(T("game_over"))
    st.subheader(T("final_score", score=ss.total_score, max=ROUNDS * MAX_POINTS))
    st.success(T("rank", rank=rank_for(ss.total_score, LANG)))
    st.dataframe(ss.history, hide_index=True, **DF)
    st.text(T("share_text"))
    _share_url = public_share_url(ss.code, ss.difficulty)
    _share_text = T("share_line", score=ss.total_score, max=ROUNDS * MAX_POINTS,
                    label=difficulty_label(ss.difficulty, LANG),
                    rank=rank_for(ss.total_score, LANG), url=_share_url)
    st.code(_share_text, language=None)
    st.text(T("share_sns"))
    render_sns_share(_share_text, _share_url, LANG)
    if st.button(T("play_again_new"), type="primary"):
        start_game(new_code(), ss.difficulty, is_daily=False)
        st.rerun()
    st.stop()

# ─── 出題の取得（先読み済みならほぼ即時） ───
if ss.question is None and not ss.failed:  # 失敗後は再検索ボタンまで自動で再探索しない
    job = ss.jobs.get(ss.round_no) or start_job(ss.round_no)
    with st.status(T("searching"), expanded=True) as status:
        last = None
        while not job.future.done():
            if job.progress != last:
                last = job.progress
                status.update(label=format_progress(last, LANG))
            time.sleep(0.15)
        try:
            result = job.future.result()
        except Exception:
            result = None
        if result:
            status.update(label=T("search_done"), state="complete", expanded=False)
        else:
            status.update(label=T("search_failed"), state="error", expanded=False)
    # このジョブのエラーだけを自分のセッションの履歴に取り込む
    job_errors = list(getattr(job, "errors", []))
    ss.errors_by_round[ss.round_no] = job_errors
    ss.error_history = (ss.error_history + job_errors)[-50:]
    ss.jobs.pop(ss.round_no, None)
    ss.failed = not result
    if result:
        ss.question = result
        ss.used_domains.add(result["site_name"])
        if (ss.round_no < ROUNDS and ss.round_no + 1 not in ss.jobs
                and not high_traffic):
            start_job(ss.round_no + 1)  # 高負荷時は次ラウンドの先読みを停止

q = ss.question
if q is None:
    st.error(T("not_found"))
    st.info(T("research_info"))
    session_errors = ss.errors_by_round.get(ss.round_no, ss.error_history[-12:])
    if session_errors:
        with st.expander(T("diag_log")):
            st.code("\n".join(session_errors[-12:]), language=None)
    else:
        st.caption(T("no_errors"))
    cooldown = research_cooldown_remaining(ss)
    if cooldown > 0:
        st.caption(T("research_wait", cool=RESEARCH_COOLDOWN_SEC, wait=cooldown))
    if st.button(T("research"), type="primary"):
        if research_cooldown_remaining(ss) > 0:
            st.warning(T("research_wait", cool=RESEARCH_COOLDOWN_SEC,
                         wait=research_cooldown_remaining(ss)))
        else:
            ss.last_research_at = time.time()
            ss.salts[ss.round_no] = ss.salts.get(ss.round_no, 0) + 1
            ss.failed = False
            st.rerun()
    st.stop()

st.markdown(f"### ROUND {ss.round_no} / {ROUNDS}")
st.write(T("question"))
st.caption(T("question_caption"))

render_sandboxed(q["doc"], height=680)  # ← 操作系より先に描画して位置を固定

if not ss.answered:
    guess = st.slider(T("guess"), MIN_YEAR, MAX_YEAR, (MIN_YEAR + MAX_YEAR) // 2,
                      key=f"guess_{ss.code}_{ss.round_no}")
    for hint in q["hints"][:ss.hints_used]:
        label, text = hint_text(hint, LANG)
        st.info(f"💡 {label}：{text}" if LANG == "ja" else f"💡 {label}: {text}")
    left = cfg["hints"] - ss.hints_used
    c1, c2 = st.columns(2)
    if cfg["hints"] > 0 and c1.button(
        T("hint_button", left=left, pct=int(cfg["hint_cost"] * 100)),
        disabled=left <= 0, **BTN,
    ):
        ss.hints_used += 1
        st.rerun()
    if c2.button(T("answer"), type="primary", **BTN):
        error = abs(int(guess) - q["year"])
        base, mult, points = score_for(error, ss.difficulty, ss.hints_used)
        ss.last = {"guess": int(guess), "error": error, "base": base, "mult": mult, "points": points,
                   "hints": ss.hints_used}
        ss.total_score += points
        ss.history.append({T("hist_round"): ss.round_no, T("hist_site"): q["site_name"],
                           T("hist_guess"): T("hist_year", y=int(guess)),
                           T("hist_correct"): T("hist_year", y=q["year"]),
                           T("hist_error"): T("hist_diff", n=error),
                           T("hist_hints"): ss.hints_used, T("hist_points"): points})
        ss.answered = True
        st.rerun()
else:
    r = ss.last
    st.divider()
    st.subheader(T("result"))
    a, b, c = st.columns(3)
    a.metric(T("your_guess"), T("year_suffix", y=r["guess"]))
    b.metric(T("correct"), T("year_suffix", y=q["year"]))
    c.metric(T("this_score"), f"{r['points']:,} / {MAX_POINTS:,}")
    if r["error"] == 0:
        st.success(T("exact"))
    else:
        st.info(T("diff", n=r["error"]))
    if r["hints"]:
        st.caption(T("hint_adjust", base=r["base"], mult=r["mult"], n=r["hints"]))
    st.write(T("site_name", v=q["site_name"]))
    st.write(T("original_url", v=q["original_url"]))
    st.write(T("saved_at", v=q["timestamp"]))
    st.write(T("period", period=format_period(q, LANG), attempt=q["attempt"]))
    st.markdown(T("open_archive", url=q["wayback_url"]))
    st.dataframe(ss.history, hide_index=True, **DF)

    last_round = ss.round_no >= ROUNDS
    if st.button(T("final_result") if last_round else T("next_round"), type="primary", **BTN):
        ss.round_no += 1
        ss.question, ss.answered, ss.hints_used = None, False, 0
        st.rerun()

st.caption(T("footer"))
