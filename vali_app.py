#!/usr/bin/env python3
"""
Синхронизация Vali Компютърс -> Shopify.

Сваля продуктите от API-то на Vali (с API ключ), сравнява ги с продуктите, които вече са в магазина
(качени от Асбис) по баркод, SKU и име. Ако Vali е по-евтин, продуктът в магазина минава на Vali
(цена и наличност от Vali, описанието и снимките остават). Ако продуктът го няма в магазина, се качва нов.

Работи само с Python (без допълнително инсталиране). Отваря се в браузъра на твоя компютър
и не е достъпно от интернет.
"""
import json
import os
import re
import sys
import threading
import urllib.request
import webbrowser
import hashlib
import subprocess
import time
import urllib.error
import urllib.parse
import uuid
import datetime
import html as htmllib
import io
import sqlite3
import zlib
import zipfile
from html.parser import HTMLParser
import xml.etree.ElementTree as ET
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import urlparse

BASE = Path(__file__).resolve().parent


def _home():
    """Под Windows настройките са в постоянна папка на потребителя (%APPDATA%\\ValiSync). Другаде (и в GitHub) – до файла."""
    env = os.environ.get("VALI_HOME", "").strip()
    if env:
        h = Path(env)
    elif sys.platform.startswith("win") and os.environ.get("APPDATA"):
        h = Path(os.environ["APPDATA"]) / "ValiSync"
    else:
        return BASE
    h.mkdir(parents=True, exist_ok=True)
    return h


HOME = _home()
DATA = HOME / "data"
DATA.mkdir(exist_ok=True)
SETTINGS_FILE = HOME / "settings.json"
CLOUD_SETTINGS_FILE = HOME / "cloud-settings.json"
DB_FILE = DATA / "vali.db"
ASBIS_FILE = DATA / "asbis_prices.json"
SHOP_INDEX_FILE = DATA / "shop_index.json"
PORT = int(os.environ.get("APP_PORT", "8766"))
APP_VERSION = "9"
VALI_BASE = "https://www.vali.bg"

OWN_TAG = "vali-owned"          # по този таг приложението за Асбис разбира, че не трябва да пипа цената и бройките
SUPPLIER_TAG = "Доставчик: Vali"
CREATED_TAG = "vali-sync"
ON_REQUEST = "по заявка"

DEFAULT_SETTINGS = {
    "vali_token": "", "vali_base": VALI_BASE, "per_page": 100,
    "price_field": "partner", "use_promo": True,
    "asbis_price_url": "",
    "vat_rate": 20.0, "default_markup": 15.0, "markup_rules": [], "conflict_priority": "group",
    "status_qty": {},               # {ID на статус: бройки в магазина}
    "category_mappings": {},        # {ID на категория във Vali: име на колекция в магазина}
    "category_collections": {},     # {име на колекция: gid://shopify/Collection/...}
    "compete": True, "min_diff_pct": 0.5, "take_when_asbis_out": True, "takeover_markup": "same",
    "match_by": {"barcode": True, "sku": True, "name": True}, "match_ignore": [],
    "shopify_shop": "", "shopify_client_id": "", "shopify_client_secret": "", "shopify_api_version": "2026-07",
    "new_product_status": "DRAFT", "auto_create_new": True, "skip_no_image": True, "status_tags": True,
    "title_mode": "full", "sku_in_description": True, "update_hours": 1, "full_refresh_days": 7,
    "hidden_spec_patterns": None,
    "cloud_key": "",                # ключ за криптиране на данните в публичното хранилище в GitHub
}


# ---------- помощни ----------
def num(v, default=None):
    try:
        x = float(str(v).replace(",", ".").strip())
    except (ValueError, TypeError):
        return default
    return max(-90.0, min(1000.0, x))


def intclamp(v, lo, hi, default):
    try:
        return max(lo, min(hi, int(float(v))))
    except (ValueError, TypeError):
        return default


def safe_replace(tmp, dest):
    """Windows понякога заключва файла за миг (антивирус, OneDrive) – опитваме пак, накрая записваме директно."""
    err = None
    for _ in range(10):
        try:
            tmp.replace(dest)
            return
        except OSError as e:
            err = e
            time.sleep(0.4)
    try:
        dest.write_bytes(tmp.read_bytes())
        try:
            tmp.unlink()
        except OSError:
            pass
    except OSError:
        raise err


def good_url(u):
    """Прави адреса на снимка/видео приемлив за Shopify или връща празно."""
    u = (u or "").strip()
    if not re.match(r"^https?://[^\s/]+", u, re.I) or len(u) > 2000 or re.search(r"[<>\"\x00-\x1f]", u):
        return ""
    return urllib.parse.quote(u, safe="%/:?&=#+;,@!$'()*~[]-._")
def fix_xml(text):
    """Файлът на доставчика има голи '&' (напр. 'Temperature & Humidity'), които строгият XML не приема."""
    text = re.sub(r"^\s*<\?xml[^>]*\?>", "", text)
    text = re.sub(r"[\x00-\x08\x0b\x0c\x0e-\x1f]", "", text)
    text = re.sub(r"&(?!(?:amp|lt|gt|quot|apos|#\d+|#x[0-9a-fA-F]+);)", "&amp;", text)
    return text


def decode_bytes(raw):
    try:
        return raw.decode("utf-8")
    except UnicodeDecodeError:
        return raw.decode("cp1251", errors="replace")


def to_float(v):
    try:
        return float(str(v).replace(",", ".").strip())
    except ValueError:
        return None
def check_url(url):
    if not url.lower().startswith(("http://", "https://")):
        raise ValueError("Линкът трябва да започва с http:// или https://. Копирай го отново от доставчика.")
    try:
        url.encode("ascii")
    except UnicodeEncodeError:
        raise ValueError("Линкът съдържа непозволени знаци (например кирилица или интервал). Копирай го отново от доставчика.")
    return url
OLD_HIDDEN_SPECS = [
    "пакет", "кашон", "Retail Packaging", "Economic operator", "Postal address",
    "Electronic address", "EAN код", "Гаранционни продукти", "Критерии за валидност", "Гаранция Срок бележки",
]
DEFAULT_HIDDEN_SPECS = ["пакет", "кашон", "Retail Packaging", "Гаранционни продукти", "Критерии за валидност", "Гаранция Срок бележки"]

_SKIP_TAGS = {"style", "script", "noscript", "svg", "button", "select", "form", "head", "title"}
_BLOCK_TAGS = {"div", "section", "article", "header", "footer", "figure", "center", "main", "aside", "nav"}
_KEEP_TAGS = {"p", "br", "ul", "ol", "li", "strong", "em", "table", "thead", "tbody", "tr", "th", "td"}
_HEAD_MAP = {"h1": "h2", "h2": "h3", "h3": "h4", "h4": "h4", "h5": "h4", "h6": "h4"}
_INLINE_MAP = {"b": "strong", "i": "em"}
_YT = re.compile(r"(?:youtube(?:-nocookie)?\.com/(?:embed|v)/|youtu\.be/)([A-Za-z0-9_-]{6,})")


def _esc(s):
    return htmllib.escape(s, quote=True)


class _Clean(HTMLParser):
    """Оставя само чист текст, заглавия, списъци, таблици и снимки. Махва стилове, скриптове и рамки."""

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.out, self.videos = [], []
        self.skip = 0
        self.cell = 0

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if tag == "iframe":
            m = _YT.search(a.get("src") or "")
            if m and m.group(1) not in self.videos:
                self.videos.append(m.group(1))
            self.skip += 1
            return
        if tag in _SKIP_TAGS:
            self.skip += 1
            return
        if self.skip:
            return
        if tag == "img":
            src = (a.get("data-src") or a.get("src") or "").strip()
            if src.startswith("//"):
                src = "https:" + src
            if src.startswith("http"):
                self.out.append('<img src="%s" alt="%s" style="max-width:100%%;height:auto">' % (_esc(src), _esc(a.get("alt") or "")))
        elif tag in _HEAD_MAP:
            self.out.append("\x00<%s>" % _HEAD_MAP[tag])
        elif tag in _INLINE_MAP:
            self.out.append("<%s>" % _INLINE_MAP[tag])
        elif tag in _KEEP_TAGS:
            if tag in ("li", "td", "th"):
                self.cell += 1
            self.out.append("<br>" if tag == "br" else "<%s>" % tag)
        elif tag in _BLOCK_TAGS and not self.cell:
            self.out.append("\x00")

    def handle_startendtag(self, tag, attrs):
        if tag in ("br", "img"):
            self.handle_starttag(tag, attrs)

    def handle_endtag(self, tag):
        if tag == "iframe" or tag in _SKIP_TAGS:
            if self.skip:
                self.skip -= 1
            return
        if self.skip:
            return
        if tag in _HEAD_MAP:
            self.out.append("</%s>\x00" % _HEAD_MAP[tag])
        elif tag in _INLINE_MAP:
            self.out.append("</%s>" % _INLINE_MAP[tag])
        elif tag in _KEEP_TAGS and tag != "br":
            if tag in ("li", "td", "th"):
                self.cell = max(0, self.cell - 1)
            self.out.append("</%s>" % tag)
        elif tag in _BLOCK_TAGS and not self.cell:
            self.out.append("\x00")

    def handle_data(self, data):
        if self.skip:
            return
        t = re.sub(r"\s+", " ", data)
        if t.strip() or (self.out and not self.out[-1].endswith("\x00")):
            self.out.append(_esc(t))


def clean_description(raw):
    """Връща (чист HTML, списък YouTube номера)."""
    p = _Clean()
    try:
        p.feed(raw or "")
        p.close()
    except Exception:
        pass
    parts, last = [], None
    for seg in "".join(p.out).split("\x00"):
        seg = seg.strip()
        if not seg:
            continue
        if not re.search(r"<(p|h[2-4]|ul|ol|li|table|thead|tbody|tr|th|td)\b", seg):
            if not re.sub(r"<[^>]+>|\s|&nbsp;", "", seg) and "<img" not in seg:
                continue
            seg = "<p>%s</p>" % seg
        if seg == last:
            continue
        parts.append(seg)
        last = seg
    html = re.sub(r"<p>(\s|<br>)*</p>", "", "\n".join(parts))
    return html, p.videos


def clean_value(v):
    v = re.sub(r"<br\s*/?>", "\x01", str(v), flags=re.I)
    v = htmllib.unescape(re.sub(r"<[^>]+>", "", v))
    v = re.sub(r"\s*\x01\s*", ", ", v).strip(" ,")
    return re.sub(r"\s+", " ", v)


MFR_KEYS = ("economic operator", "postal address", "electronic address")
LABELS = {
    "EAN код": "Баркод (EAN)",
    "Economic operator in EU / authorized representative": "Икономически оператор / упълномощен представител в ЕС",
    "Postal address": "Адрес",
    "Electronic address": "Имейл",
}
STATUS_LABELS = {"да": ("Наличен", "ok"), "ограничено": ("Ограничен", "warn")}


def status_label(avail):
    a = (avail or "").strip()
    if a.isdigit():
        return ("Наличен · %s бр." % a if int(a) > 0 else "Няма наличност"), ("ok" if int(a) > 0 else "bad")
    return STATUS_LABELS.get(a.casefold(), (a or "—", ""))


def visible_specs(specs, patterns):
    pats = [x.casefold() for x in patterns if str(x).strip()]
    shown, hidden = [], []
    for name, value in specs:
        if not name or not value:
            continue
        (hidden if any(p in name.casefold() for p in pats) else shown).append((name, value))
    return shown, hidden


def split_specs(shown):
    main, mfr = [], []
    for n, v in shown:
        (mfr if any(k in n.casefold() for k in MFR_KEYS) else main).append((n, v))
    return main, mfr


def table_html(title, rows):
    if not rows:
        return ""
    body = "".join("<tr><th>%s</th><td>%s</td></tr>" % (_esc(LABELS.get(n, n)), _esc(v)) for n, v in rows)
    return "<h3>%s</h3>\n<table><tbody>%s</tbody></table>" % (_esc(title), body)



def clean_rules(rules):
    out = []
    for r in rules or []:
        if not isinstance(r, dict):
            continue
        pct = num(r.get("pct"))
        if pct is None:
            continue
        sc = r.get("scope")
        brand = str(r.get("brand", "")).strip()
        group = str(r.get("group", "")).strip()
        if sc == "group" and group:
            out.append({"scope": "group", "group": group, "pct": pct})
        elif sc == "brand" and brand:
            out.append({"scope": "brand", "brand": brand, "pct": pct})
        elif sc == "brand_group" and brand and group:
            out.append({"scope": "brand_group", "brand": brand, "group": group, "pct": pct})
    return out


def clean_settings(d):
    s = json.loads(json.dumps(DEFAULT_SETTINGS))
    for k in ("vali_token", "asbis_price_url", "shopify_shop", "shopify_client_id", "shopify_client_secret"):
        s[k] = str(d.get(k, "") or "").strip()
    s["vali_base"] = (str(d.get("vali_base") or VALI_BASE).strip().rstrip("/")) or VALI_BASE
    s["per_page"] = intclamp(d.get("per_page", 100), 10, 1000, 100)
    s["price_field"] = "client" if d.get("price_field") == "client" else "partner"
    for k, dv in (("use_promo", True), ("compete", True), ("take_when_asbis_out", True),
                  ("auto_create_new", True), ("skip_no_image", True), ("status_tags", True), ("sku_in_description", True)):
        s[k] = (d.get(k, dv) is not False) if dv else (d.get(k) is True)
    s["vat_rate"] = min(max(num(d.get("vat_rate"), 20.0), 0.0), 100.0)
    s["default_markup"] = num(d.get("default_markup"), 15.0)
    s["min_diff_pct"] = min(max(num(d.get("min_diff_pct"), 0.5), 0.0), 50.0)
    s["markup_rules"] = clean_rules(d.get("markup_rules"))
    s["conflict_priority"] = "brand" if d.get("conflict_priority") == "brand" else "group"
    s["takeover_markup"] = "rules" if d.get("takeover_markup") == "rules" else "same"
    mb = d.get("match_by") if isinstance(d.get("match_by"), dict) else {}
    s["match_by"] = {k: mb.get(k, True) is not False for k in ("barcode", "sku", "name")}
    s["match_ignore"] = sorted({str(x).strip() for x in (d.get("match_ignore") or []) if str(x).strip()})
    for k, v in (d.get("status_qty") or {}).items():
        try:
            s["status_qty"][str(k)] = max(0, int(float(v)))
        except (ValueError, TypeError):
            pass
    for k, v in (d.get("category_mappings") or {}).items():
        v = str(v or "").strip()
        if v:
            s["category_mappings"][str(k)] = v[:255]
    for k, v in (d.get("category_collections") or {}).items():
        if str(v).startswith("gid://shopify/Collection/"):
            s["category_collections"][str(k)] = str(v)
    s["shopify_api_version"] = str(d.get("shopify_api_version") or "2026-07").strip()
    s["new_product_status"] = "ACTIVE" if d.get("new_product_status") == "ACTIVE" else "DRAFT"
    s["title_mode"] = "short" if d.get("title_mode") == "short" else "full"
    s["update_hours"] = intclamp(d.get("update_hours", 1), 1, 24, 1)
    s["full_refresh_days"] = intclamp(d.get("full_refresh_days", 7), 1, 30, 7)
    s["cloud_key"] = str(d.get("cloud_key") or "").strip()[:200]
    pats = d.get("hidden_spec_patterns")
    if isinstance(pats, list):
        s["hidden_spec_patterns"] = [str(x).strip() for x in pats if str(x).strip()][:100]
    else:
        s["hidden_spec_patterns"] = list(DEFAULT_HIDDEN_SPECS)
    return s


ENV_SETTINGS = {"VALI_API_TOKEN": "vali_token", "SHOPIFY_SHOP": "shopify_shop", "SHOPIFY_CLIENT_ID": "shopify_client_id",
                "SHOPIFY_CLIENT_SECRET": "shopify_client_secret", "PRICE_FEED_URL": "asbis_price_url",
                "ASBIS_PRICE_FEED_URL": "asbis_price_url"}


def load_settings():
    d = {}
    env_json = os.environ.get("VALI_SETTINGS", "").strip()  # в публичния GitHub настройките са в скрит Secret
    if env_json:
        d = parse_cloud_settings(env_json)
    for f in (() if d else (SETTINGS_FILE, CLOUD_SETTINGS_FILE)):
        if f.exists():
            try:
                d = json.loads(f.read_text(encoding="utf-8"))
                break
            except (ValueError, OSError):
                d = {}
    for env, key in ENV_SETTINGS.items():  # в облака (GitHub) ключовете идват от скритите данни (Secrets)
        if os.environ.get(env, "").strip():
            d[key] = os.environ[env].strip()
    return clean_settings(d)


def parse_cloud_settings(raw):
    """Чете VALI_SETTINGS: кодиран вид (b64:...) или обикновен JSON. Търпи интервали, нови редове и кавички около текста."""
    import base64
    txt = re.sub(r"\s+", "", raw) if raw.strip().startswith(("b64:", "eyJ")) else raw.strip()
    txt = txt.strip("`'\" \n\r\t")
    cands = []
    if txt.startswith("b64:"):
        cands.append(txt[4:])
    elif not txt.startswith("{"):
        cands.append(txt)
    for c in cands:
        try:
            return json.loads(base64.urlsafe_b64decode(c + "=" * (-len(c) % 4)).decode("utf-8"))
        except (ValueError, UnicodeDecodeError):
            pass
    try:
        d = json.loads(txt if txt.startswith("{") else raw)
        if isinstance(d, dict):
            return d
    except ValueError:
        pass
    raise SystemExit("VALI_SETTINGS в GitHub Secrets не се чете (дължина %d знака, започва с «%s», завършва с «%s»). "
                     "В приложението натисни „2) Покажи скритите стойности“ → Копирай до VALI_SETTINGS и замени Secret-а – текстът трябва да започва с b64:"
                     % (len(raw), raw.strip()[:4], raw.strip()[-3:]))


def save_settings(s):
    tmp = SETTINGS_FILE.with_suffix(".tmp")
    tmp.write_text(json.dumps(s, ensure_ascii=False, indent=2), encoding="utf-8")
    safe_replace(tmp, SETTINGS_FILE)


# ---------- GitHub (публично хранилище): криптиране на данните ----------
SEAL_MAGIC = b"VSE1"


def _keys(secret):
    sb = secret.encode("utf-8")
    return hashlib.sha256(b"vali-enc|" + sb).digest(), hashlib.sha256(b"vali-mac|" + sb).digest()


def _xor_stream(key, nonce, data):
    blocks = bytearray()
    n = (len(data) + 63) // 64
    for c in range(n):
        blocks += hashlib.sha512(key + nonce + c.to_bytes(8, "big")).digest()
    if not data:
        return b""
    x = int.from_bytes(data, "big") ^ int.from_bytes(bytes(blocks[:len(data)]), "big")
    return x.to_bytes(len(data), "big")


def seal(data, secret):
    """Криптира (поток от SHA-512 + проверка HMAC-SHA256). Без ключа съдържанието не се чете."""
    import hmac
    ek, mk = _keys(secret)
    nonce = os.urandom(16)
    ct = _xor_stream(ek, nonce, zlib.compress(data, 6))
    tag = hmac.new(mk, nonce + ct, hashlib.sha256).digest()
    return SEAL_MAGIC + nonce + tag + ct


def unseal(blob, secret):
    import hmac
    if blob[:4] != SEAL_MAGIC:
        raise ValueError("непознат формат")
    ek, mk = _keys(secret)
    nonce, tag, ct = blob[4:20], blob[20:52], blob[52:]
    if not hmac.compare_digest(tag, hmac.new(mk, nonce + ct, hashlib.sha256).digest()):
        raise ValueError("грешен ключ VALI_STATE_KEY или повреден файл")
    return zlib.decompress(_xor_stream(ek, nonce, ct))


def sealed_pairs():
    return [(DATA / "vali_state.enc", DATA / "vali_state.json"), (DATA / "vali.db.enc", DATA / "vali.db")]


_SEAL_SEEN = {}


def cloud_unpack(secret):
    for enc, plain in sealed_pairs():
        if enc.exists():
            try:
                raw = unseal(enc.read_bytes(), secret)
            except (ValueError, zlib.error) as e:
                if plain.name == "vali.db":
                    print("Кешът с данните от Vali не се отваря (%s) – ще се свалят наново." % e)
                else:
                    print("Файлът data/vali_state.enc не се отваря (%s) – списъкът със свързаните продукти ще се възстанови от магазина." % e)
                continue
            plain.write_bytes(raw)
            _SEAL_SEEN[plain.name] = hashlib.sha256(raw).hexdigest()


def cloud_pack(secret):
    for enc, plain in sealed_pairs():
        if plain.exists():
            raw = plain.read_bytes()
            h = hashlib.sha256(raw).hexdigest()
            if _SEAL_SEEN.get(plain.name) != h or not enc.exists():  # презаписва се само при промяна
                enc.write_bytes(seal(raw, secret))


def ensure_cloud_key():
    s = load_settings()
    if not s["cloud_key"]:
        import secrets as _secrets
        s["cloud_key"] = _secrets.token_urlsafe(32)
        save_settings(s)
    return s


def cloud_settings_json(s):
    d = dict(s)
    for key in set(ENV_SETTINGS.values()) | {"cloud_key"}:
        d.pop(key, None)
    return json.dumps(d, ensure_ascii=False, separators=(",", ":"))


def cloud_secrets():
    import base64
    s = ensure_cloud_key()
    enc = "b64:" + base64.urlsafe_b64encode(cloud_settings_json(s).encode("utf-8")).decode("ascii").rstrip("=")
    return {"VALI_SETTINGS": enc, "VALI_STATE_KEY": s["cloud_key"], "size": len(enc)}


def cloud_export():
    """ZIP за ПУБЛИЧНО хранилище в GitHub: само приложението, графикът и КРИПТИРАНОТО състояние.
    Ключове, линкове, надценки и цени не влизат в него – те са в Secrets."""
    s = ensure_cloud_key()
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w", zipfile.ZIP_DEFLATED) as z:
        z.write(Path(__file__).resolve(), "vali_app.py")
        z.writestr(".github/workflows/vali-sync.yml", WORKFLOW_YML)
        z.writestr(".gitignore", "data/*\n!data/vali_state.enc\nsettings.json\ncloud-settings.json\n__pycache__/\n")
        if STATE_FILE.exists():
            z.writestr("data/vali_state.enc", seal(STATE_FILE.read_bytes(), s["cloud_key"]))
        z.writestr("README.md", "# Синхронизация Vali → Shopify\n\nАвтоматично обновяване на цени и наличности. Данните са криптирани.\n")
    return buf.getvalue()


WORKFLOW_YML = """name: Синхронизация с Vali
on:
  schedule:
    - cron: "37 * * * *"   # всеки час в :37 (Асбис върви в друга минута)
  workflow_dispatch:
permissions:
  contents: write
concurrency:
  group: vali-sync
  cancel-in-progress: false
jobs:
  sync:
    runs-on: ubuntu-latest
    timeout-minutes: 150
    steps:
      - uses: actions/checkout@v4
      - uses: actions/setup-python@v5
        with:
          python-version: "3.12"
      - name: Данни от Vali (криптирани, пазят се между пусканията)
        uses: actions/cache@v4
        with:
          path: data/vali.db.enc
          key: vali-db-${{ github.run_id }}
          restore-keys: vali-db-
      - name: Синхронизация
        env:
          VALI_HOME: ${{ github.workspace }}
          VALI_SETTINGS: ${{ secrets.VALI_SETTINGS }}
          VALI_STATE_KEY: ${{ secrets.VALI_STATE_KEY }}
          VALI_API_TOKEN: ${{ secrets.VALI_API_TOKEN }}
          SHOPIFY_SHOP: ${{ secrets.SHOPIFY_SHOP }}
          SHOPIFY_CLIENT_ID: ${{ secrets.SHOPIFY_CLIENT_ID }}
          SHOPIFY_CLIENT_SECRET: ${{ secrets.SHOPIFY_CLIENT_SECRET }}
          ASBIS_PRICE_FEED_URL: ${{ secrets.ASBIS_PRICE_FEED_URL }}
        run: python vali_app.py --sync update
      - name: Запази състоянието (криптирано)
        if: always()
        run: |
          git config user.name "vali-sync"
          git config user.email "actions@users.noreply.github.com"
          git add data/vali_state.enc 2>/dev/null || true
          git diff --cached --quiet || (git commit -m "Vali: състояние" && git pull --rebase && git push)
"""


# ---------- Vali API ----------
class ValiError(Exception):
    pass


def vali_url(s, path, params=None):
    base = os.environ.get("VALI_BASE_URL") or s.get("vali_base") or VALI_BASE  # променливата е за тестове
    return base.rstrip("/") + path + (("?" + urllib.parse.urlencode(params)) if params else "")


def vali_get(s, path, params=None, retries=5):
    tok = (s.get("vali_token") or "").strip()
    if not tok:
        raise ValiError("Липсва API ключ (токен) от Vali. Постави го в раздел „Админ панел“.")
    url = vali_url(s, path, params)
    last = ""
    for attempt in range(retries):
        req = urllib.request.Request(url, headers={"Accept": "application/json", "Authorization": "Bearer " + tok,
                                                   "User-Agent": "Mozilla/5.0 ValiSync"})
        try:
            with urllib.request.urlopen(req, timeout=240) as r:
                raw = r.read()
        except urllib.error.HTTPError as e:
            try:
                body = re.sub(r"\s+", " ", re.sub(r"<[^>]+>", " ", e.read().decode("utf-8", "replace")))[:200]
            except Exception:
                body = ""
            if e.code in (401, 403):
                raise ValiError("Vali отказа достъп (HTTP %d). Провери API ключа – копирай го отново, без интервали.%s" % (e.code, (" Отговор: " + body) if body else ""))
            if e.code == 400:
                raise ValiError("Vali върна грешка 400: %s" % body)
            if e.code == 404:
                raise ValiError("Адресът %s не е намерен при Vali (404)." % path)
            if e.code == 429 or e.code >= 500:
                last = "HTTP %d" % e.code
                time.sleep(min(2 ** attempt * 3, 60))
                continue
            raise ValiError("Vali върна грешка HTTP %d. %s" % (e.code, body))
        except (urllib.error.URLError, TimeoutError, OSError) as e:
            last = type(e).__name__
            time.sleep(min(2 ** attempt * 3, 60))
            continue
        try:
            return json.loads(decode_bytes(raw))
        except ValueError:
            head = re.sub(r"\s+", " ", decode_bytes(raw[:300]))
            raise ValiError("Отговорът от Vali не е JSON (започва с: «%s»)." % head[:160])
    raise ValiError("Vali не отговаря (%s). Опитай по-късно." % last)


LIST_KEYS = ("items", "products", "data", "categories", "statuses", "manufacturers", "documents", "result")


def page_items(j):
    if isinstance(j, list):
        return j
    if isinstance(j, dict):
        for k in LIST_KEYS:
            v = j.get(k)
            if isinstance(v, list):
                return v
            if isinstance(v, dict):  # напр. {"products": {"product": [...]}}
                for vv in v.values():
                    if isinstance(vv, list):
                        return vv
        for v in j.values():
            if isinstance(v, list) and v and isinstance(v[0], dict):
                return v
    return []


def vali_pages(s, path):
    """Връща (продукти от страницата, общ брой) за всяка страница."""
    pp = s["per_page"]
    page = 1
    while page <= 2000:
        j = vali_get(s, path, {"page": page, "per_page": pp})
        items = page_items(j)
        total = last = None
        if isinstance(j, dict):
            total = j.get("total_items") or j.get("total")
            last = j.get("last_page")
        else:
            last = 1
        try:
            total = int(total) if total is not None else None
        except (ValueError, TypeError):
            total = None
        yield items, total
        if not items:
            break
        try:
            last = int(last) if last is not None else None
        except (ValueError, TypeError):
            last = None
        if last is not None and page >= last:
            break
        if last is None and not (isinstance(j, dict) and j.get("next_page_url")) and len(items) < pp:
            break
        page += 1


def ml(v, lang="bg"):
    """Текст на български от многоезично поле [{language_code, text}]."""
    if v is None:
        return ""
    if isinstance(v, (str, int, float)):
        return str(v)
    if isinstance(v, dict):
        if "item" in v:
            return ml(v["item"], lang)
        if "text" in v:
            return ml(v["text"], lang)
        if lang in v or "en" in v:
            return ml(v.get(lang) or v.get("en"), lang)
        return ""
    if isinstance(v, list):
        pick = None
        for code in (lang, "en"):
            for it in v:
                if isinstance(it, dict) and str(it.get("language_code", "")).lower() == code:
                    pick = it
                    break
            if pick is not None:
                break
        if pick is None and v:
            pick = v[0]
        return ml(pick, lang)
    return str(v)


def ids_of(v):
    if isinstance(v, dict):
        v = v.get("category") or v.get("item") or [v]
        if isinstance(v, dict):
            v = [v]
    out = []
    for x in v or []:
        i = x.get("id") if isinstance(x, dict) else x
        if i not in (None, ""):
            out.append(str(i).strip())
    return out


def hrefs(v):
    if isinstance(v, dict):
        v = v.get("image") or v.get("item") or [v]
        if isinstance(v, dict):
            v = [v]
    out = []
    for x in (v if isinstance(v, list) else ([v] if v else [])):
        u = (x.get("href") or x.get("url") or x.get("src") or "") if isinstance(x, dict) else str(x)
        u = str(u).strip()
        if u.startswith("//"):
            u = "https:" + u
        elif u.startswith("/"):
            u = VALI_BASE + u
        if u and u not in out:
            out.append(u)
    return out


def sid(v):
    if isinstance(v, dict):
        v = v.get("id")
    return "" if v is None else str(v).strip()


def make_rec(p):
    man = p.get("manufacturer")
    if isinstance(man, (dict, list)):
        man = ml(man.get("name") if isinstance(man, dict) else man)
    return {
        "id": str(p.get("id", "")).strip(), "ref": str(p.get("reference_number") or "").strip(),
        "model": str(p.get("model") or "").strip(), "barcode": str(p.get("barcode") or "").strip(),
        "name": re.sub(r"\s+", " ", ml(p.get("name"))).strip(), "brand": str(man or "").strip(),
        "mid": str(p.get("manufacturer_id") or "").strip(), "status": sid(p.get("status")), "cats": ids_of(p.get("categories")),
        "partner": to_float(p.get("price_partner")), "promo": to_float(p.get("price_promo")),
        "client": to_float(p.get("price_client")), "client_promo": to_float(p.get("price_client_promo")),
        "show": str(p.get("show", "1")).strip().lower() not in ("0", "false"),
        "images": hrefs(p.get("images")), "weight": to_float(p.get("weight")),
    }


def vali_cost(r, s):
    """Доставна цена без ДДС (Vali дава всички цени в евро без ДДС)."""
    base, promo = (r["client"], r["client_promo"]) if s["price_field"] == "client" else (r["partner"], r["promo"])
    c = base if base and base > 0 else None
    if s["use_promo"] and promo and promo > 0 and (c is None or promo < c):
        c = promo
    return c


# --- локална база с данните от Vali ---
def db():
    con = sqlite3.connect(DB_FILE, timeout=30)
    con.execute("CREATE TABLE IF NOT EXISTS full(id TEXT PRIMARY KEY, data BLOB, at REAL)")
    con.execute("CREATE TABLE IF NOT EXISTS basic(id TEXT PRIMARY KEY, data BLOB)")
    con.execute("CREATE TABLE IF NOT EXISTS meta(k TEXT PRIMARY KEY, v TEXT)")
    return con


def pack(o):
    return zlib.compress(json.dumps(o, ensure_ascii=False).encode("utf-8"))


def unpack(b):
    return json.loads(zlib.decompress(b).decode("utf-8"))


def meta_get(con, k, default=None):
    row = con.execute("SELECT v FROM meta WHERE k=?", (k,)).fetchone()
    if not row:
        return default
    try:
        return json.loads(row[0])
    except ValueError:
        return default


def meta_set(con, k, v):
    con.execute("INSERT OR REPLACE INTO meta VALUES (?,?)", (k, json.dumps(v, ensure_ascii=False)))


JOB = {"state": "idle", "done": 0, "total": 0, "message": "", "error": ""}
JOB_LOCK = threading.Lock()


def set_job(**kw):
    with JOB_LOCK:
        JOB.update(kw)


def refresh_reference(s, con):
    cats = []
    for c in page_items(vali_get(s, "/api/v1/categories")):
        if isinstance(c, dict) and c.get("id") not in (None, ""):
            cats.append({"id": str(c["id"]), "parent": str(c.get("parent") or "0"), "name": ml(c.get("name")).strip() or str(c["id"]),
                         "show": str(c.get("show", "1")) != "0"})
    sts = {}
    try:
        for x in page_items(vali_get(s, "/api/v1/statuses")):
            if isinstance(x, dict) and x.get("id") not in (None, ""):
                sts[str(x["id"])] = ml(x.get("name")).strip() or str(x["id"])
    except ValiError as e:
        slog("Статусите не са свалени: %s" % e)
    mans = {}
    try:
        for x in page_items(vali_get(s, "/api/v1/manufacturers")):
            if isinstance(x, dict) and x.get("id") not in (None, ""):
                def part(o):
                    o = o if isinstance(o, dict) else {}
                    return {k: ml(o.get(k)).strip() for k in ("name", "email", "address")}
                mans[str(x["id"])] = {"name": ml(x.get("name")).strip(), "info": part(x.get("information")), "eu": part(x.get("eu_representative"))}
    except ValiError as e:
        slog("Производителите не са свалени: %s" % e)
    if cats:
        meta_set(con, "categories", cats)
    if sts:
        meta_set(con, "statuses", sts)
    if mans:
        meta_set(con, "manufacturers", mans)
    return len(cats)


def refresh_vali(s, full=False):
    """Сваля списъка с наличните продукти (цени и статуси). При full=True – и всички данни (описания, снимки)."""
    con = db()
    try:
        refresh_reference(s, con)
        con.commit()
        before = con.execute("SELECT COUNT(*) FROM basic").fetchone()[0]
        path = "/api/v1/products/full" if full else "/api/v1/products"
        set_job(state="downloading", done=0, total=0, message="Сваляне на продуктите от Vali…")
        seen, now = 0, time.time()
        con.execute("DELETE FROM basic")  # в една транзакция: при грешка старите данни остават
        try:
            for items, total in vali_pages(s, path):
                for p in items:
                    if not isinstance(p, dict):
                        continue
                    i = str(p.get("id", "")).strip()
                    if not i:
                        continue
                    blob = pack(p)
                    con.execute("INSERT OR REPLACE INTO basic VALUES (?,?)", (i, blob))
                    if full:
                        con.execute("INSERT OR REPLACE INTO full VALUES (?,?,?)", (i, blob, now))
                    seen += 1
                set_job(done=seen, total=total or seen)
            if seen == 0:
                raise ValiError("Vali не върна нито един продукт. Провери API ключа.")
            if before > 50 and seen < 0.5 * before:
                raise ValiError("Vali върна само %d продукта (досега %d). Изглежда непълно – нищо не е променено." % (seen, before))
            try:
                hidden = page_items(vali_get(s, "/api/v1/products/hidden"))
                meta_set(con, "hidden", [str(x.get("id")) for x in hidden if isinstance(x, dict) and x.get("id") is not None])
            except ValiError as e:
                slog("Списъкът със скрити продукти не е свален: %s" % e)
            meta_set(con, "basic_at", now)
            if full:
                meta_set(con, "full_at", now)
            con.commit()
        except BaseException:
            con.rollback()
            raise
        missing = [] if full else [r[0] for r in con.execute("SELECT id FROM basic WHERE id NOT IN (SELECT id FROM full)")]
    finally:
        con.close()
    added = fetch_missing_full(s, missing[:300]) if missing else 0
    return seen, added


def fetch_missing_full(s, ids):
    """Пълните данни (описание, снимки, баркод) за нови продукти, които ги няма в локалната база."""
    con = db()
    n = 0
    try:
        for i in ids:
            try:
                j = vali_get(s, "/api/v1/product/%s/full" % urllib.parse.quote(i), retries=3)
            except ValiError as e:
                slog("Пълни данни за %s: %s" % (i, e))
                continue
            p = j if isinstance(j, dict) and "id" in j else next(iter(page_items(j)), None)
            if isinstance(j, dict) and p is None:
                for v in j.values():
                    if isinstance(v, dict) and "id" in v:
                        p = v
                        break
            if isinstance(p, dict):
                con.execute("INSERT OR REPLACE INTO full VALUES (?,?,?)", (i, pack(p), time.time()))
                n += 1
                if n % 25 == 0:
                    con.commit()
                    set_job(message="Пълни данни за нови продукти: %d" % n)
        con.commit()
    finally:
        con.close()
    return n


def vali_age_days():
    if not DB_FILE.exists():
        return 999
    con = db()
    try:
        at = meta_get(con, "full_at")
    finally:
        con.close()
    return (time.time() - at) / 86400 if at else 999


_VC = {"key": None}


def fmt_time(ts):
    return datetime.datetime.fromtimestamp(ts).strftime("%d.%m.%Y %H:%M") if ts else None


def load_vali():
    """Всички продукти от Vali: цени/статус от последното сваляне + баркод/модел/снимки от пълните данни."""
    empty = {"recs": [], "cats": [], "paths": {}, "statuses": {}, "mans": {}, "hidden": set(), "basic_at": None, "full_at": None, "full_count": 0}
    if not DB_FILE.exists():
        return empty
    key = DB_FILE.stat().st_mtime
    if _VC.get("key") == key:
        return _VC["data"]
    con = db()
    try:
        full_light = {}
        for i, d in con.execute("SELECT id, data FROM full"):
            try:
                full_light[i] = make_rec(unpack(d))
            except (ValueError, zlib.error):
                pass
        recs = []
        for i, d in con.execute("SELECT id, data FROM basic"):
            try:
                rb = make_rec(unpack(d))
            except (ValueError, zlib.error):
                continue
            r = dict(full_light.get(i) or rb)
            for k in ("status", "partner", "promo", "client", "client_promo", "show", "ref"):
                if rb.get(k) not in (None, ""):
                    r[k] = rb[k]
            if rb["cats"]:
                r["cats"] = rb["cats"]
            r["id"] = i
            r["has_full"] = i in full_light
            recs.append(r)
        cats = meta_get(con, "categories", []) or []
        data = {"recs": recs, "cats": cats, "paths": cat_paths(cats), "statuses": meta_get(con, "statuses", {}) or {},
                "mans": meta_get(con, "manufacturers", {}) or {}, "hidden": set(meta_get(con, "hidden", []) or []),
                "basic_at": meta_get(con, "basic_at"), "full_at": meta_get(con, "full_at"), "full_count": len(full_light)}
    finally:
        con.close()
    _VC.update(key=key, data=data)
    return data


def full_get(i):
    if not DB_FILE.exists():
        return None
    con = db()
    try:
        row = con.execute("SELECT data FROM full WHERE id=?", (i,)).fetchone()
    finally:
        con.close()
    return unpack(row[0]) if row else None


def cat_paths(cats):
    by = {c["id"]: c for c in cats}
    memo = {}

    def path(i, depth=0):
        if i in memo:
            return memo[i]
        c = by.get(i)
        if not c or depth > 12:
            return ""
        par = path(c["parent"], depth + 1) if c["parent"] not in ("0", "", None) and c["parent"] != i else ""
        memo[i] = (par + " > " if par else "") + c["name"]
        return memo[i]
    return {i: path(i) for i in by}


NOT_AVAILABLE = ("заявка", "няма", "изчерпан", "очаква", "не е налич", "неналич", "без налич", "транзит", "на път", "доставчик",
                 "предварител", "резерв", "спрян", "out of stock", "unavailable", "incoming", "preorder")


def default_qty(name):
    """Бройки по подразбиране за статус на Vali. Всичко, което не е ясно „в наличност“, се брои за НЕналично (0)."""
    n = (name or "").casefold()
    if any(x in n for x in NOT_AVAILABLE) or re.search(r"(^|\s)не(\s|$)", n):
        return 0
    if any(x in n for x in ("огранич", "малко", "последн", "limited")):
        return 2
    if any(x in n for x in ("налич", "склад", "in stock", "available")):
        return 10
    return 0


def status_info(st, D, s):
    name = D["statuses"].get(st) or (("статус " + st) if st else "(без статус)")
    onreq = ON_REQUEST in name.casefold()
    q = s["status_qty"].get(st)
    if q is None:
        q = default_qty(name)
    return name, onreq, (0 if onreq else q)


def stock_tag(name, q):
    if q <= 0:
        return "Наличност: Няма наличност"
    return "Наличност: Ограничен" if ("огранич" in name.casefold() or "малко" in name.casefold()) else "Наличност: Наличен"


def pick_cat(r, s, D):
    """Категорията на Vali, която е свързана с колекция (ако са няколко – най-дълбоката)."""
    best = None
    for c in r["cats"]:
        if c in s["category_mappings"]:
            depth = D["paths"].get(c, "").count(">")
            if best is None or depth > best[0]:
                best = (depth, c)
    if best:
        return best[1], s["category_mappings"][best[1]]
    return (r["cats"][0] if r["cats"] else ""), ""


def make_resolver(s):
    brand_m, group_m, bg_m = {}, {}, {}
    for r in s["markup_rules"]:
        if r["scope"] == "brand":
            brand_m[r["brand"].casefold()] = r["pct"]
        elif r["scope"] == "group":
            group_m[r["group"]] = r["pct"]
        else:
            bg_m[(r["brand"].casefold(), r["group"])] = r["pct"]
    order = ["group", "brand"] if s["conflict_priority"] == "group" else ["brand", "group"]

    def resolve(brand, cats):
        bk = (brand or "").casefold()
        for c in cats:
            if (bk, c) in bg_m:
                return bg_m[(bk, c)], "марка в категория"
        for kind in order:
            if kind == "group":
                for c in cats:
                    if c in group_m:
                        return group_m[c], "категория"
            elif bk in brand_m:
                return brand_m[bk], "марка"
        return s["default_markup"], "обща"
    return resolve


def shop_title(name, code, s):
    name = (name or "").strip()
    if s.get("title_mode") == "short":
        return name.split(",")[0].strip()[:120] or code
    return name[:250] or code


def sku_for(r, model_count):
    m = r["model"].strip()
    if m and model_count.get(m.casefold(), 0) == 1 and len(nsku(m)) >= 3:
        return m
    return "VALI-" + (r["ref"] or r["id"])


# ---------- Асбис: само за сравнение на цените ----------
def refresh_asbis(s):
    url = s["asbis_price_url"]
    if not url:
        return None
    check_url(url)
    req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
    with urllib.request.urlopen(req, timeout=180) as r:
        raw = r.read()
    if b"<PRICE>" not in raw:
        raise ValueError("Линкът към цените на Асбис се отваря, но съдържанието не прилича на файл с цени.")
    root = ET.fromstring(fix_xml(decode_bytes(raw)))
    items = {}
    for p in root.iter("PRICE"):
        def g(t):
            return (p.findtext(t) or "").strip()
        if g("WIC"):
            items[g("WIC")] = {"cost": to_float(g("MY_PRICE")), "avail": g("AVAIL"), "desc": g("DESCRIPTION"), "ean": g("EAN")}
    if not items:
        raise ValueError("Във файла на Асбис няма продукти.")
    tmp = ASBIS_FILE.with_suffix(".tmp")
    tmp.write_text(json.dumps({"at": time.time(), "items": items}, ensure_ascii=False), encoding="utf-8")
    safe_replace(tmp, ASBIS_FILE)
    return len(items)


def load_asbis():
    try:
        return json.loads(ASBIS_FILE.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None


def asbis_ok(avail):
    a = (avail or "").strip().casefold()
    if a == ON_REQUEST:
        return False
    if a.isdigit():
        return int(a) > 0
    return a in ("да", "ограничено")


def asbis_cost_ex(item, s):
    """Доставна цена на Асбис БЕЗ ДДС (за честно сравнение с Vali, чиито цени са без ДДС)."""
    c = item.get("cost") if item else None
    if not c or c <= 0:
        return None
    return c  # MY_PRICE на Асбис е без ДДС – взима се директно, без преизчисляване


# ---------- съвпадения с продуктите в магазина ----------
def nsku(x):
    return re.sub(r"[\W_]+", "", str(x or "")).casefold()


def nbar(x):
    d = re.sub(r"\D", "", str(x or "")).lstrip("0")
    return d if len(d) >= 7 else ""


def nname(x):
    return re.sub(r"[\W_]+", " ", str(x or "").casefold()).strip()


INDEX_Q = """query($a: String) { products(first: 200, after: $a) { nodes { id title tags
  variants(first: 1) { nodes { id sku barcode price inventoryItem { id } } } }
  pageInfo { hasNextPage endCursor } } }"""


def shop_index(client):
    out, after = [], None
    for _ in range(600):
        d = client.gql(INDEX_Q, {"a": after})
        pr = d["products"]
        for n in pr["nodes"]:
            vs = ((n.get("variants") or {}).get("nodes")) or []
            if not vs:
                continue
            v = vs[0]
            out.append({"pid": n["id"], "title": n.get("title") or "", "tags": n.get("tags") or [], "vid": v["id"],
                        "iid": (v.get("inventoryItem") or {}).get("id"), "sku": v.get("sku") or "",
                        "barcode": v.get("barcode") or "", "price": v.get("price")})
        set_sync(message="Чета продуктите от магазина… %d" % len(out))
        if not pr["pageInfo"]["hasNextPage"]:
            break
        after = pr["pageInfo"]["endCursor"]
    try:
        SHOP_INDEX_FILE.write_text(json.dumps({"at": time.time(), "items": out}, ensure_ascii=False), encoding="utf-8")
    except OSError:
        pass
    return out


def load_shop_index():
    try:
        return json.loads(SHOP_INDEX_FILE.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None


def build_matches(D, shop, asbis_items, s, state):
    mine = {e["pid"] for e in state["products"].values()}
    idx = {"bar": {}, "sku": {}, "name": {}}
    amb = {"bar": set(), "sku": set(), "name": set()}

    def put(kind, k, sp):
        if not k:
            return
        cur = idx[kind].get(k)
        if cur and cur["pid"] != sp["pid"]:
            amb[kind].add(k)  # два различни продукта с един и същ ключ – не се ползва
        else:
            idx[kind][k] = sp
    a_by = {nsku(w): a for w, a in (asbis_items or {}).items()}
    for sp in shop:
        if sp["pid"] in mine:
            continue
        put("bar", nbar(sp["barcode"]), sp)
        k = nsku(sp["sku"])
        if len(k) >= 4:
            put("sku", k, sp)
        nm = nname(sp["title"])
        if len(nm) >= 12:
            put("name", nm, sp)
        a = a_by.get(k)
        if a:
            put("bar", nbar(a.get("ean")), sp)
            an = nname(a.get("desc"))
            if len(an) >= 12 and an != nm:
                put("name", an, sp)

    def get(kind, k):
        return idx[kind].get(k) if k and k not in amb[kind] else None
    mb = s["match_by"]
    matches, used = {}, {}
    for r in D["recs"]:
        sp = how = None
        if mb["barcode"]:
            sp = get("bar", nbar(r["barcode"]))
            how = "баркод" if sp else None
        if not sp and mb["sku"]:
            for cand in (r["model"], r["ref"]):
                k = nsku(cand)
                if len(k) >= 4 and get("sku", k):
                    sp, how = get("sku", k), "SKU"
                    break
        if not sp and mb["name"]:
            k = nname(r["name"])
            if len(k) >= 12 and get("name", k):
                sp, how = get("name", k), "име"
        if sp:
            m = {"sp": sp, "how": how}
            if sp["pid"] in used:
                m["dup"] = used[sp["pid"]]
            else:
                used[sp["pid"]] = r["id"]
            matches[r["id"]] = m
    return matches, a_by


def takeover_pct(sp, a_cost, r, s):
    """Надценка при поемане: същата, която продуктът има сега в магазина (спрямо цената на Асбис), или по правилата."""
    if s["takeover_markup"] == "same" and a_cost:
        try:
            ex = float(sp["price"]) / (1 + s["vat_rate"] / 100.0)
            pct = (ex / a_cost - 1) * 100
            if 0 <= pct <= 300:
                return round(pct, 2), "като досега"
        except (TypeError, ValueError, ZeroDivisionError):
            pass
    pct, rule = make_resolver(s)(r["brand"], r["cats"])
    return pct, rule


def decide(D, matches, a_by, asbis_loaded, s, state):
    owned = state["owned"]
    vat = 1 + s["vat_rate"] / 100.0
    recmap = {r["id"]: r for r in D["recs"]}
    out = []
    for vid, m in matches.items():
        r = recmap[vid]
        sp = m["sp"]
        st_name, onreq, q = status_info(r["status"], D, s)
        v_cost = vali_cost(r, s)
        v_ok = (not onreq) and q > 0 and r["show"] and vid not in D["hidden"] and bool(v_cost)
        a = a_by.get(nsku(sp["sku"]))
        managed = bool(a) or "dist-sync" in sp["tags"] or OWN_TAG in sp["tags"]
        a_cost = asbis_cost_ex(a, s) if a else None
        a_ok = bool(a) and asbis_ok(a.get("avail")) and bool(a_cost)
        is_owned = vid in owned
        row = {"vid": vid, "variant": sp["vid"], "iid": sp["iid"], "shop_tags": sp["tags"], "ref": r["ref"], "model": r["model"], "vname": r["name"], "brand": r["brand"], "how": m["how"],
               "pid": sp["pid"], "shop_title": sp["title"], "sku": sp["sku"], "shop_price": sp["price"],
               "v_cost": round(v_cost, 2) if v_cost else None, "a_cost": round(a_cost, 2) if a_cost else None,
               "a_raw": (a or {}).get("cost"),
               "v_status": st_name, "v_qty": q, "a_avail": (a or {}).get("avail", "няма във файла"),
               "diff": round((v_cost - a_cost) / a_cost * 100, 1) if (v_cost and a_cost) else None,
               "owned": is_owned, "owner": "asbis", "reason": "", "final": None, "pct": None, "rule": ""}
        if m.get("dup"):
            row["owner"], row["reason"] = "skip", "същият продукт в магазина вече е свързан с друг артикул на Vali (%s)" % m["dup"]
        elif vid in s["match_ignore"]:
            row["owner"], row["reason"] = "ignored", "съвпадението е игнорирано от теб"
        elif not managed:
            row["owner"], row["reason"] = "manual", "продуктът в магазина не е от Асбис – не се пипа"
        elif not s["compete"]:
            row["reason"] = "сравнението е изключено"
        elif not v_ok:
            row["reason"] = "при Vali: " + ("без цена" if not v_cost else ("скрит" if (not r["show"] or vid in D["hidden"]) else st_name))
        elif not asbis_loaded:
            if is_owned:
                row["owner"], row["reason"] = "vali", "няма данни от Асбис – остава при Vali"
            else:
                row["reason"] = "няма данни от Асбис (линкът липсва или не се свали) – не се сравнява"
        elif not a_ok:
            if s["take_when_asbis_out"]:
                row["owner"], row["reason"] = "vali", "Асбис няма наличност"
            else:
                row["reason"] = "Асбис няма наличност, но поемането в този случай е изключено"
        else:
            thr = a_cost if is_owned else a_cost * (1 - s["min_diff_pct"] / 100.0)
            if v_cost < thr:
                row["owner"], row["reason"] = "vali", "Vali е по-евтин с %.1f%%" % ((a_cost - v_cost) / a_cost * 100)
            else:
                row["reason"] = "Асбис е по-евтин или разликата е под %.1f%%" % s["min_diff_pct"] if v_cost >= a_cost else "разликата е под прага от %.1f%%" % s["min_diff_pct"]
        if row["owner"] == "vali":
            e = owned.get(vid)
            if e and e.get("pct") is not None and s["takeover_markup"] == "same":
                pct, rule = e["pct"], e.get("rule") or "като при поемането"
            else:
                pct, rule = takeover_pct(sp, a_cost, r, s)
            sell = v_cost * (1 + pct / 100.0)
            row.update(pct=pct, rule=rule, final=round(sell * vat, 2), qty=q, tag=stock_tag(st_name, q))
        out.append(row)
    return out


# ---------- нови продукти от Vali ----------
def build_new_rows(D, s, matched=(), state=None):
    known = set((state or load_state())["products"])
    resolve = make_resolver(s)
    vat = 1 + s["vat_rate"] / 100.0
    model_count = {}
    for r in D["recs"]:
        if r["model"]:
            model_count[r["model"].casefold()] = model_count.get(r["model"].casefold(), 0) + 1
    rows = []
    summary = {"total": 0, "upload": 0, "dropped": 0, "matched": 0, "skip_hidden": 0, "skip_zero": 0,
               "skip_unmapped": 0, "skip_noprice": 0, "skip_noimage": 0, "skip_nofull": 0}
    matched = set(matched)
    for r in D["recs"]:
        st_name, onreq, q = status_info(r["status"], D, s)
        if onreq:
            summary["dropped"] += 1  # „по заявка“ – не се зарежда изобщо
            continue
        summary["total"] += 1
        cid, coll = pick_cat(r, s, D)
        cost = vali_cost(r, s)
        row = {"id": r["id"], "ref": r["ref"], "sku": sku_for(r, model_count), "title": shop_title(r["name"], r["ref"] or r["id"], s),
               "name": r["name"], "brand": r["brand"], "cat_id": cid, "cat": D["paths"].get(cid, ""), "collection": coll,
               "status_name": st_name, "cost_ex": round(cost, 2) if cost else None, "client": r["client"],
               "pct": None, "rule": "", "sell_ex": None, "final": None, "qty": None, "barcode": r["barcode"],
               "weight": r["weight"], "tag": stock_tag(st_name, q), "status": "ok", "reason": ""}
        if r["id"] in matched:
            row["reason"] = "вече е в магазина (съвпадение)"
            summary["matched"] += 1
        elif not r["show"] or r["id"] in D["hidden"]:
            row["reason"] = "скрит при Vali"
            summary["skip_hidden"] += 1
        elif q <= 0:
            row["reason"] = "няма наличност"
            summary["skip_zero"] += 1
        elif not coll:
            row["reason"] = "категорията не е свързана"
            summary["skip_unmapped"] += 1
        elif not cost:
            row["reason"] = "без цена"
            summary["skip_noprice"] += 1
        elif r["id"] not in known and not r["has_full"]:
            row["reason"] = "няма пълни данни (свали данните)"
            summary["skip_nofull"] += 1
        elif s["skip_no_image"] and r["id"] not in known and not any(good_url(u) for u in r["images"]):
            row["reason"] = "без снимка"
            summary["skip_noimage"] += 1
        else:
            pct, rule = resolve(r["brand"], [cid] + [c for c in r["cats"] if c != cid])
            sell = cost * (1 + pct / 100.0)
            row.update(pct=pct, rule=rule, sell_ex=round(sell, 2), final=round(sell * vat, 2), qty=q)
            summary["upload"] += 1
        if row["reason"]:
            row["status"] = "skip"
        rows.append(row)
    return rows, summary


def vali_body(i, s, D):
    """Описание, характеристики, производител, снимки и видео от пълните данни на Vali."""
    f = full_get(i) or {}
    r = make_rec(f) if f else None
    desc, vids = clean_description(ml(f.get("description")))
    specs = []
    for p in f.get("parameters") or []:
        if not isinstance(p, dict):
            continue
        n = clean_value(ml(p.get("parameter_name")))
        v = clean_value(ml(p.get("option_name")) or ml(p.get("parameter_text")))
        if n and v:
            specs.append((n, v))
    if f.get("warranty") not in (None, "", 0, "0"):
        w = clean_value(ml(f.get("warranty")))
        specs.append(("Гаранция", (w + " мес.") if w.isdigit() else w))
    shown, hidden = visible_specs(specs, s["hidden_spec_patterns"])
    mfr = []
    m = D["mans"].get(str(f.get("manufacturer_id") or "")) if f else None
    if m:
        for title, part in (("Производител", m.get("info") or {}), ("Упълномощен представител в ЕС", m.get("eu") or {})):
            if part.get("name"):
                mfr.append((title, part["name"]))
            if part.get("address"):
                mfr.append((title + " – адрес", part["address"]))
            if part.get("email"):
                mfr.append((title + " – имейл", part["email"]))
    body = "\n".join(x for x in (desc, table_html("Технически характеристики", shown),
                                 table_html("Производител и отговорно лице в ЕС", mfr)) if x)
    images = r["images"] if r else []
    return body, images, ["https://www.youtube.com/watch?v=" + v for v in vids], {"specs": len(specs), "shown": len(shown), "hidden": [n for n, _ in hidden]}


def sku_line(code, s):
    return ("<p><strong>Артикулен номер:</strong> %s</p>" % _esc(code)) if s.get("sku_in_description") else ""


def content_for(row, s, D):
    body, images, videos, _info = vali_body(row["id"], s, D)
    if not body:
        body = "<p>%s</p>" % _esc(row.get("name") or row["title"])
    return (sku_line(row["sku"], s) + "\n" + body).strip(), images, videos


# ---------- Shopify ----------
STATE_FILE = DATA / "vali_state.json"
LOG_FILE = DATA / "sync_log.txt"
LAST_FILE = DATA / "sync_last.json"
LOCK_FILE = DATA / "sync.lock"
TASK_NAME = "ValiSync"
REQUIRED_SCOPES = ["read_products", "write_products", "read_inventory", "write_inventory", "read_locations"]
MAX_NEW_PER_RUN = 200
SYNC = {"state": "idle", "mode": "", "message": "", "done": 0, "total": 0, "created": 0, "price": 0, "qty": 0,
        "tags": 0, "content": 0, "zeroed": 0, "taken": 0, "released": 0, "errors": [], "result": None, "stop": False}
SYNC_LOCK = threading.Lock()


class ShopifyError(Exception):
    def __init__(self, msg, fatal=False):
        super().__init__(msg)
        self.fatal = fatal


def norm_shop(v):
    v = re.sub(r"^https?://", "", str(v).strip().lower()).split("/")[0]
    if v and "." not in v:
        v += ".myshopify.com"
    if not re.fullmatch(r"[a-z0-9][a-z0-9-]*\.myshopify\.com", v):
        raise ShopifyError("Адресът на магазина трябва да е във вида името.myshopify.com (не собствения ти домейн).", True)
    return v


def chunks(seq, n):
    for i in range(0, len(seq), n):
        yield seq[i:i + n]


class ShopifyClient:
    def __init__(self, s):
        self.shop = norm_shop(s["shopify_shop"])
        self.cid = s["shopify_client_id"].strip()
        self.secret = s["shopify_client_secret"].strip()
        self.version = (s["shopify_api_version"] or "2026-07").strip()
        if not self.cid or not self.secret:
            raise ShopifyError("Липсват Client ID или Client Secret.", True)
        self.base = os.environ.get("SHOPIFY_BASE_URL") or ("https://" + self.shop)  # променливата е за тестове
        self.token, self.token_until, self.scope = None, 0, ""

    def _token(self):
        if self.token and time.time() < self.token_until - 300:
            return self.token
        data = urllib.parse.urlencode({"grant_type": "client_credentials", "client_id": self.cid,
                                       "client_secret": self.secret}).encode()
        req = urllib.request.Request(self.base + "/admin/oauth/access_token", data=data,
                                     headers={"Content-Type": "application/x-www-form-urlencoded"})
        try:
            with urllib.request.urlopen(req, timeout=60) as r:
                j = json.loads(r.read().decode("utf-8"))
        except urllib.error.HTTPError as e:
            try:
                raw = e.read().decode("utf-8", "replace")
            except Exception:
                raw = ""
            text = raw
            try:
                j = json.loads(raw)
                if isinstance(j, dict):
                    text = " ".join(str(j.get(k, "")) for k in ("error", "error_description", "errors", "message")).strip() or raw
            except ValueError:
                pass
            low = text.lower()
            hints = [
                ("shop_not_permitted", "Shopify казва, че приложението и магазинът не са в една и съща организация (shop_not_permitted). "
                 "Приложението трябва да е създадено от акаунта, който притежава този магазин, през Settings → Apps → Develop apps."),
                ("app_not_installed", "Приложението не е инсталирано в магазина (app_not_installed). В Dev Dashboard натисни Install app и избери магазина."),
                ("invalid_client", "Client ID или Client secret са грешни (invalid_client). Копирай ги отново от Settings на приложението, без интервали."),
                ("unsupported_grant_type", "Този вид вход не е позволен за приложението (unsupported_grant_type). Приложението трябва да е създадено в Dev Dashboard."),
            ]
            for key, msg in hints:
                if key in low:
                    raise ShopifyError(msg, True)
            clean = re.sub(r"(?is)<(style|script|head)[^>]*>.*?</\1>", " ", text)
            clean = re.sub(r"(?s)\*\s*\{.*?\}|[\w.#,\s-]+\{[^{}]*\}", " ", clean)  # CSS без таговете
            excerpt = re.sub(r"\s+", " ", re.sub(r"<[^>]+>", " ", clean)).strip()[:300]
            if "invalid_request" in low:
                raise ShopifyError("Shopify не прие данните за вход (invalid_request). Най-често: (1) Client ID е грешен или непълен – копирай го отново от Dev Dashboard → приложението → Settings (Client ID е кратък, Client secret е дълъг – да не са разменени); "
                                   "(2) адресът на магазина не е точно името.myshopify.com на магазина, в който е инсталирано приложението; (3) браузърът е попълнил запазена парола в полетата. Подробно: " + excerpt[:220], True)
            raise ShopifyError("Shopify отказа ключ (HTTP %s)%s" % (e.code, (": " + excerpt) if excerpt else ""), True)
        except (urllib.error.URLError, OSError):
            raise ShopifyError("Няма връзка с Shopify. Провери адреса на магазина и интернет връзката.", True)
        self.token = j.get("access_token")
        self.scope = j.get("scope", "")
        self.token_until = time.time() + int(j.get("expires_in", 86399))
        if not self.token:
            raise ShopifyError("Shopify не върна ключ за достъп.", True)
        return self.token

    def gql(self, query, variables=None, retries=6, once=False):
        """once=True: заявка, която създава нещо – не се повтаря при прекъсната връзка/грешка на сървъра (риск от дубликат)."""
        url = "%s/admin/api/%s/graphql.json" % (self.base, self.version)
        payload = json.dumps({"query": query, "variables": variables or {}}).encode("utf-8")
        for attempt in range(retries):
            req = urllib.request.Request(url, data=payload, headers={
                "Content-Type": "application/json", "X-Shopify-Access-Token": self._token()})
            try:
                with urllib.request.urlopen(req, timeout=120) as r:
                    j = json.loads(r.read().decode("utf-8"))
            except urllib.error.HTTPError as e:
                if e.code == 401 and attempt == 0:
                    self.token = None
                    continue
                if e.code in (401, 403):
                    raise ShopifyError("Shopify отхвърли заявката (%d). Провери правата на приложението." % e.code, True)
                if e.code == 404:
                    raise ShopifyError("Магазинът или версията на API не е намерена (404). Провери адреса и версията.", True)
                if e.code == 429 or (e.code >= 500 and not once):
                    time.sleep(min(2 ** attempt, 30))
                    continue
                if e.code >= 500 and once:
                    raise ShopifyError("Shopify върна грешка %d – не е ясно дали операцията е изпълнена. Няма да я повтарям; ще се провери при следващото пускане." % e.code)
                raise ShopifyError("Shopify върна грешка HTTP %d." % e.code)
            except (urllib.error.URLError, TimeoutError, OSError):
                if once:
                    raise ShopifyError("Връзката с Shopify се прекъсна – не е ясно дали операцията е изпълнена. Няма да я повтарям; ще се провери при следващото пускане.")
                time.sleep(min(2 ** attempt, 30))
                continue
            errs = j.get("errors")
            if errs:
                items = errs if isinstance(errs, list) else [errs]
                codes = [((x.get("extensions") or {}).get("code") if isinstance(x, dict) else None) for x in items]
                if "THROTTLED" in codes:
                    time.sleep(2 + attempt * 2)
                    continue
                msg = "; ".join(str(x.get("message", x)) if isinstance(x, dict) else str(x) for x in items)[:400]
                if "ACCESS_DENIED" in codes:
                    msg = "Липсват права на приложението: %s (Провери правата в Dev Dashboard → Versions и дали са одобрени в магазина.)" % msg
                raise ShopifyError(msg, "ACCESS_DENIED" in codes)
            ts = (((j.get("extensions") or {}).get("cost") or {}).get("throttleStatus")) or {}
            avail, rate = ts.get("currentlyAvailable"), ts.get("restoreRate") or 50
            if isinstance(avail, (int, float)) and avail < 150:
                time.sleep((150 - avail) / rate + 0.1)
            return j.get("data") or {}
        raise ShopifyError("Shopify не отговаря. Опитай по-късно.")


def user_errors(res, what):
    errs = (res or {}).get("userErrors") or []
    if errs:
        raise ShopifyError("%s: %s" % (what, "; ".join(str(e.get("message", e)) for e in errs)[:300]))


def granted_scopes(scope_str):
    return {x for x in re.split(r"[,\s]+", scope_str or "") if x}


def missing_scopes_for(granted):
    return [x for x in REQUIRED_SCOPES if x not in granted and not (x.startswith("read_") and ("write_" + x[5:]) in granted)]
def ensure_scopes(client):
    client._token()
    granted = granted_scopes(client.scope)
    missing = missing_scopes_for(granted)
    if missing:
        raise ShopifyError(
            "На приложението липсват права: %s. Сега ключът има: %s. Провери в Dev Dashboard: "
            "(1) правата да са в Scopes, а не в Optional scopes; (2) да НЕ е отметнато „Use legacy install flow“; "
            "(3) след Release натисни Install app отново за твоя магазин. Ако не помогне, деинсталирай приложението "
            "от Settings → Apps в магазина и го инсталирай пак." % (", ".join(missing), ", ".join(sorted(granted)) or "никакви"), True)


def check_connection(s):
    c = ShopifyClient(s)
    ensure_scopes(c)
    d = c.gql("{ shop { name currencyCode myshopifyDomain } locations(first: 10) { nodes { id name isActive } } }")
    missing = missing_scopes_for(granted_scopes(c.scope))
    locs = [x for x in d["locations"]["nodes"] if x.get("isActive")]
    return {"shop": d["shop"]["name"], "currency": d["shop"]["currencyCode"], "domain": d["shop"]["myshopifyDomain"],
            "locations": [x["name"] for x in locs], "missing_scopes": missing, "version": c.version}


def list_store_collections(s):
    c = ShopifyClient(s)
    ensure_scopes(c)
    cols, skipped, after = {}, 0, None
    for _ in range(40):
        d = c.gql("query($after: String) { collections(first: 100, after: $after) { nodes { id title handle ruleSet { appliedDisjunctively } } pageInfo { hasNextPage endCursor } } }", {"after": after})
        col = d["collections"]
        for n in col["nodes"]:
            if n.get("ruleSet"):
                skipped += 1
            else:
                cols[n["id"]] = n["title"]
        if not col["pageInfo"]["hasNextPage"]:
            break
        after = col["pageInfo"]["endCursor"]
    return {"collections": sorted(({"id": k, "title": v} for k, v in cols.items()), key=lambda x: x["title"].casefold()),
            "skipped_smart": skipped, "menus": [], "menu_error": ""}


def load_state():
    try:
        st = json.loads(STATE_FILE.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        st = {}
    for k, v in (("products", {}), ("owned", {}), ("collections", {}), ("location", ""), ("shop", "")):
        st.setdefault(k, v)
    return st


def save_state(st):
    tmp = STATE_FILE.with_suffix(".tmp")
    tmp.write_text(json.dumps(st, ensure_ascii=False), encoding="utf-8")
    safe_replace(tmp, STATE_FILE)


def slog(msg):
    line = "%s  %s" % (datetime.datetime.now().strftime("%Y-%m-%d %H:%M:%S"), msg)
    try:
        with open(LOG_FILE, "a", encoding="utf-8") as f:
            f.write(line + "\n")
        if LOG_FILE.stat().st_size > 2_000_000:  # не пазим безкрайно
            lines = LOG_FILE.read_text(encoding="utf-8").splitlines()[-3000:]
            LOG_FILE.write_text("\n".join(lines) + "\n", encoding="utf-8")
    except OSError:
        pass
    with SYNC_LOCK:
        SYNC["message"] = msg
    if os.environ.get("SYNC_VERBOSE"):
        print(line)


def serr(msg):
    slog("ГРЕШКА: " + msg)
    with SYNC_LOCK:
        if len(SYNC["errors"]) < 50:
            SYNC["errors"].append(msg)


def set_sync(**kw):
    with SYNC_LOCK:
        SYNC.update(kw)


def acquire_lock():
    try:
        if LOCK_FILE.exists() and time.time() - LOCK_FILE.stat().st_mtime >= 6 * 3600:
            LOCK_FILE.unlink()  # остаряло заключване
        fd = os.open(str(LOCK_FILE), os.O_CREAT | os.O_EXCL | os.O_WRONLY)  # атомарно: само един процес успява
        os.write(fd, str(os.getpid()).encode())
        os.close(fd)
        return True
    except OSError:
        return False


def release_lock():
    try:
        LOCK_FILE.unlink()
    except OSError:
        pass

def collection_titles(paths):
    leaf_count = {}
    for p in paths:
        leaf_count[p.split(" > ")[-1]] = leaf_count.get(p.split(" > ")[-1], 0) + 1
    return {p: (p.split(" > ")[-1] if leaf_count[p.split(" > ")[-1]] == 1 else p) for p in paths}


def ensure_location(client, state):
    if state.get("location"):
        return state["location"]
    d = client.gql("{ locations(first: 10) { nodes { id name isActive } } }")
    active = [x for x in d["locations"]["nodes"] if x.get("isActive")]
    if not active:
        raise ShopifyError("В Shopify няма активна локация за наличности.", True)
    state["location"] = active[0]["id"]
    return state["location"]


def collection_id(client, state, path, titles):
    cid = state["collections"].get(path)
    if cid:
        return cid
    title = titles.get(path) or path.split(" > ")[-1]
    d = client.gql('query($q: String!) { collections(first: 5, query: $q) { nodes { id title } } }',
                   {"q": 'title:"%s"' % title.replace('"', "")})
    for n in d["collections"]["nodes"]:
        if n["title"] == title:
            cid = n["id"]
            break
    if not cid:
        d = client.gql("mutation($i: CollectionInput!) { collectionCreate(input: $i) { collection { id } userErrors { field message } } }",
                       {"i": {"title": title}}, once=True)
        user_errors(d["collectionCreate"], "Колекция „%s“" % title)
        cid = d["collectionCreate"]["collection"]["id"]
    state["collections"][path] = cid
    return cid


def collection_ids_for(client, state, category, titles, fixed=None):
    fixed = fixed or {}
    parts = category.split(" > ")
    ids = []
    for i in range(1, len(parts) + 1):
        p = " > ".join(parts[:i])
        if p in fixed:  # избрана от менюто/колекциите на магазина (празно = няма колекция)
            if fixed[p]:
                ids.append(fixed[p])
            continue
        ids.append(collection_id(client, state, p, titles))
    return ids


def find_existing(client, skus):
    found = {}
    for chunk in chunks(skus, 25):
        q = " OR ".join('sku:"%s"' % x.replace('"', "") for x in chunk)
        d = client.gql("query($q: String!) { productVariants(first: 50, query: $q) { nodes { id sku product { id } inventoryItem { id } } } }", {"q": q})
        for n in d["productVariants"]["nodes"]:
            found[n["sku"]] = {"pid": n["product"]["id"], "vid": n["id"], "iid": n["inventoryItem"]["id"]}
    return found
def _batch(client, chunk, decl_fn, call_fn, vars_fn, size_label):
    """Изпраща до 10 мутации в една заявка. Връща множество от индекси с грешка и съобщенията."""
    decl = ", ".join(decl_fn(i) for i in range(len(chunk)))
    body = " ".join(call_fn(i) for i in range(len(chunk)))
    variables = {}
    for i, item in enumerate(chunk):
        variables.update(vars_fn(i, item))
    d = client.gql("mutation(%s) { %s }" % (decl, body), variables)
    failed = {}
    for i in range(len(chunk)):
        for key in ("m%d" % i, "a%d" % i, "r%d" % i):
            res = d.get(key)
            if res and res.get("userErrors"):
                failed[i] = "; ".join(str(e.get("message", e)) for e in res["userErrors"])[:200]
    return failed


def apply_prices(client, changes):
    """changes: [(wic, pid, vid, price)] -> множество успешни wic"""
    ok = set()
    for chunk in chunks(changes, 10):
        failed = _batch(client, chunk,
                        lambda i: "$p%d: ID!, $v%d: [ProductVariantsBulkInput!]!" % (i, i),
                        lambda i: "m%d: productVariantsBulkUpdate(productId: $p%d, variants: $v%d) { userErrors { field message } }" % (i, i, i),
                        lambda i, it: {"p%d" % i: it[1], "v%d" % i: [{"id": it[2], "price": it[3]}]}, "price")
        for i, it in enumerate(chunk):
            if i in failed:
                serr("Цена %s: %s" % (it[0], failed[i]))
            else:
                ok.add(it[0])
    return ok


def apply_tags(client, changes):
    """changes: [(wic, pid, old_tag, new_tag)]"""
    ok = set()
    for chunk in chunks(changes, 10):
        failed = _batch(client, chunk,
                        lambda i: "$i%d: ID!, $ta%d: [String!]!, $tr%d: [String!]!" % (i, i, i),
                        lambda i: "a%d: tagsAdd(id: $i%d, tags: $ta%d) { userErrors { field message } } r%d: tagsRemove(id: $i%d, tags: $tr%d) { userErrors { field message } }" % (i, i, i, i, i, i),
                        lambda i, it: {"i%d" % i: it[1], "ta%d" % i: [it[3]], "tr%d" % i: [it[2]] if it[2] else []}, "tags")
        for i, it in enumerate(chunk):
            if i in failed:
                serr("Таг %s: %s" % (it[0], failed[i]))
            else:
                ok.add(it[0])
    return ok


def apply_content(client, changes):
    """changes: [(wic, pid, body_html)]"""
    ok = set()
    for chunk in chunks(changes, 5):
        failed = _batch(client, chunk,
                        lambda i: "$c%d: ProductUpdateInput!" % i,
                        lambda i: "m%d: productUpdate(product: $c%d) { userErrors { field message } }" % (i, i),
                        lambda i, it: {"c%d" % i: {"id": it[1], "descriptionHtml": it[2]}}, "content")
        for i, it in enumerate(chunk):
            if i in failed:
                serr("Описание %s: %s" % (it[0], failed[i]))
            else:
                ok.add(it[0])
    return ok
def apply_quantities(client, location, changes):
    """changes: [(wic, iid, qty)]"""
    ok = set()
    new_api = client.version >= "2026-04"  # от тази версия е нужен @idempotent и changeFromQuantity
    for chunk in chunks(changes, 100):
        quantities = []
        for _w, iid, q in chunk:
            item = {"inventoryItemId": iid, "locationId": location, "quantity": q}
            if new_api:
                item["changeFromQuantity"] = None
            quantities.append(item)
        inp = {"name": "available", "reason": "correction", "quantities": quantities}
        if not new_api:
            inp["ignoreCompareQuantity"] = True
        directive = ' @idempotent(key: "%s")' % uuid.uuid4() if new_api else ""
        d = client.gql("mutation($input: InventorySetQuantitiesInput!) { inventorySetQuantities(input: $input)%s { userErrors { field message } } }" % directive, {"input": inp})
        errs = (d.get("inventorySetQuantities") or {}).get("userErrors") or []
        if errs:
            serr("Бройки: %s" % "; ".join(str(e.get("message", e)) for e in errs)[:250])
        else:
            ok.update(w for w, _i, _q in chunk)
    return ok


def tag_ops(client, ops):
    """ops: [(ключ, product id, [добави], [махни])] -> множество успешни ключове"""
    ok = set()
    for chunk in chunks(ops, 10):
        decl, body, var = [], [], {}
        for i, (_k, pid, add, rem) in enumerate(chunk):
            if not add and not rem:
                continue
            decl.append("$i%d: ID!" % i)
            var["i%d" % i] = pid
            if add:
                decl.append("$ta%d: [String!]!" % i)
                body.append("a%d: tagsAdd(id: $i%d, tags: $ta%d) { userErrors { field message } }" % (i, i, i))
                var["ta%d" % i] = add
            if rem:
                decl.append("$tr%d: [String!]!" % i)
                body.append("r%d: tagsRemove(id: $i%d, tags: $tr%d) { userErrors { field message } }" % (i, i, i))
                var["tr%d" % i] = rem
        failed = {}
        if body:
            try:
                d = client.gql("mutation(%s) { %s }" % (", ".join(decl), " ".join(body)), var)
            except ShopifyError as e:
                if e.fatal:
                    raise
                for it in chunk:
                    serr("Тагове %s: %s" % (it[0], e))
                continue
            for i in range(len(chunk)):
                for key in ("a%d" % i, "r%d" % i):
                    res = d.get(key)
                    if res and res.get("userErrors"):
                        failed[i] = "; ".join(str(e.get("message", e)) for e in res["userErrors"])[:200]
        for i, it in enumerate(chunk):
            if i in failed:
                serr("Тагове %s: %s" % (it[0], failed[i]))
            else:
                ok.add(it[0])
    return ok


CREATE_Q = """mutation($input: ProductSetInput!) { productSet(synchronous: true, input: $input) {
  product { id variants(first: 1) { nodes { id inventoryItem { id } } } }
  userErrors { field message code } } }"""


def create_product(client, state, r, ctx):
    s, D = ctx["s"], ctx["D"]
    body, images, videos = content_for(r, s, D)
    images = [x for x in (good_url(u) for u in images) if x]
    videos = [x for x in (good_url(u) for u in videos) if x]
    files = [{"originalSource": u, "contentType": "IMAGE", "alt": r["title"][:200]} for u in images[:8]]
    files += [{"originalSource": u, "contentType": "EXTERNAL_VIDEO"} for u in videos[:1]]
    variant = {"optionValues": [{"optionName": "Title", "name": "Default Title"}], "sku": r["sku"],
               "price": "%.2f" % r["final"], "inventoryItem": {"tracked": True, "cost": "%.2f" % r["cost_ex"]},
               "inventoryQuantities": [{"locationId": ctx["location"], "name": "available", "quantity": r["qty"]}]}
    w = r.get("weight")
    if w and 0 < w < 1000:
        variant["inventoryItem"]["measurement"] = {"weight": {"value": round(w, 3), "unit": "KILOGRAMS"}}
    if nbar(r.get("barcode")):
        variant["barcode"] = re.sub(r"\D", "", r["barcode"])
    cols = collection_ids_for(client, state, r["collection"], {r["collection"]: r["collection"]}, s["category_collections"])
    inp = {"title": r["title"][:250], "descriptionHtml": body, "vendor": r["brand"] or "Vali",
           "productType": r["collection"], "status": s["new_product_status"],
           "tags": [CREATED_TAG, OWN_TAG, SUPPLIER_TAG] + ([r["tag"]] if s["status_tags"] else []),
           "collections": cols, "productOptions": [{"name": "Title", "values": [{"name": "Default Title"}]}],
           "variants": [variant], "files": files}
    d = client.gql(CREATE_Q, {"input": inp}, once=True)
    res = d["productSet"]
    if files and any("url" in str(e.get("message", "")).lower() or "file" in str(e.get("message", "")).lower()
                     for e in (res.get("userErrors") or [])):
        slog("%s: Shopify не прие снимка/видео – създавам продукта без тях." % r["sku"])
        inp["files"] = []
        d = client.gql(CREATE_Q, {"input": inp}, once=True)
        res = d["productSet"]
    user_errors(res, "Продукт %s" % r["sku"])
    p = res["product"]
    v = p["variants"]["nodes"][0]
    return {"pid": p["id"], "vid": v["id"], "iid": v["inventoryItem"]["id"], "sku": r["sku"], "price": "%.2f" % r["final"],
            "qty": r["qty"], "tag": r["tag"], "body": hashlib.sha1(body.encode("utf-8")).hexdigest(), "cols": cols, "cat": r["collection"]}


# --- обновяване на данните преди синхронизация ---
def refresh_all(s, force_full=False):
    full = force_full or vali_age_days() > s["full_refresh_days"]
    slog("Vali: свалям %s…" % ("всички данни (описания, снимки)" if full else "цените и наличностите"))
    seen, added = refresh_vali(s, full=full)
    slog("Vali: %d продукта%s" % (seen, (", пълни данни за %d нови" % added) if added else ""))
    asbis_loaded = False
    if s["asbis_price_url"]:
        try:
            n = refresh_asbis(s)
            slog("Асбис: цени за %d продукта (за сравнение)" % n)
            asbis_loaded = True
        except Exception as e:
            serr("Цените на Асбис не са свалени (%s) – няма да се сменя доставчик в това пускане." % (e if isinstance(e, ValueError) else type(e).__name__))
    else:
        slog("Няма линк към цените на Асбис – съвпаденията няма да се сравняват.")
    return asbis_loaded


def rebuild_state(state, shop, D, s, a_items):
    """Ако списъкът със свързаните продукти липсва, го възстановява от таговете в магазина (без дубликати)."""
    vat = 1 + s["vat_rate"] / 100.0
    rows, _ = build_new_rows(D, s, state={"products": {}})
    by_sku = {nsku(r["sku"]): r["id"] for r in rows}
    for r in D["recs"]:  # и по модела – ако артикулният номер е бил даден по друг начин
        if r["model"]:
            by_sku.setdefault(nsku(r["model"]), r["id"])
    created = 0
    for sp in shop:
        if CREATED_TAG in sp["tags"]:
            vid = by_sku.get(nsku(sp["sku"]))
            if vid and vid not in state["products"]:
                tag = next((x for x in sp["tags"] if x.startswith("Наличност:")), None)
                state["products"][vid] = {"pid": sp["pid"], "vid": sp["vid"], "iid": sp["iid"], "sku": sp["sku"], "price": sp["price"],
                                          "qty": None, "tag": tag, "body": None, "cols": None, "cat": ""}
                created += 1
    owned_n = 0
    if any(OWN_TAG in sp["tags"] and CREATED_TAG not in sp["tags"] for sp in shop):
        matches, _a = build_matches(D, shop, a_items, s, state)
        recmap = {r["id"]: r for r in D["recs"]}
        for vid, m in matches.items():
            sp = m["sp"]
            if OWN_TAG not in sp["tags"] or m.get("dup") or vid in state["owned"]:
                continue
            pct, rule = None, ""
            v = vali_cost(recmap[vid], s)
            try:
                if v:
                    pct = round((float(sp["price"]) / vat / v - 1) * 100, 2)  # цената сега е от Vali – пазим същия процент
                    rule = "възстановено от цената в магазина"
                    if not (0 <= pct <= 300):
                        pct = None
            except (TypeError, ValueError):
                pct = None
            tag = next((x for x in sp["tags"] if x.startswith("Наличност:")), None)
            state["owned"][vid] = {"pid": sp["pid"], "variant": sp["vid"], "iid": sp["iid"], "sku": sp["sku"], "title": sp["title"][:120],
                                   "pct": pct, "rule": rule, "price": sp["price"], "qty": None, "tag": tag,
                                   "since": datetime.datetime.now().strftime("%d.%m.%Y %H:%M")}
            owned_n += 1
    return created, owned_n


def asbis_fresh():
    a = load_asbis()
    return bool(a and a.get("items") and time.time() - a.get("at", 0) < 6 * 3600), (a or {}).get("items") or {}


def run_sync(mode, limit=None):
    """mode: dry | test | full | update | content"""
    s = load_settings()
    if not acquire_lock():
        set_sync(state="error", message="Друго обновяване вече работи. Изчакай да приключи.")
        raise ShopifyError("Друго обновяване вече работи. Изчакай да приключи.")
    started = time.time()
    set_sync(state="running", mode=mode, message="Старт…", done=0, total=0, created=0, price=0, qty=0, tags=0,
             content=0, zeroed=0, taken=0, released=0, errors=[], result=None, stop=False)
    try:
        if mode == "update":
            try:
                refresh_all(s)
            except ValiError as e:
                raise ShopifyError("Данните от Vali не са свалени: %s. Нищо не е променено в магазина." % e, True)
        D = load_vali()
        if not D["recs"]:
            raise ShopifyError("Още няма данни от Vali. Натисни „Свали данните от Vali“ в раздел „Админ панел“.", True)
        a_loaded, a_items = asbis_fresh()
        client = ShopifyClient(s)
        ensure_scopes(client)
        state = load_state()
        if state["shop"] and state["shop"] != client.shop:
            raise ShopifyError("Записаното състояние е за друг магазин (%s). Не променям нищо." % state["shop"], True)
        slog("Чета продуктите от магазина за съвпадения…")
        shop = shop_index(client)
        if not state["products"] and not state["owned"]:
            n_c, n_o = rebuild_state(state, shop, D, s, a_items)
            if n_c or n_o:
                slog("Възстановен списък от магазина: създадени от Vali %d, поети от Асбис %d." % (n_c, n_o))
                save_state(state)
        matches, a_by = build_matches(D, shop, a_items, s, state)
        decisions = decide(D, matches, a_by, a_loaded, s, state)
        rows, summary = build_new_rows(D, s, matched=matches.keys(), state=state)
        ups = {r["id"]: r for r in rows if r["status"] == "ok"}
        known, owned = state["products"], state["owned"]
        new = [r for r in ups.values() if r["id"] not in known]
        take = [d for d in decisions if d["owner"] == "vali" and d["vid"] not in owned]
        keep = [d for d in decisions if d["owner"] == "vali" and d["vid"] in owned]
        dec_by = {d["vid"]: d for d in decisions}
        release = [vid for vid in owned if vid not in dec_by or dec_by[vid]["owner"] != "vali"]
        if mode == "dry":
            res = {"upload": len(ups), "new": len(new), "existing": len(ups) - len(new), "matched": len(matches),
                   "take": len(take), "keep": len(keep), "release": len(release), "asbis": a_loaded,
                   "sample": [r["title"] for r in new[:8]], "sample_take": ["%s (%s → %s €)" % (d["shop_title"][:60], d["shop_price"], "%.2f" % d["final"]) for d in take[:8]],
                   "why": "" if ups else "Няма нови продукти за качване: свържи категории на Vali с колекции в раздел „Категории → колекции“."}
            set_sync(result=res, state="done", message="Сухата проба приключи (нищо не е променено в Shopify).")
            return
        state["shop"] = client.shop
        location = ensure_location(client, state)
        prior = set(known)

        # 1) нови продукти
        if mode == "test":
            to_create = new[:limit or 5]
        elif mode == "full":
            to_create = new
        elif mode == "update" and s["auto_create_new"]:
            to_create = new[:MAX_NEW_PER_RUN]
        else:
            to_create = []
        set_sync(total=len(to_create))
        if to_create:
            ctx = {"s": s, "D": D, "location": location}
            slog("Създавам %d нови продукта от Vali (статус: %s)…" % (len(to_create), s["new_product_status"]))
            for chunk in chunks(to_create, 20):
                if SYNC["stop"]:
                    slog("Спряно от потребителя.")
                    break
                try:
                    existing = find_existing(client, [r["sku"] for r in chunk])
                except ShopifyError as e:
                    if e.fatal:
                        raise
                    serr("Проверката за съществуващи артикули не успя (%s). Пропускам %d продукта, за да няма дубликати." % (e, len(chunk)))
                    continue
                for r in chunk:
                    try:
                        if r["sku"] in existing:
                            slog("Артикул %s вече съществува в магазина – не създавам дубликат." % r["sku"])
                        else:
                            known[r["id"]] = create_product(client, state, r, ctx)
                            SYNC["created"] += 1
                    except ShopifyError as e:
                        if e.fatal:
                            save_state(state)
                            raise
                        serr("%s: %s" % (r["sku"], e))
                    SYNC["done"] += 1
                save_state(state)
                slog("Създадени: %d от %d" % (SYNC["created"], len(to_create)))

        if mode in ("full", "update") and not SYNC["stop"]:
            # 2) цени, бройки и тагове на създадените от Vali
            recmap = {r["id"]: r for r in rows}
            if len(prior) > 20 and len([w for w in prior if w in ups]) < 0.5 * len(prior):
                serr("Данните от Vali изглеждат непълни (%d от %d качени продукта) – не променям цени и бройки на създадените." % (len([w for w in prior if w in ups]), len(prior)))
            else:
                price_ch, qty_ch, tag_ch = [], [], []
                for w in prior:
                    e = known[w]
                    r = ups.get(w)
                    if r:
                        price = "%.2f" % r["final"]
                        if e.get("price") != price:
                            price_ch.append((w, e["pid"], e["vid"], price))
                        if e.get("qty") != r["qty"]:
                            qty_ch.append((w, e["iid"], r["qty"]))
                        if s["status_tags"] and e.get("tag") != r["tag"]:
                            tag_ch.append((w, e["pid"], [r["tag"]], [e["tag"]] if e.get("tag") else []))
                    elif e.get("qty") != 0:
                        rr = recmap.get(w)
                        if rr and rr["reason"] in ("категорията не е свързана", "без цена"):
                            continue  # още се предлага, проблемът е в данните/настройките – не зануляваме
                        qty_ch.append((w, e["iid"], 0))
                slog("Създадени от Vali – за промяна: цени %d, бройки %d, тагове %d" % (len(price_ch), len(qty_ch), len(tag_ch)))
                for w in apply_prices(client, price_ch):
                    known[w]["price"] = next(c[3] for c in price_ch if c[0] == w)
                    SYNC["price"] += 1
                done_q = apply_quantities(client, location, qty_ch)
                for w, _i, q in qty_ch:
                    if w in done_q:
                        known[w]["qty"] = q
                        SYNC["qty"] += 1
                        if q == 0:
                            SYNC["zeroed"] += 1
                for w in tag_ops(client, tag_ch):
                    known[w]["tag"] = next(c[2][0] for c in tag_ch if c[0] == w)
                    SYNC["tags"] += 1
                save_state(state)

            # 3) продукти на Асбис, при които Vali е по-евтин
            competition(client, location, state, s, take, keep, release, dec_by)
            save_state(state)

        # 4) описания на създадените
        if mode == "content":
            content_ch = []
            for w, e in known.items():
                r = ups.get(w)
                if r:
                    body, _i, _v = content_for(r, s, D)
                    hsh = hashlib.sha1(body.encode("utf-8")).hexdigest()
                    if e.get("body") != hsh:
                        content_ch.append((w, e["pid"], body, hsh))
            slog("Описания за обновяване: %d" % len(content_ch))
            hashes = {c[0]: c[3] for c in content_ch}
            for w in apply_content(client, [(c[0], c[1], c[2]) for c in content_ch]):
                known[w]["body"] = hashes[w]
                SYNC["content"] += 1
            save_state(state)

        save_state(state)
        msg = ("Готово: създадени %d, поети от Асбис %d, върнати на Асбис %d, цени %d, бройки %d, тагове %d, описания %d, без наличност %d. Грешки: %d."
               % (SYNC["created"], SYNC["taken"], SYNC["released"], SYNC["price"], SYNC["qty"], SYNC["tags"], SYNC["content"], SYNC["zeroed"], len(SYNC["errors"])))
        slog(msg)
        set_sync(state="done", message=msg)
    except ShopifyError as e:
        serr(str(e))
        set_sync(state="error", message=str(e))
    except Exception as e:
        serr("Неочаквана грешка: %s: %s" % (type(e).__name__, e))
        set_sync(state="error", message="Неочаквана грешка: %s" % e)
    finally:
        release_lock()
        with SYNC_LOCK:
            last = {k: SYNC[k] for k in ("mode", "state", "message", "created", "price", "qty", "tags", "content", "zeroed", "taken", "released", "errors", "result")}
        last["time"] = datetime.datetime.now().strftime("%d.%m.%Y %H:%M")
        last["seconds"] = int(time.time() - started)
        try:
            LAST_FILE.write_text(json.dumps(last, ensure_ascii=False), encoding="utf-8")
        except OSError:
            pass


def competition(client, location, state, s, take, keep, release, dec_by):
    owned = state["owned"]
    slog("Съвпадения с Асбис: поемам %d, остават при Vali %d, връщам на Асбис %d" % (len(take), len(keep), len(release)))
    # а) връщане на Асбис: махаме таговете – приложението за Асбис отново поема цена и бройки
    rel_ops = []
    for vid in release:
        e = owned[vid]
        rem = [OWN_TAG, SUPPLIER_TAG] + ([e["tag"]] if e.get("tag") else [])
        rel_ops.append((vid, e["pid"], [], rem))
    done = tag_ops(client, rel_ops)
    zero = []
    for vid in done:
        e = owned.pop(vid)
        SYNC["released"] += 1
        d = dec_by.get(vid)
        if not d or d["v_qty"] <= 0:  # Vali вече няма наличност – до следващото пускане на Асбис показваме 0
            zero.append((vid, e["iid"], 0))
    if zero:
        apply_quantities(client, location, zero)
    # б) поемане: първо таг (за да спре Асбис), после цена и бройки
    ops = []
    for d in take:
        add = [OWN_TAG, SUPPLIER_TAG] + ([d["tag"]] if s["status_tags"] else [])
        rem = [t for t in (d.get("shop_tags") or []) if t.startswith("Наличност:") and t != d["tag"]] if s["status_tags"] else []
        ops.append((d["vid"], d["pid"], add, rem))
    ok = tag_ops(client, ops)
    for d in take:
        if d["vid"] in ok:
            owned[d["vid"]] = {"pid": d["pid"], "variant": d["variant"], "iid": d["iid"], "sku": d["sku"],
                               "title": d["shop_title"][:120], "pct": d["pct"], "rule": d["rule"],
                               "price": None, "qty": None, "tag": d["tag"] if s["status_tags"] else None,
                               "since": datetime.datetime.now().strftime("%d.%m.%Y %H:%M")}
            SYNC["taken"] += 1
    # в) цени и бройки на всички при Vali
    price_ch, qty_ch, tag_ch = [], [], []
    for d in take + keep:
        e = owned.get(d["vid"])
        if not e:
            continue
        e["pct"], e["rule"] = d["pct"], d["rule"]
        e["variant"], e["iid"] = d["variant"], d["iid"]
        price = "%.2f" % d["final"]
        if e.get("price") != price:
            price_ch.append((d["vid"], e["pid"], e["variant"], price))
        if e.get("qty") != d["qty"]:
            qty_ch.append((d["vid"], e["iid"], d["qty"]))
        if s["status_tags"] and e.get("tag") != d["tag"]:
            tag_ch.append((d["vid"], e["pid"], [d["tag"]], [e["tag"]] if e.get("tag") else []))
    for w in apply_prices(client, price_ch):
        owned[w]["price"] = next(c[3] for c in price_ch if c[0] == w)
        SYNC["price"] += 1
    done_q = apply_quantities(client, location, qty_ch)
    for w, _i, q in qty_ch:
        if w in done_q:
            owned[w]["qty"] = q
            SYNC["qty"] += 1
    for w in tag_ops(client, tag_ch):
        owned[w]["tag"] = next(c[2][0] for c in tag_ch if c[0] == w)
        SYNC["tags"] += 1


def start_sync_thread(mode, limit=None):
    if SYNC["state"] == "running":
        raise ValueError("Вече работи друга задача. Изчакай да приключи.")
    set_sync(state="running", mode=mode, message="Старт…", errors=[], result=None)
    threading.Thread(target=run_sync, args=(mode, limit), daemon=True).start()


def sync_status():
    with SYNC_LOCK:
        st = dict(SYNC)
    try:
        st["last"] = json.loads(LAST_FILE.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        st["last"] = None
    ls = load_state()
    st["synced"] = len(ls["products"])
    st["owned"] = len(ls["owned"])
    st["schedule"] = task_info()
    return st


def _pyw():
    exe = Path(sys.executable)
    w = exe.with_name("pythonw.exe")
    return str(w if w.exists() else exe)


def task_info():
    if not sys.platform.startswith("win"):
        return {"supported": False, "exists": False}
    try:
        r = subprocess.run(["schtasks", "/Query", "/TN", TASK_NAME], capture_output=True, timeout=20)
        return {"supported": True, "exists": r.returncode == 0}
    except Exception:
        return {"supported": True, "exists": False}


def task_set(hours):
    if not sys.platform.startswith("win"):
        raise ValueError("Автоматичното пускане работи само под Windows.")
    hours = max(1, min(24, int(hours)))
    cmd = '"%s" "%s" --sync update' % (_pyw(), Path(__file__).resolve())
    r = subprocess.run(["schtasks", "/Create", "/F", "/SC", "HOURLY", "/MO", str(hours), "/TN", TASK_NAME, "/TR", cmd],
                       capture_output=True, timeout=30)
    if r.returncode != 0:
        raise ValueError("Не успях да създам задачата в планировчика на Windows. Опитай да пуснеш приложението като администратор.")
    # По подразбиране задачата не стартира на батерия (грешка 0x800710E0) и не нагонва пропуснатите пускания – махаме това.
    ps = ("$s = New-ScheduledTaskSettingsSet -AllowStartIfOnBatteries -DontStopIfGoingOnBatteries -StartWhenAvailable "
          "-ExecutionTimeLimit (New-TimeSpan -Hours 4); Set-ScheduledTask -TaskName '%s' -Settings $s" % TASK_NAME)
    try:
        subprocess.run(["powershell", "-NoProfile", "-NonInteractive", "-Command", ps], capture_output=True, timeout=60)
    except Exception:
        pass


def task_remove():
    if sys.platform.startswith("win"):
        subprocess.run(["schtasks", "/Delete", "/F", "/TN", TASK_NAME], capture_output=True, timeout=30)


def cli_sync(mode):
    key = os.environ.get("VALI_STATE_KEY", "").strip()
    if os.environ.get("GITHUB_ACTIONS") and not key:
        print("ГРЕШКА: липсва Secret VALI_STATE_KEY – без него данните не може да се пазят криптирани. Спирам.")
        return 2
    if key:
        cloud_unpack(key)
    else:
        os.environ["SYNC_VERBOSE"] = "1"  # в публичния GitHub журналът се вижда от всички – там печатаме само обобщение
    slog("Автоматично пускане (%s) започна." % mode)
    try:
        return _cli_sync_run(mode)
    finally:
        if key:
            print(SYNC.get("message") or "")
            if SYNC.get("errors"):
                print("Грешки: %d (подробности в приложението на компютъра не се виждат – виж съобщенията горе)" % len(SYNC["errors"]))
                for e in SYNC["errors"][:10]:
                    print(" -", re.sub(r"https?://\S+", "<линк>", str(e))[:300])
            cloud_pack(key)


def _cli_sync_run(mode):
    try:
        run_sync(mode)
    except ShopifyError as e:
        print("ГРЕШКА:", e)
        slog("Автоматичното пускане спря: %s" % e)
        return 2
    except BaseException as e:
        slog("Автоматичното пускане се счупи: %s: %s" % (type(e).__name__, e))
        return 3
    return 0 if SYNC["state"] == "done" else 1


# ---------- данни за страницата ----------
def get_state():
    s = load_settings()
    D = load_vali()
    groups, brands, stats = {}, {}, {}
    on_req = available = 0
    for r in D["recs"]:
        name, onreq, q = status_info(r["status"], D, s)
        st = stats.setdefault(r["status"], {"id": r["status"], "name": name, "count": 0, "onreq": onreq,
                                            "qty": s["status_qty"].get(r["status"]), "default": default_qty(name)})
        st["count"] += 1
        if onreq:
            on_req += 1
            continue
        if q > 0:
            available += 1
        brands[r["brand"] or "(без марка)"] = brands.get(r["brand"] or "(без марка)", 0) + 1
        for c in r["cats"]:
            g = groups.setdefault(c, {"id": c, "name": D["paths"].get(c) or ("категория " + c), "count": 0, "brands": {}})
            g["count"] += 1
            g["brands"][r["brand"]] = g["brands"].get(r["brand"], 0) + 1
    out_groups = []
    for g in sorted(groups.values(), key=lambda x: x["name"].casefold()):
        top = sorted(g["brands"].items(), key=lambda kv: -kv[1])
        out_groups.append({"id": g["id"], "name": g["name"], "count": g["count"],
                           "brands": ", ".join([k for k, _ in top[:4] if k] + (["…"] if len(top) > 4 else []))})
    a = load_asbis()
    st = load_state()
    return {"version": APP_VERSION, "settings": s, "counts": {"total": len(D["recs"]), "available": available, "on_request": on_req, "full": D["full_count"]},
            "basic_at": fmt_time(D["basic_at"]), "full_at": fmt_time(D["full_at"]), "groups": out_groups,
            "brands": [{"name": k, "count": v} for k, v in sorted(brands.items(), key=lambda kv: (-kv[1], kv[0].casefold()))],
            "statuses": sorted(stats.values(), key=lambda x: -x["count"]),
            "asbis": {"count": len((a or {}).get("items") or {}), "at": fmt_time((a or {}).get("at"))},
            "synced": len(st["products"]), "owned": len(st["owned"]), "job": JOB["state"]}


def list_products(body):
    s = load_settings()
    D = load_vali()
    q = str(body.get("q", "")).strip().casefold()
    grp = str(body.get("group", "")).strip()
    brand = str(body.get("brand", "")).strip()
    only = body.get("only") == "available"
    size = intclamp(body.get("size", 100), 10, 200, 100)
    page = intclamp(body.get("page", 1), 1, 100000, 1)
    rows = []
    for r in D["recs"]:
        name, onreq, qty = status_info(r["status"], D, s)
        if onreq or (only and qty <= 0):
            continue
        if grp and grp not in r["cats"]:
            continue
        if brand and (r["brand"] or "(без марка)") != brand:
            continue
        if q and q not in " ".join((r["id"], r["ref"], r["model"], r["barcode"], r["name"], r["brand"])).casefold():
            continue
        rows.append((r, name, qty))
    total = len(rows)
    pages = max(1, (total + size - 1) // size)
    page = min(page, pages)
    out = [{"id": r["id"], "ref": r["ref"], "model": r["model"], "barcode": r["barcode"], "name": r["name"], "brand": r["brand"],
            "cat": D["paths"].get(r["cats"][0], "") if r["cats"] else "", "status": name, "qty": qty,
            "partner": r["partner"], "promo": r["promo"], "client": r["client"], "cost": vali_cost(r, s), "images": len(r["images"])}
           for r, name, qty in rows[(page - 1) * size:page * size]]
    return {"rows": out, "total": total, "page": page, "pages": pages}


def product_preview(body):
    s = clean_settings(body.get("settings") or load_settings())
    D = load_vali()
    i = str(body.get("id", "")).strip()
    rows, _ = build_new_rows(D, s)
    row = next((x for x in rows if x["id"] == i), None)
    r = next((x for x in D["recs"] if x["id"] == i), None)
    if not r:
        raise ValueError("Продуктът не е намерен.")
    b, images, videos, info = vali_body(i, s, D)
    sku = row["sku"] if row else (r["model"] or "VALI-" + r["ref"])
    return {"id": i, "title": shop_title(r["name"], r["ref"], s), "brand": r["brand"], "sku": sku, "images": images, "videos": videos,
            "body_html": (sku_line(sku, s) + "\n" + b).strip(), "has_full": r["has_full"], "row": row, "info": info,
            "vat": s["vat_rate"]}


def sample_raw():
    if not DB_FILE.exists():
        return {"text": "Още няма свалени данни."}
    con = db()
    try:
        row = con.execute("SELECT data FROM full LIMIT 1").fetchone() or con.execute("SELECT data FROM basic LIMIT 1").fetchone()
    finally:
        con.close()
    if not row:
        return {"text": "Още няма свалени данни."}
    p = unpack(row[0])
    if isinstance(p.get("description"), list):
        for it in p["description"]:
            if isinstance(it, dict) and isinstance(it.get("text"), str) and len(it["text"]) > 400:
                it["text"] = it["text"][:400] + "…"
    return {"text": json.dumps(p, ensure_ascii=False, indent=2)[:6000]}


def matches_view(body):
    s = clean_settings(body.get("settings") or load_settings())
    D = load_vali()
    if not D["recs"]:
        raise ValueError("Първо свали данните от Vali (раздел „Админ панел“).")
    idx = load_shop_index()
    if body.get("refresh") or not idx:
        client = ShopifyClient(s)
        ensure_scopes(client)
        idx = {"items": shop_index(client), "at": time.time()}
    a = load_asbis()
    a_loaded = bool(a and a.get("items"))
    state = load_state()
    matches, a_by = build_matches(D, idx["items"], (a or {}).get("items") or {}, s, state)
    dec = decide(D, matches, a_by, a_loaded, s, state)
    summ = {"matched": len(dec), "shop": len(idx["items"]), "shop_at": fmt_time(idx.get("at")), "asbis_loaded": a_loaded,
            "asbis_at": fmt_time((a or {}).get("at"))}
    for k in ("vali", "asbis", "manual", "ignored", "skip"):
        summ[k] = sum(1 for d in dec if d["owner"] == k)
    summ["by"] = {k: sum(1 for d in dec if d["how"] == k) for k in ("баркод", "SKU", "име")}
    flt = body.get("filter", "all")
    if flt != "all":
        dec = [d for d in dec if d["owner"] == flt]
    q = str(body.get("q", "")).strip().casefold()
    if q:
        dec = [d for d in dec if q in " ".join(str(d[k] or "") for k in ("vname", "shop_title", "sku", "model", "ref", "brand")).casefold()]
    dec.sort(key=lambda d: (d["owner"] != "vali", d["diff"] if d["diff"] is not None else 999))
    return {"rows": dec[:1500], "total": len(dec), "summary": summ}


def job_refresh(full):
    s = load_settings()
    try:
        set_job(state="downloading", done=0, total=0, message="", error="")
        seen, added = refresh_vali(s, full=full)
        msg = "Vali: %d продукта ✓" % seen
        if s["asbis_price_url"]:
            set_job(message="Сваляне на цените на Асбис…")
            try:
                n = refresh_asbis(s)
                msg += " · Асбис: %d цени ✓" % n
            except Exception as e:
                msg += " · Асбис: не се свали (%s)" % (e if isinstance(e, ValueError) else type(e).__name__)
        set_job(state="done", message=msg)
    except ValiError as e:
        set_job(state="error", error=str(e))
    except Exception as e:
        set_job(state="error", error="Свалянето не успя: %s: %s" % (type(e).__name__, e))


def start_job(full):
    with JOB_LOCK:
        if JOB["state"] == "downloading":
            raise ValueError("Свалянето вече върви. Изчакай да приключи.")
        JOB.update(state="downloading", done=0, total=0, message="", error="")
    threading.Thread(target=job_refresh, args=(full,), daemon=True).start()


# ---------- уеб страница ----------
HTML = r"""<!doctype html>
<html lang="bg"><head><meta charset="utf-8"><title>Синхронизация с Vali</title>
<meta name="viewport" content="width=device-width, initial-scale=1">
<style>
:root{--bg:#f4f5f9;--card:#fff;--card2:#f8f9fc;--line:#e5e8ef;--ink:#0f172a;--mut:#64748b;--acc:#4f46e5;--accbg:#eef0ff;--btn:#4f46e5;--btnh:#4338ca;
--ok:#15803d;--okbg:#e6f6ec;--warn:#b45309;--warnbg:#fff3dc;--bad:#b91c1c;--badbg:#fdecec;--shadow:0 1px 2px rgba(15,23,42,.05),0 6px 20px rgba(15,23,42,.05)}
@media (prefers-color-scheme:dark){:root{--bg:#0b1020;--card:#131a2e;--card2:#19223c;--line:#26314f;--ink:#e8ecf7;--mut:#93a0bd;--acc:#a5b4fc;--accbg:#1d2548;
--ok:#4ade80;--okbg:#10301f;--warn:#fbbf24;--warnbg:#352a0d;--bad:#f87171;--badbg:#3a1616;--shadow:none}}
*{box-sizing:border-box}
body{margin:0;font:14.5px/1.5 Inter,"Segoe UI",system-ui,-apple-system,Roboto,sans-serif;background:var(--bg);color:var(--ink);-webkit-font-smoothing:antialiased}
.app{display:grid;grid-template-columns:250px minmax(0,1fr);min-height:100vh}
aside{background:var(--card);border-right:1px solid var(--line);padding:18px 14px;display:flex;flex-direction:column;gap:20px;position:sticky;top:0;height:100vh}
.brand{display:flex;gap:11px;align-items:center;padding:2px 8px}
.logo{width:38px;height:38px;border-radius:11px;background:linear-gradient(135deg,#6366f1,#8b5cf6);color:#fff;display:grid;place-items:center;font-weight:700;font-size:18px}
.brand b{display:block;font-size:15px;line-height:1.2}.brand small{color:var(--mut);font-size:12px}
nav{display:flex;flex-direction:column;gap:4px}
nav button{display:flex;gap:11px;align-items:center;text-align:left;border:0;background:transparent;color:var(--ink);padding:10px 12px;border-radius:10px;cursor:pointer;font:inherit}
nav button:hover{background:var(--card2)}nav button.on{background:var(--accbg);color:var(--acc);font-weight:600}
.ic svg{width:18px;height:18px;stroke:currentColor;fill:none;stroke-width:1.8;stroke-linecap:round;stroke-linejoin:round;display:block}
.main{min-width:0}.foot{margin-top:auto;color:var(--mut);font-size:12px;padding:0 10px}
.top{display:flex;justify-content:space-between;align-items:center;gap:12px;padding:16px 28px;position:sticky;top:0;z-index:5;background:var(--bg)}
.top h1{font-size:21px;margin:0;letter-spacing:-.01em}.actions{display:flex;align-items:center;gap:12px}
.content{padding:2px 28px 48px;display:grid;gap:16px;max-width:1560px}
.card{background:var(--card);border:1px solid var(--line);border-radius:16px;padding:20px;box-shadow:var(--shadow);min-width:0}
.card h2{margin:0 0 2px;font-size:16px}.card .desc{color:var(--mut);margin:0 0 14px}
.kpis{display:grid;grid-template-columns:repeat(auto-fit,minmax(190px,1fr));gap:12px}
.kpi{background:var(--card);border:1px solid var(--line);border-radius:14px;padding:14px 16px;box-shadow:var(--shadow)}
.kpi .l{color:var(--mut);font-size:12.5px}.kpi .v{font-size:26px;font-weight:700;letter-spacing:-.02em;line-height:1.2}.kpi .s{color:var(--mut);font-size:12.5px;min-height:18px}
.btn{font:inherit;border-radius:10px;padding:8px 15px;cursor:pointer;border:1px solid var(--line);background:var(--card);color:var(--ink);transition:.15s}
.btn:hover{background:var(--card2)}.btn.primary{background:var(--btn);border-color:var(--btn);color:#fff;font-weight:600}.btn.primary:hover{background:var(--btnh)}
.btn.sm{padding:5px 10px;font-size:13px}.btn:disabled{opacity:.45;cursor:default}
input,select,textarea{font:inherit;color:var(--ink);background:var(--card);border:1px solid var(--line);border-radius:10px;padding:8px 10px;max-width:100%}
input:focus,select:focus,textarea:focus{outline:0;border-color:var(--acc);box-shadow:0 0 0 3px var(--accbg)}
input[type=number]{width:96px}input[type=text],input:not([type]){min-width:260px}textarea{width:100%;min-height:130px;resize:vertical}
.row{display:flex;gap:10px;align-items:center;flex-wrap:wrap;margin:8px 0}.lbl{width:250px;color:var(--mut)}
.pick{max-width:340px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;text-align:left;min-width:200px}
.pickbox{position:fixed;z-index:1000;width:330px;overflow-y:auto;background:var(--card,#fff);border:1px solid var(--line);border-radius:10px;box-shadow:0 8px 28px rgba(0,0,0,.25);padding:4px}
.mask{-webkit-text-security:disc;text-security:disc}
.picksearch{width:100%;box-sizing:border-box;margin:2px 0 6px;position:sticky;top:0}
.pickbox{overscroll-behavior:contain}
.pickhead{font-size:11px;text-transform:uppercase;letter-spacing:.04em;opacity:.6;padding:6px 8px 2px}
.pickitem{padding:6px 8px;border-radius:6px;cursor:pointer;font-size:13px;white-space:pre-wrap}
.pickitem:hover{background:rgba(127,127,127,.18)}.pickitem.sel{font-weight:600}.pickitem.dis{opacity:.45;cursor:default}
.tw{overflow:auto;max-height:68vh;border:1px solid var(--line);border-radius:12px}
table{border-collapse:separate;border-spacing:0;width:100%;font-size:13.5px}
th,td{text-align:left;padding:9px 10px;border-bottom:1px solid var(--line);vertical-align:middle;white-space:nowrap}
td.wrap{white-space:normal;min-width:170px;max-width:230px}table.dense{font-size:13px}table.dense th,table.dense td{padding:8px 8px}table.dense th{font-size:11px;white-space:normal;line-height:1.25;vertical-align:bottom}td.strong{font-weight:700}
th{position:sticky;top:0;background:var(--card2);color:var(--mut);font-size:12px;font-weight:600;text-transform:uppercase;letter-spacing:.03em;z-index:1}
tbody tr:hover td{background:var(--card2)}tbody tr:last-child td{border-bottom:0}
.num{text-align:right;font-variant-numeric:tabular-nums}.mut{color:var(--mut)}
.badge{display:inline-block;padding:2px 10px;border-radius:999px;font-size:12px;font-weight:600;background:var(--card2);color:var(--mut);border:1px solid var(--line)}
.badge.ok{background:var(--okbg);color:var(--ok);border-color:transparent}.badge.warn{background:var(--warnbg);color:var(--warn);border-color:transparent}
.badge.bad{background:var(--badbg);color:var(--bad);border-color:transparent}.badge.acc{background:var(--accbg);color:var(--acc);border-color:transparent}
.pill{padding:4px 12px;border-radius:999px;font-size:12.5px;font-weight:600;background:var(--warnbg);color:var(--warn)}
.warnt{color:var(--bad);font-weight:700}.okt{color:var(--ok)}
.calc{display:flex;gap:8px;align-items:center;flex-wrap:wrap;background:var(--card2);border:1px dashed var(--line);border-radius:12px;padding:12px 14px;margin-top:12px}
.calc .step{padding:6px 11px;border-radius:9px;background:var(--card);border:1px solid var(--line)}.calc .step b{display:block;font-size:15px}.calc .step small{color:var(--mut)}
.calc .arrow{color:var(--mut)}
.bar{height:8px;background:var(--card2);border-radius:99px;overflow:hidden;border:1px solid var(--line);margin:8px 0}.bar i{display:block;height:100%;background:var(--btn)}pre.log{white-space:pre-wrap;font:12px/1.5 ui-monospace,Consolas,monospace;background:var(--card2);border:1px solid var(--line);border-radius:10px;padding:12px;max-height:340px;overflow:auto}
.subbox{background:var(--card2);padding:12px 16px}
#toast{position:fixed;right:22px;bottom:22px;background:var(--ink);color:var(--bg);padding:11px 16px;border-radius:12px;opacity:0;transform:translateY(8px);transition:.2s;pointer-events:none;z-index:20;max-width:420px}
#toast.show{opacity:1;transform:none}#toast.bad{background:var(--bad);color:#fff}
@media (max-width:900px){.app{grid-template-columns:1fr}aside{position:static;height:auto;flex-direction:row;flex-wrap:wrap;align-items:center}nav{flex-direction:row;flex-wrap:wrap}.top,.content{padding-left:14px;padding-right:14px}.lbl{width:100%}}
.logo{background:linear-gradient(135deg,#0ea5e9,#2563eb)}
.modalbg{position:fixed;inset:0;background:rgba(15,23,42,.45);z-index:50;display:flex;justify-content:center;align-items:flex-start;padding:30px 12px;overflow:auto}
.modal{background:var(--card);border-radius:16px;max-width:1100px;width:100%;padding:20px;box-shadow:0 20px 60px rgba(0,0,0,.3)}
</style></head><body>
<div class="app">
<aside><div class="brand"><div class="logo">V</div><div><b>Синхронизация с Vali</b><small>Vali → Shopify</small></div></div><nav id="tabs"></nav><div class="foot" id="ver"></div></aside>
<div class="main"><header class="top"><h1 id="title"></h1><div class="actions"><span id="dirty" class="pill" hidden>Незапазени промени</span><button class="btn primary" id="saveBtn">Запази настройките</button></div></header>
<div class="content" id="view">Зареждане…</div></div></div>
<div id="toast"></div>
<script>
const PAGE_VERSION='__VERSION__';
let S=null,STATE=null,tab='link',FLASH=null;
const $=s=>document.querySelector(s);
function h(tag,attrs,...kids){const e=document.createElement(tag);for(const[k,v]of Object.entries(attrs||{})){if(k.startsWith('on'))e.addEventListener(k.slice(2),v);else if(v!==false&&v!=null)e.setAttribute(k,v===true?'':v);}for(const c of kids.flat()){if(c==null)continue;e.append(c.nodeType?c:document.createTextNode(String(c)));}return e;}
async function api(path,opt){const r=await fetch(path,opt);const j=await r.json();if(!r.ok)throw new Error(j.error||'Грешка');return j;}
const post=(p,b)=>api(p,{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify(b)});
function toast(t,kind){const e=$('#toast');e.textContent=t;e.className='show '+(kind||'');clearTimeout(toast.t);toast.t=setTimeout(()=>{e.className='';},3200);}
function mark(){$('#dirty').hidden=false;}
let isDirty=()=>!$('#dirty').hidden;
const ICONS={
 link:'<svg viewBox="0 0 24 24"><path d="M10 13a5 5 0 0 0 7.07 0l3-3a5 5 0 0 0-7.07-7.07l-1.5 1.5"/><path d="M14 11a5 5 0 0 0-7.07 0l-3 3a5 5 0 0 0 7.07 7.07l1.5-1.5"/></svg>',
 box:'<svg viewBox="0 0 24 24"><path d="M21 8l-9-5-9 5v8l9 5 9-5z"/><path d="M3 8l9 5 9-5M12 13v8"/></svg>',
 layers:'<svg viewBox="0 0 24 24"><path d="M12 2l10 5-10 5L2 7z"/><path d="M2 17l10 5 10-5M2 12l10 5 10-5"/></svg>',
 percent:'<svg viewBox="0 0 24 24"><path d="M19 5L5 19"/><circle cx="7" cy="7" r="2.5"/><circle cx="17" cy="17" r="2.5"/></svg>',
 eye:'<svg viewBox="0 0 24 24"><path d="M1 12s4-8 11-8 11 8 11 8-4 8-11 8S1 12 1 12z"/><circle cx="12" cy="12" r="3"/></svg>',
 refresh:'<svg viewBox="0 0 24 24"><path d="M21 12a9 9 0 0 0-15.5-6.3L3 8"/><path d="M3 3v5h5"/><path d="M3 12a9 9 0 0 0 15.5 6.3L21 16"/><path d="M16 16h5v5"/></svg>',
 lock:'<svg viewBox="0 0 24 24"><rect x="4" y="11" width="16" height="10" rx="2"/><path d="M8 11V7a4 4 0 0 1 8 0v4"/></svg>',
 image:'<svg viewBox="0 0 24 24"><rect x="3" y="3" width="18" height="18" rx="2"/><circle cx="8.5" cy="8.5" r="1.5"/><path d="M21 15l-5-5L5 21"/></svg>'};
function icon(n){const s=document.createElement('span');s.className='ic';s.innerHTML=ICONS[n];return s;}
function expand(text){const out=[];for(const line of text.split('\n')){const parts=line.split('>').map(x=>x.trim()).filter(Boolean);for(let i=1;i<=parts.length;i++){const p=parts.slice(0,i).join(' > ');if(!out.includes(p))out.push(p);}}return out;}
function sel(options,value,onchange,blank){const s=h('select',{onchange:e=>onchange(e.target.value)});if(blank!=null)s.append(h('option',{value:''},blank));for(const o of options)s.append(h('option',{value:o.v},o.l));s.value=options.some(o=>o.v===value)?value:'';return s;}
const catOpts=c=>c.map(x=>({v:x,l:x}));
const groupOpts=()=>STATE.groups.map(g=>({v:g.id,l:g.name+' ('+g.count+')'}));
const brandOpts=()=>STATE.brands.map(b=>({v:b.name,l:b.name+' ('+b.count+')'}));
const money=x=>(x!=null&&!isNaN(x))?Number(x).toFixed(2):'';
const vatF=()=>1+((S&&S.vat_rate!=null?S.vat_rate:20)/100);
const inclF=()=>!!(S&&S.feed_price_includes_vat);
const costEx=x=>x==null?null:(inclF()?x/vatF():x);
const costInc=x=>x==null?null:(inclF()?x:x*vatF());
const badge=(t,k)=>h('span',{class:'badge'+(k?' '+k:'')},t);
const kpi=(l,v,s)=>h('div',{class:'kpi'},h('div',{class:'l'},l),h('div',{class:'v'},v),h('div',{class:'s'},s||''));
const card=(title,desc,...kids)=>h('section',{class:'card'},h('h2',{},title),desc?h('p',{class:'desc'},desc):null,...kids);
function pager(r,go){return h('div',{class:'row'},h('button',{class:'btn sm',disabled:r.page<=1,onclick:()=>go(r.page-1)},'← Предишна'),h('span',{class:'mut'},'Страница '+r.page+' от '+r.pages+' · '+r.total+' продукта'),h('button',{class:'btn sm',disabled:r.page>=r.pages,onclick:()=>go(r.page+1)},'Следваща →'));}
async function load(){STATE=await api('/api/state');S=STATE.settings;$('#dirty').hidden=true;$('#ver').textContent='Версия '+STATE.version+' · цените на Vali са без ДДС';if(STATE.version!==PAGE_VERSION)toast('Страницата е остаряла — натисни Ctrl+F5','bad');render();loadStoreCats();}
$('#saveBtn').onclick=async()=>{try{await post('/api/settings',S);await load();toast('Настройките са запазени ✓');}catch(e){toast(e.message,'bad');}};
window.addEventListener('beforeunload',e=>{if(isDirty()){e.preventDefault();e.returnValue='';}});
ICONS.swap='<svg viewBox="0 0 24 24"><path d="M7 4L3 8l4 4"/><path d="M3 8h14"/><path d="M17 20l4-4-4-4"/><path d="M21 16H7"/></svg>';
const TABS=[['link','Админ панел','link','Админ панел'],['products','Всички продукти','box','Всички продукти от Vali'],['groups','Категории → колекции','layers','Категории на Vali → колекции в магазина'],['markups','Надценки','percent','Цени и надценки'],['compete','Съвпадения с Асбис','swap','Съвпадения с продуктите на Асбис'],['preview','Нови продукти','eye','Нови продукти за качване'],['sync','Синхронизация','refresh','Синхронизация с Shopify']];
function render(){const t=$('#tabs');t.replaceChildren(...TABS.map(([k,n,ic])=>h('button',{class:k===tab?'on':'',onclick:()=>{tab=k;render();}},icon(ic),n)));
 $('#title').textContent=TABS.find(x=>x[0]===tab)[3];const v=$('#view');v.replaceChildren();({link:viewLink,products:viewProducts,groups:viewGroups,markups:viewMarkups,compete:viewCompete,preview:viewPreview,sync:viewSync})[tab](v);}
const fieldSelect=(key,opts)=>{const s=h('select',{onchange:e=>{S[key]=e.target.value;mark();}},...opts.map(([a,b])=>h('option',{value:a},b)));s.value=S[key];return s;};
const fieldCheck=(key,label,after)=>h('label',{class:'row',style:'margin:4px 0'},h('input',{type:'checkbox',checked:!!S[key],onchange:e=>{S[key]=e.target.checked;mark();if(after)after();}}),label);
const lrow=(label,...kids)=>h('div',{class:'row'},h('span',{class:'lbl'},label),...kids);
const ownerBadge=o=>({vali:badge('при Vali','ok'),asbis:badge('при Асбис','acc'),manual:badge('ръчен продукт',''),ignored:badge('игнорирано','warn'),skip:badge('пропуснат','bad')})[o]||badge(o);

function downloadRow(){
 const msg=h('span',{class:'mut'});let timer=null;
 if(FLASH){msg.className=FLASH.err?'warnt':'okt';msg.textContent=FLASH.text;}
 async function poll(){if(!msg.isConnected){clearInterval(timer);return;}
  try{const j=await api('/api/job');
   if(j.state==='downloading'){msg.className='mut';msg.textContent=(j.message||'Сваляне…')+(j.done?(' '+j.done+(j.total?(' от '+j.total):'')+' продукта'):'');}
   else if(j.state==='done'){clearInterval(timer);FLASH={text:j.message};toast('Данните са свалени ✓');await load();}
   else if(j.state==='error'){clearInterval(timer);FLASH={text:j.error,err:true};msg.className='warnt';msg.textContent=j.error;}
  }catch(e){clearInterval(timer);msg.className='warnt';msg.textContent=e.message;}}
 const go=full=>async()=>{try{await post('/api/settings',S);$('#dirty').hidden=true;FLASH=null;await post('/api/vali_refresh',{full});msg.className='mut';msg.textContent='Започва сваляне…';clearInterval(timer);timer=setInterval(poll,1000);}catch(e){msg.className='warnt';msg.textContent=e.message;}};
 if(STATE.job==='downloading')timer=setInterval(poll,1000);
 return h('div',{class:'row'},h('button',{class:'btn primary',onclick:go(true)},'Свали всички данни от Vali'),h('button',{class:'btn',onclick:go(false)},'Само цени и наличности'),msg);
}

function viewLink(v){
 const c=STATE.counts;
 v.append(h('div',{class:'kpis'},kpi('Продукти от Vali',c.total,STATE.basic_at?('обновени '+STATE.basic_at):'още не са свалени'),kpi('С наличност',c.available,'„по заявка“ (не се зареждат): '+c.on_request),
  kpi('Категории',STATE.groups.length,Object.keys(S.category_mappings).length+' свързани с колекция'),kpi('Цени от Асбис',STATE.asbis.count||0,STATE.asbis.at?('обновени '+STATE.asbis.at):'няма данни'),
  kpi('В магазина',STATE.synced+STATE.owned,STATE.synced+' нови от Vali · '+STATE.owned+' поети от Асбис')));
 const sample=h('div');
 v.append(card('Достъп до Vali','API ключът (токенът), който ти е дал Vali. Пази се само на този компютър (settings.json). Не го изпращай на други хора.',
  lrow('API ключ',h('input',{type:'text',class:'mask',autocomplete:'off',name:'vali-token',size:60,value:S.vali_token,oninput:e=>{S.vali_token=e.target.value;mark();}})),
  lrow('Доставната цена е',fieldSelect('price_field',[['partner','Партньорската цена (price_partner)'],['client','Клиентската цена (price_client)']])),
  fieldCheck('use_promo','Ако има промоционална цена и е по-ниска – ползвай нея'),
  downloadRow(),
  h('p',{class:'desc',style:'margin:8px 0 0'},'„Всички данни“ сваля и описанията, снимките и характеристиките (по-бавно, нужно е първия път и веднъж седмично). „Само цени и наличности“ е бързото обновяване. Автоматичното обновяване прави това само.'),
  h('details',{},h('summary',{class:'mut'},'Как изглежда един продукт в API-то (за проверка)'),h('button',{class:'btn sm',onclick:async()=>{const r=await api('/api/vali_sample');sample.replaceChildren(h('pre',{class:'log'},r.text));}},'Покажи'),sample)));
 v.append(card('Цени от Асбис (за сравнение)','Същият линк като в приложението за Асбис („Цени и наличности на продукти“). По него се разбира колко струва продуктът при Асбис, за да се сравни с Vali.',
  lrow('Цени и наличности на Асбис',h('input',{type:'text',class:'mask',autocomplete:'off',name:'asbis-prices-url',size:60,value:S.asbis_price_url,oninput:e=>{S.asbis_price_url=e.target.value;mark();}})),
  h('p',{class:'desc',style:'margin:4px 0 0'},'Сравнението е без ДДС от двете страни: цената на Асбис (MY_PRICE) и цената на Vali се взимат директно, и двете са без ДДС.')));
 v.append(card('Как се показват новите продукти','',
  lrow('Заглавие на продукта',fieldSelect('title_mode',[['full','Пълното наименование от Vali'],['short','Кратко (до първата запетая)']])),
  fieldCheck('sku_in_description','Показвай артикулния номер най-горе в описанието')));
 const tb=h('tbody');
 for(const st of STATE.statuses){
  const cur=S.status_qty[st.id]!=null?S.status_qty[st.id]:st.default;
  tb.append(h('tr',{},h('td',{},st.name),h('td',{class:'mut'},st.id),h('td',{class:'num'},st.count),
   h('td',{},st.onreq?badge('по заявка – не се зарежда','warn'):h('span',{},h('input',{type:'number',min:'0',value:cur,onchange:e=>{S.status_qty[st.id]=parseInt(e.target.value)||0;mark();}}),' бр.'))));}
 v.append(card('Наличности','Vali дава статус (а не точен брой). Тук задаваш колко бройки да се показват в магазина за всеки статус. 0 = няма наличност: такива продукти НЕ се качват като нови и не се поемат от Асбис; качват се автоматично чак когато статусът им стане наличен.',
  STATE.statuses.length?h('div',{class:'tw'},h('table',{},h('thead',{},h('tr',{},h('th',{},'Статус при Vali'),h('th',{},'ID'),h('th',{class:'num'},'Продукти'),h('th',{},'Бройки в магазина'))),tb)):h('p',{class:'mut'},'Първо свали данните.')));
}

function productTable(rows,withGroup){
 const heads=['Код','Модел','Наименование','Марка','Статус','Партньорска €','Промо €','Доставна €','Клиентска €','Снимки'].concat(withGroup?['Категория']:[]);
 return h('div',{class:'tw'},h('table',{class:'dense'},h('thead',{},h('tr',{},heads.map((x,i)=>h('th',{class:(i>=5&&i<=9)?'num':''},x)))),
  h('tbody',{},rows.map(x=>h('tr',{style:'cursor:pointer',onclick:()=>openProduct(x.id)},h('td',{},x.ref||x.id),h('td',{},x.model),h('td',{class:'wrap'},x.name),h('td',{},x.brand),
   h('td',{},badge(x.status,x.qty>0?'ok':'')),h('td',{class:'num'},money(x.partner)),h('td',{class:'num mut'},x.promo?money(x.promo):''),h('td',{class:'num strong'},money(x.cost)),
   h('td',{class:'num mut'},money(x.client)),h('td',{class:'num'},x.images),withGroup?h('td',{class:'mut'},x.cat):null)))));}

function viewProducts(v){
 const q=h('input',{placeholder:'Търси по код, модел, баркод, име, марка…',onkeydown:e=>{if(e.key==='Enter')run(1);}});
 const g=sel(groupOpts(),'',()=>run(1),'Всички категории');const b=sel(brandOpts(),'',()=>run(1),'Всички марки');
 const only=sel([{v:'available',l:'Само с наличност'}],'',()=>run(1),'Всички');
 const out=h('div');
 async function run(page){out.textContent='Зареждане…';try{const r=await post('/api/products',{q:q.value,group:g.value,brand:b.value,only:only.value,page});out.replaceChildren(pager(r,run),productTable(r.rows,true),pager(r,run));}catch(e){out.textContent=e.message;}}
 v.append(card('Всички продукти','Цените на Vali са без ДДС. Натисни ред, за да видиш как ще изглежда продуктът в магазина.',h('div',{class:'row'},q,g,b,only,h('button',{class:'btn primary',onclick:()=>run(1)},'Покажи')),out));
 run(1);
}

async function openProduct(id){
 const bg=h('div',{class:'modalbg',onclick:e=>{if(e.target===bg)bg.remove();}}),m=h('div',{class:'modal'},'Зареждане…');bg.append(m);document.body.append(bg);
 try{const r=await post('/api/product',{id,settings:S});
  const docCss='<!doctype html><meta charset="utf-8"><style>body{font:15px/1.6 system-ui,Segoe UI,Arial,sans-serif;color:#1c2430;margin:16px}img{max-width:100%;height:auto}table{border-collapse:collapse;width:100%}th,td{border:1px solid #dfe3e8;padding:6px 10px;text-align:left;vertical-align:top}th{background:#f4f5f9;width:38%}</style>';
  const main=h('img',{src:r.images[0]||'',style:'width:100%;max-height:320px;object-fit:contain;border:1px solid var(--line);border-radius:12px;background:#fff'});
  const thumbs=h('div',{class:'row'},r.images.slice(0,8).map(u=>h('img',{src:u,style:'width:60px;height:60px;object-fit:contain;border:1px solid var(--line);border-radius:8px;background:#fff;cursor:pointer',onclick:()=>{main.src=u;}})));
  const row=r.row;
  const price=row&&row.final?h('div',{class:'calc'},h('div',{class:'step'},h('small',{},'Доставна без ДДС'),h('b',{},money(row.cost_ex)+' €')),h('span',{class:'arrow'},'→'),h('div',{class:'step'},h('small',{},'+ надценка '+row.pct+'% ('+row.rule+')'),h('b',{},money(row.sell_ex)+' €')),h('span',{class:'arrow'},'→'),h('div',{class:'step'},h('small',{},'+ ДДС '+r.vat+'%'),h('b',{style:'font-size:20px'},money(row.final)+' €'))):h('p',{},row?badge(row.reason,'bad'):badge('„по заявка“ – не се зарежда','warn'));
  const frame=h('iframe',{sandbox:'allow-same-origin',srcdoc:docCss+r.body_html,style:'width:100%;height:480px;border:1px solid var(--line);border-radius:12px;background:#fff',onload:e=>{try{e.target.style.height=Math.min(e.target.contentDocument.documentElement.scrollHeight+24,1400)+'px';}catch(_){}}});
  m.replaceChildren(h('div',{class:'row',style:'justify-content:space-between;margin-top:0'},h('h2',{style:'margin:0'},r.title),h('button',{class:'btn',onclick:()=>bg.remove()},'Затвори')),
   h('div',{class:'row'},badge(r.brand||'—','acc'),badge('SKU: '+r.sku,''),row&&row.collection?badge('колекция: '+row.collection,'ok'):badge('категорията не е свързана','warn'),badge('снимки: '+r.images.length,r.images.length?'ok':'warn'),badge('характеристики: '+r.info.shown+' от '+r.info.specs,''),r.has_full?null:badge('няма пълни данни','bad')),
   h('div',{class:'row',style:'align-items:flex-start;gap:20px'},h('div',{style:'flex:0 0 320px;max-width:100%'},r.images.length?main:h('div',{class:'mut'},'Няма снимки.'),thumbs),h('div',{style:'flex:1 1 360px;min-width:0'},price,...r.videos.map(u=>h('div',{},h('a',{href:u,target:'_blank',rel:'noopener'},'▶ '+u))))),
   frame);
 }catch(e){m.textContent=e.message;}
}

function groupBox(id){
 const q=h('input',{placeholder:'Търси в категорията…',onkeydown:e=>{if(e.key==='Enter')run(1);}}),out=h('div');
 async function run(page){out.textContent='Зареждане…';try{const r=await post('/api/products',{q:q.value,group:id,size:25,page});out.replaceChildren(productTable(r.rows,false),pager(r,run));}catch(e){out.textContent=e.message;}}
 run(1);return h('div',{class:'subbox'},h('div',{class:'row',style:'margin-top:0'},q,h('button',{class:'btn sm',onclick:()=>run(1)},'Търси')),out);
}

let STORE=null,STORE_INFO='';
async function loadStoreCats(force){
 if(STORE&&!force)return;
 const empty={collections:[],skipped_smart:0};
 if(!(S.shopify_shop&&S.shopify_client_id&&S.shopify_client_secret)){STORE=empty;STORE_INFO='Свържи Shopify в раздел „Синхронизация“, за да се заредят колекциите от магазина.';return;}
 try{STORE=await post('/api/shopify_collections',{settings:S});STORE_INFO='';}
 catch(e){STORE=empty;STORE_INFO='Колекциите от магазина не са заредени: '+e.message;}
}
function selGroups(groups,value,onchange,blank){
 const opts=[];if(blank!=null)opts.push({v:'',l:blank});
 for(const g of groups){opts.push({head:g.label});for(const o of g.options)opts.push(o);}
 const cur=opts.find(o=>!o.head&&o.v===value&&!o.disabled);
 const btn=h('button',{type:'button',class:'btn sm pick'},(cur?cur.l.replace(/^[\u00a0 ↳]+/,'').trim()&&(cur.t||cur.l):'')||blank||'— избери —');
 if(cur&&cur.t)btn.textContent=cur.t.replace(/ > /g,' › ');
 btn.onclick=e=>{e.stopPropagation();closePick();
  const r=btn.getBoundingClientRect(),box=h('div',{class:'pickbox'});
  box.style.left=Math.max(8,Math.min(r.left,innerWidth-340))+'px';
  const below=innerHeight-r.bottom;box.style.maxHeight=Math.max(220,Math.min(440,below>260?below-12:r.top-12))+'px';
  if(below>260)box.style.top=(r.bottom+4)+'px';else box.style.bottom=(innerHeight-r.top+4)+'px';
  const srch=h('input',{class:'picksearch',placeholder:'Търси колекция…',oninput:()=>{const f=srch.value.toLowerCase();box.querySelectorAll('.pickitem').forEach(x=>{x.style.display=x.textContent.toLowerCase().includes(f)?'':'none';});}});
  srch.onclick=ev=>ev.stopPropagation();box.append(srch);
  for(const o of opts){
   if(o.head){box.append(h('div',{class:'pickhead'},o.head));continue;}
   const it=h('div',{class:'pickitem'+(o.v===value?' sel':'')+(o.disabled?' dis':''),title:o.t||o.l},o.l);
   if(!o.disabled)it.onclick=ev=>{ev.stopPropagation();closePick();onchange(o.v);btn.textContent=o.v?(o.t||o.l).replace(/ > /g,' › '):(blank||'— избери —');};
   box.append(it);}
  document.body.append(box);srch.focus();const sel=box.querySelector('.sel');if(sel)sel.scrollIntoView({block:'nearest'});};
 return btn;}
function closePick(){document.querySelectorAll('.pickbox').forEach(x=>x.remove());}
document.addEventListener('click',closePick);
addEventListener('resize',closePick);
document.addEventListener('scroll',e=>{if(!(e.target.closest&&e.target.closest('.pickbox')))closePick();},true);
function viewGroups(v){
 const info=h('div',{class:'mut'});
 function summary(){info.textContent=STORE_INFO||(!STORE?'Зареждане на колекциите от магазина…':('Колекции в магазина: '+STORE.collections.length+(STORE.skipped_smart?(' (автоматичните не могат да се ползват: '+STORE.skipped_smart+')'):'')));}
 const groupsFor=()=>{const cols=(STORE&&STORE.collections)||[];return cols.length?[{label:'Колекции в магазина ('+cols.length+')',options:cols.map(c=>({v:c.title,l:c.title}))}]:[];};
 const q=h('input',{placeholder:'Търси категория, марка или колекция…',size:46,oninput:()=>fill()});
 const unm=h('label',{class:'row',style:'margin:0'},h('input',{type:'checkbox',onchange:()=>fill()}),'само несвързаните');
 const body=h('tbody');
 v.append(card('Колекции от магазина','Тук свързваш категориите на Vali с колекциите в магазина. Несвързаните категории не се качват като нови продукти. Продуктите, които вече са в магазина от Асбис, остават в своите колекции.',
  h('div',{class:'row',style:'margin-top:0'},h('button',{class:'btn sm',onclick:async()=>{info.textContent='Зареждане…';await loadStoreCats(true);summary();fill();}},'Опресни от Shopify')),info));
 v.append(card('Категории на Vali','',h('div',{class:'row'},q,unm),
  h('div',{class:'tw'},h('table',{},h('thead',{},h('tr',{},h('th',{},'Категория'),h('th',{},'Марки'),h('th',{class:'num'},'Продукти'),h('th',{},'Колекция в магазина'),h('th',{},''))),body))));
 function fill(){const f=q.value.toLowerCase(),only=unm.querySelector('input').checked,gs=groupsFor();body.replaceChildren();
  for(const g of STATE.groups){const cur=S.category_mappings[g.id]||'';if(f&&!(g.name+' '+(g.brands||'')+' '+cur).toLowerCase().includes(f))continue;if(only&&cur)continue;
   const subTd=h('td',{colspan:5,style:'padding:0;white-space:normal'});const sub=h('tr',{style:'display:none'},subTd);
   const btn=h('button',{class:'btn sm',onclick:()=>{const open=sub.style.display==='none';sub.style.display=open?'':'none';btn.textContent=open?'Скрий продуктите ▴':'Покажи продуктите ▾';if(open&&!subTd.firstChild)subTd.append(groupBox(g.id));}},'Покажи продуктите ▾');
   body.append(h('tr',{},h('td',{class:'wrap',style:'max-width:360px'},g.name),h('td',{class:'mut'},g.brands),h('td',{class:'num'},g.count),
    h('td',{},gs.length?selGroups(gs,cur,val=>{if(!val){delete S.category_mappings[g.id];mark();return;}S.category_mappings[g.id]=val;const c=STORE.collections.find(x=>x.title===val);if(c)S.category_collections[val]=c.id;mark();},'— не качвай —'):h('span',{class:'mut'},cur||'няма колекции')),h('td',{},btn)),sub);}}
 summary();fill();
 if(!STORE)loadStoreCats().then(()=>{if(info.isConnected){summary();fill();}});
}

const SCOPES=[{v:'group',l:'Категория на Vali'},{v:'brand',l:'Марка'},{v:'brand_group',l:'Марка само в определена категория'}];
function viewMarkups(v){
 const ex=h('div',{class:'calc'});
 function renderEx(){const vf=vatF(),sell=100*(1+(S.default_markup||0)/100);const st=(t,val,sm)=>h('div',{class:'step'},h('small',{},t),h('b',{},val),sm?h('small',{},sm):null);const ar=()=>h('span',{class:'arrow'},'→');
  ex.replaceChildren(h('span',{class:'mut'},'Пример:'),st('От Vali (без ДДС)','100.00 €'),ar(),st('+ надценка '+(S.default_markup||0)+'%',money(sell)+' €','без ДДС'),ar(),st('+ ДДС '+S.vat_rate+'%',money(sell*vf)+' €','цена за клиента'));}
 v.append(card('Цена и ДДС','Vali дава цените без ДДС. Надценката се добавя върху цената без ДДС, а накрая се добавя ДДС.',
  lrow('ДДС',h('input',{type:'number',step:'0.1',value:S.vat_rate,oninput:e=>{S.vat_rate=parseFloat(e.target.value)||0;mark();renderEx();}}),' %'),
  lrow('Обща надценка',h('input',{type:'number',step:'0.1',value:S.default_markup,oninput:e=>{S.default_markup=parseFloat(e.target.value)||0;mark();renderEx();}}),' % (важи за всичко без правило)'),ex));
 renderEx();
 const pr=h('select',{onchange:e=>{S.conflict_priority=e.target.value;mark();}},h('option',{value:'group'},'категорията'),h('option',{value:'brand'},'марката'));pr.value=S.conflict_priority||'group';
 const tb=h('tbody');
 function fillR(){tb.replaceChildren();S.markup_rules.forEach((r,i)=>{const t=h('td',{});
   if(r.scope==='brand'||r.scope==='brand_group')t.append(sel(brandOpts(),r.brand||'',x=>{r.brand=x;mark();},'— марка —'),' ');
   if(r.scope==='group'||r.scope==='brand_group')t.append(sel(groupOpts(),r.group||'',x=>{r.group=x;mark();},'— категория —'));
   tb.append(h('tr',{},h('td',{},sel(SCOPES,r.scope,x=>{r.scope=x;mark();fillR();})),t,h('td',{},h('input',{type:'number',step:'0.1',value:r.pct,onchange:e=>{r.pct=parseFloat(e.target.value)||0;mark();}}),' %'),
    h('td',{},h('button',{class:'btn sm',onclick:()=>{S.markup_rules.splice(i,1);mark();fillR();}},'Махни'))));});}
 v.append(card('Правила за надценка (за новите продукти от Vali)','Правилата важат за продуктите, които се качват нови от Vali. За продуктите, поети от Асбис, виж раздел „Съвпадения с Асбис“.',
  h('div',{class:'row'},'Ако продукт попада и в категория с правило, и в марка с правило, печели: ',pr),
  h('div',{class:'tw'},h('table',{},h('thead',{},h('tr',{},h('th',{},'Правилото важи за'),h('th',{},'Кое точно'),h('th',{},'Надценка'),h('th',{},''))),tb)),
  h('div',{class:'row'},h('button',{class:'btn',onclick:()=>{S.markup_rules.push({scope:'group',group:'',pct:S.default_markup});mark();fillR();}},'+ Добави правило'))));
 fillR();
}

function viewCompete(v){
 const num=(key,step)=>h('input',{type:'number',step:step||'0.1',value:S[key],oninput:e=>{S[key]=parseFloat(e.target.value)||0;mark();}});
 const mb=k=>h('label',{},h('input',{type:'checkbox',checked:S.match_by[k]!==false,onchange:e=>{S.match_by[k]=e.target.checked;mark();}}),' '+({barcode:'баркод',sku:'SKU / код на производителя',name:'точно еднакво име'})[k]+'  ');
 v.append(card('Правила','Продуктите на Vali, които вече са в магазина от Асбис, не се добавят втори път. Ако Vali е по-евтин (доставна цена без ДДС), продуктът минава на Vali: цената и наличността идват от Vali, а описанието, снимките и колекцията остават. Ако Асбис отново стане по-евтин или Vali остане без наличност, продуктът се връща на Асбис.',
  fieldCheck('compete','Сравнявай цените и поемай по-евтините продукти'),
  lrow('Търси съвпадение по',mb('barcode'),mb('sku'),mb('name')),
  lrow('Поемай, ако Vali е по-евтин поне с',num('min_diff_pct'),' % (за да не се сменя доставчикът заради стотинки)'),
  fieldCheck('take_when_asbis_out','Поемай и когато Асбис няма наличност, а Vali има'),
  lrow('Надценка на поетите продукти',fieldSelect('takeover_markup',[['same','Същата като досега (процентът, който продуктът има в магазина)'],['rules','По правилата за Vali от раздел „Надценки“']])),
  h('p',{class:'desc',style:'margin:8px 0 0'},'Важно: приложението за Асбис трябва да е версия 32 или по-нова. Тя пропуска продуктите с таг „vali-owned“ и не им връща цената на Асбис.')));
 const q=h('input',{placeholder:'Търси…',onkeydown:e=>{if(e.key==='Enter')run(false);}});
 const f=h('select',{onchange:()=>run(false)},...[['all','Всички съвпадения'],['vali','При Vali (по-евтини)'],['asbis','Остават при Асбис'],['manual','Ръчни продукти'],['ignored','Игнорирани'],['skip','Пропуснати']].map(([a,b])=>h('option',{value:a},b)));
 const info=h('div',{class:'kpis'}),out=h('div',{class:'mut'},'Натисни „Провери“. Първия път се четат всички продукти от магазина (може да отнеме минута).');
 async function run(refresh){out.textContent=refresh?'Чета продуктите от магазина…':'Изчисляване…';
  try{await post('/api/settings',S);$('#dirty').hidden=true;const r=await post('/api/matches',{settings:S,refresh,filter:f.value,q:q.value});show(r);}catch(e){out.className='warnt';out.textContent=e.message;}}
 function show(r){const m=r.summary;out.className='';
  info.replaceChildren(kpi('Съвпадения',m.matched,'баркод '+m.by['баркод']+' · SKU '+m.by['SKU']+' · име '+m.by['име']),kpi('При Vali',m.vali,'по-евтини или Асбис няма наличност'),kpi('При Асбис',m.asbis,''),
   kpi('Не се пипат',m.manual+m.ignored+m.skip,'ръчни '+m.manual+' · игнорирани '+m.ignored),kpi('Продукти в магазина',m.shop,'прочетени '+(m.shop_at||'—')));
  const t=h('div',{class:'tw'},h('table',{class:'dense'},h('thead',{},h('tr',{},['Vali','В магазина','SKU','По','Асбис без ДДС €','Vali без ДДС €','Разлика','Нова цена с ДДС','Сега в магазина (с ДДС)','Решение','Защо',''].map((x,i)=>h('th',{class:[4,5,6,7,8].includes(i)?'num':''},x)))),
   h('tbody',{},r.rows.map(d=>{const ign=S.match_ignore.includes(d.vid);
    return h('tr',{},h('td',{class:'wrap'},d.vname,h('div',{class:'mut'},(d.ref||d.vid)+(d.model?(' · '+d.model):'')+' · '+d.v_status)),h('td',{class:'wrap'},d.shop_title),h('td',{},d.sku),h('td',{},d.how),
     h('td',{class:'num'},money(d.a_cost),h('div',{class:'mut'},d.a_avail)),h('td',{class:'num strong'},money(d.v_cost)),h('td',{class:'num '+(d.diff!=null&&d.diff<0?'okt':'mut')},d.diff!=null?(d.diff>0?'+':'')+d.diff+'%':''),
     h('td',{class:'num strong'},d.final!=null?money(d.final):''),h('td',{class:'num mut'},d.shop_price||''),h('td',{},ownerBadge(d.owner),d.owned?h('div',{class:'mut'},'вече поет'):null),h('td',{class:'wrap mut'},d.reason),
     h('td',{},h('button',{class:'btn sm',onclick:()=>{if(ign)S.match_ignore=S.match_ignore.filter(x=>x!==d.vid);else S.match_ignore.push(d.vid);mark();run(false);}},ign?'Върни':'Игнорирай')));}))));
  out.replaceChildren(...[!m.asbis_loaded?h('p',{class:'warnt'},'Няма данни от Асбис – постави линка в „Админ панел“ и свали данните. Без него цените не се сравняват.'):null,
   h('p',{class:'mut'},'Показани '+r.rows.length+' от '+r.total+'. „Нова цена“ е цената, която ще има продуктът, ако е при Vali. „Игнорирай“ = това съвпадение е грешно, не пипай продукта.'),t].filter(Boolean));}
 v.append(info,card('Съвпадения','',h('div',{class:'row'},q,f,h('button',{class:'btn primary',onclick:()=>run(true)},'Провери (прочети магазина)'),h('button',{class:'btn',onclick:()=>run(false)},'Преизчисли')),out));
}

function viewPreview(v){
 const q=h('input',{placeholder:'Търси по код, име, марка, категория…',onkeydown:e=>{if(e.key==='Enter')run(1);}});
 const f=h('select',{onchange:()=>run(1)},h('option',{value:'upload'},'Само за качване'),h('option',{value:'skip'},'Само пропуснатите'),h('option',{value:'all'},'Всички'));
 const info=h('div',{class:'kpis'}),out=h('div');
 async function run(page){out.textContent='Изчисляване…';try{show(await post('/api/preview',{settings:S,q:q.value,filter:f.value,page}));}catch(e){out.textContent=e.message;}}
 function show(r){const m=r.summary,why=[];
  if(m.skip_unmapped)why.push(m.skip_unmapped+' без свързана категория');if(m.skip_zero)why.push(m.skip_zero+' без наличност');if(m.skip_noprice)why.push(m.skip_noprice+' без цена');if(m.skip_noimage)why.push(m.skip_noimage+' без снимка');if(m.skip_hidden)why.push(m.skip_hidden+' скрити');if(m.skip_nofull)why.push(m.skip_nofull+' без пълни данни');
  info.replaceChildren(kpi('Ще се качат',m.upload,'от '+m.total+' (без „по заявка“)'),kpi('Вече са в магазина',m.matched,'съвпадения – виж „Съвпадения с Асбис“'),kpi('Пропуснати',m.total-m.upload-m.matched,why.join(' · ')));
  const heads=['Код','SKU','Заглавие','Марка','Статус','Доставна без ДДС','Надценка','Без ДДС','Крайна с ДДС','Бр.','Колекция','Статус'];
  const t=h('div',{class:'tw'},h('table',{class:'dense'},h('thead',{},h('tr',{},heads.map((x,i)=>h('th',{class:[5,6,7,8,9].includes(i)?'num':''},x)))),
   h('tbody',{},r.rows.map(x=>{const ok=x.status==='ok';return h('tr',{style:'cursor:pointer',onclick:()=>openProduct(x.id)},h('td',{},x.ref||x.id),h('td',{},x.sku),h('td',{class:'wrap'},x.title),h('td',{},x.brand),h('td',{},x.status_name),
    h('td',{class:'num'},money(x.cost_ex)),h('td',{class:'num mut'},ok?x.pct+'%':''),h('td',{class:'num'},ok?money(x.sell_ex):''),h('td',{class:'num strong'},ok?money(x.final):''),h('td',{class:'num'},ok?x.qty:''),
    h('td',{},x.collection||h('span',{class:'mut'},x.cat||'—')),h('td',{},ok?badge('ще се качи','ok'):badge(x.reason,'bad')));}))));
  out.replaceChildren(pager(r,run),t,pager(r,run));}
 v.append(info,card('Нови продукти','Продукти на Vali, които ги няма в магазина. Показва и незапазените ти промени. Натисни ред за преглед.',h('div',{class:'row'},q,f,h('button',{class:'btn primary',onclick:()=>run(1)},'Покажи')),out));
 run(1);
}

function viewSync(v){
 let timer=null;
 const inp=(key,ph,type,size)=>h('input',{type:type||'text',autocomplete:type==='password'?'new-password':'off',name:'f-'+key,size:size||46,placeholder:ph||'',value:S[key]||'',oninput:e=>{S[key]=e.target.value;mark();}});
 const conn=h('div',{class:'row'}),status=h('div'),schedBox=h('div'),logBox=h('div'),secBox=h('div');
 async function saveQuiet(){await post('/api/settings',S);$('#dirty').hidden=true;}
 async function doCheck(){conn.replaceChildren(h('span',{class:'mut'},'Проверка…'));
  try{await saveQuiet();const r=await post('/api/shopify_check',{settings:S});
   conn.replaceChildren(...[badge('Свързано ✓','ok'),h('span',{},' Магазин: '+r.shop+' · валута: '+r.currency+' · локация: '+r.locations.join(', ')),r.currency!=='EUR'?badge('валутата не е EUR!','warn'):null,r.missing_scopes.length?badge('липсват права: '+r.missing_scopes.join(', '),'bad'):null].filter(Boolean));
  }catch(e){conn.replaceChildren(badge(e.message,'bad'));}}
 const MODES={dry:'Суха проба',test:'Пробно качване',full:'Пълно качване',update:'Обновяване',content:'Обновяване на описанията'};
 const btns=[],mk=(label,mode,cls,confirmText)=>{const b=h('button',{class:'btn'+(cls?' '+cls:''),onclick:async()=>{if(confirmText&&!confirm(confirmText))return;
   try{await saveQuiet();await post('/api/sync_start',{mode});ensurePoll();}catch(e){toast(e.message,'bad');}}},label);btns.push(b);return b;};
 const stopBtn=h('button',{class:'btn',hidden:true,onclick:async()=>{await post('/api/sync_stop',{});toast('Спирам след текущата партида…');}},'Спри');
 function renderStatus(j){
  const running=j.state==='running',src=j.state!=='idle'?j:(j.last||null),kids=[];
  if(src){const pct=j.total?Math.min(100,Math.round(100*j.done/j.total)):0;
   kids.push(h('div',{class:'row',style:'margin:0'},badge(MODES[src.mode]||src.mode,running?'acc':(src.state==='error'?'bad':'ok')),src.time?h('span',{class:'mut'},src.time):null,h('span',{class:src.state==='error'?'warnt':''},src.message||'')));
   if(running&&j.total)kids.push(h('div',{class:'bar'},h('i',{style:'width:'+pct+'%'})));
   kids.push(h('div',{class:'row mut'},'Създадени: '+src.created+' · поети от Асбис: '+(src.taken||0)+' · върнати на Асбис: '+(src.released||0)+' · цени: '+src.price+' · бройки: '+src.qty+' · тагове: '+src.tags+' · без наличност: '+src.zeroed));
   if(src.result){const r=src.result;kids.push(h('div',{class:'calc'},h('div',{},'Нови за качване: '+r.new+' · съвпадения с магазина: '+r.matched+' · ще се поемат от Асбис: '+r.take+' · остават при Vali: '+r.keep+' · ще се върнат на Асбис: '+r.release+(r.asbis?'':' · (няма цени от Асбис!)')),
    r.sample.length?h('div',{class:'mut'},'Примерни нови: '+r.sample.join(' · ')):null,r.sample_take.length?h('div',{class:'mut'},'Примерни поети: '+r.sample_take.join(' · ')):null,r.why?h('div',{class:'warnt'},r.why):null));}
   if(src.errors&&src.errors.length)kids.push(h('details',{open:true},h('summary',{class:'warnt'},'Грешки ('+src.errors.length+')'),h('div',{class:'mut'},...src.errors.slice(0,15).map(x=>h('div',{},x)))));}
  else kids.push(h('p',{class:'mut'},'Още няма изпълнения.'));
  kids.push(h('div',{class:'row mut'},'Създадени от Vali: '+j.synced+' · поети от Асбис: '+j.owned));
  status.replaceChildren(...kids);btns.forEach(b=>{b.disabled=running;});stopBtn.hidden=!running;
  const sc=j.schedule||{};
  const hours=h('select',{onchange:e=>{S.update_hours=parseInt(e.target.value);mark();}},...[1,2,3,6,12,24].map(n=>h('option',{value:n},'на всеки '+n+' ч.')));hours.value=S.update_hours||1;
  schedBox.replaceChildren(sc.supported===false?h('p',{class:'mut'},'Автоматичното пускане на компютъра работи само под Windows.'):h('div',{},
   h('div',{class:'row',style:'margin-top:0'},badge(sc.exists?'Включено':'Изключено',sc.exists?'ok':''),hours,
    h('button',{class:'btn primary',onclick:async()=>{try{await saveQuiet();await post('/api/schedule',{action:'on',hours:S.update_hours||1});toast('Включено ✓');poll();}catch(e){toast(e.message,'bad');}}},sc.exists?'Промени':'Включи'),
    sc.exists?h('button',{class:'btn',onclick:async()=>{await post('/api/schedule',{action:'off'});toast('Изключено');poll();}},'Изключи'):null)));
 }
 async function poll(){if(!status.isConnected){clearInterval(timer);timer=null;return;}try{const j=await api('/api/sync_status');renderStatus(j);if(j.state!=='running'){clearInterval(timer);timer=null;}}catch(e){clearInterval(timer);timer=null;}}
 function ensurePoll(){if(!timer)timer=setInterval(poll,1500);poll();}
 v.append(
  card('Връзка с Shopify','Може да ползваш същото приложение (Client ID и Client secret), което си направил за Асбис – правата са същите. Данните са само на този компютър.',
   lrow('Адрес на магазина (името.myshopify.com)',inp('shopify_shop','моят-магазин.myshopify.com')),
   lrow('Client ID',inp('shopify_client_id','','password')),lrow('Client secret',inp('shopify_client_secret','','password')),
   lrow('Статус на новите продукти',fieldSelect('new_product_status',[['DRAFT','Чернова (не се виждат за клиентите)'],['ACTIVE','Активни (веднага в магазина)']])),
   fieldCheck('skip_no_image','Не качвай нови продукти без снимка'),
   fieldCheck('auto_create_new','Автоматично добавяй нови продукти при обновяване (по най-много 200 на пускане)'),
   fieldCheck('status_tags','Добавяй таг за наличност („Наличност: Наличен“ / „Наличност: Ограничен“)'),
   h('details',{},h('summary',{class:'mut'},'Допълнително'),lrow('Версия на Shopify API',inp('shopify_api_version','2026-07','text',12)),
    lrow('Всички данни от Vali (описания, снимки) се свалят наново на всеки',h('input',{type:'number',min:'1',max:'30',value:S.full_refresh_days,onchange:e=>{S.full_refresh_days=parseInt(e.target.value)||7;mark();}}),' дни')),
   h('div',{class:'row'},h('button',{class:'btn primary',onclick:doCheck},'Провери връзката'),conn)),
  card('Качване и обновяване','Започни със сухата проба: тя показва колко нови продукта ще се качат и колко продукта на Асбис ще минат на Vali, без да променя нищо. После пробно качване на 5 продукта и чак тогава „Качи всичко“. Поемането на по-евтините продукти става при „Качи всичко“ и при всяко обновяване.',
   h('div',{class:'row'},mk('Суха проба (нищо не се променя)','dry'),mk('Пробно качване (5 нови продукта)','test','primary'),mk('Качи всичко','full','','Ще се създадат всички нови продукти и ще се поемат по-евтините продукти от Асбис. Направи ли сухата проба и пробното качване? Продължаваш ли?'),mk('Обнови сега (свали данни + цени + наличности)','update'),mk('Обнови описанията','content'),stopBtn),status),
  card('Автоматично обновяване на този компютър','Цените и наличностите се обновяват през избрания интервал, а описанията и снимките – веднъж седмично. Компютърът трябва да е включен.',schedBox),
  card('Автоматично обновяване без компютъра (GitHub, публично хранилище)','1) Изтегли файловете и ги качи в публичното хранилище. В тях няма ключове, линкове, надценки или цени, а списъкът със свързаните продукти е криптиран. 2) Покажи двете скрити стойности и ги сложи в GitHub → Settings → Secrets and variables → Actions. След всяка промяна на настройките (надценки, категории, наличности) обнови Secret VALI_SETTINGS.',
   h('div',{class:'row',style:'margin-top:0'},h('button',{class:'btn primary',onclick:async()=>{try{await saveQuiet();location.href='/api/export_cloud';}catch(e){alert(e.message);}}},'1) Изтегли файловете за GitHub'),
    h('button',{class:'btn',onclick:async()=>{try{await saveQuiet();const r=await api('/api/cloud_secrets');secBox.replaceChildren(...['VALI_SETTINGS','VALI_STATE_KEY'].map(k=>{const ta=h('textarea',{readonly:true,style:'min-height:'+(k==='VALI_SETTINGS'?'90px':'40px')+';font:12px ui-monospace,Consolas,monospace'});ta.value=r[k];
      return h('div',{style:'margin-top:10px'},h('div',{class:'row',style:'margin:0'},h('b',{},k),h('button',{class:'btn sm',onclick:async()=>{try{await navigator.clipboard.writeText(r[k]);}catch(_){ta.select();document.execCommand('copy');}toast('Копирано: '+k);}},'Копирай')),ta);}),
      h('p',{class:'mut'},'Не ги публикувай никъде другаде. Ключът VALI_STATE_KEY не се сменя – ако го загубиш, изтегли файловете наново.'));}catch(e){toast(e.message,'bad');}}},'2) Покажи скритите стойности (Secrets)')),secBox),
  card('Журнал','Последните записи от изпълненията.',h('div',{class:'row',style:'margin-top:0'},h('button',{class:'btn sm',onclick:async()=>{try{const r=await api('/api/sync_log');logBox.replaceChildren(h('pre',{class:'log'},r.lines.join('\n')||'Няма записи.'));}catch(e){logBox.textContent=e.message;}}},'Покажи журнала')),logBox));
 poll();api('/api/sync_status').then(j=>{if(j.state==='running')ensurePoll();});
}
load().catch(e=>{$('#view').textContent='Грешка: '+e.message;});
</script></body></html>
"""


# ---------- сървър ----------
class Handler(BaseHTTPRequestHandler):
    def log_message(self, *args):
        pass

    def _send(self, code, payload, ctype="application/json; charset=utf-8"):
        body = payload if isinstance(payload, bytes) else json.dumps(payload, ensure_ascii=False).encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(body)

    def _json_body(self):
        n = int(self.headers.get("Content-Length") or 0)
        return json.loads(self.rfile.read(n).decode("utf-8") or "{}")

    def do_GET(self):
        path = urlparse(self.path).path
        try:
            if path == "/":
                self._send(200, HTML.replace("__VERSION__", APP_VERSION).encode("utf-8"), "text/html; charset=utf-8")
            elif path == "/api/version":
                self._send(200, {"version": APP_VERSION})
            elif path == "/api/job":
                self._send(200, dict(JOB))
            elif path == "/api/sync_status":
                self._send(200, sync_status())
            elif path == "/api/cloud_secrets":
                self._send(200, cloud_secrets())
            elif path == "/api/vali_sample":
                self._send(200, sample_raw())
            elif path == "/api/sync_log":
                try:
                    lines = LOG_FILE.read_text(encoding="utf-8").splitlines()[-200:]
                except OSError:
                    lines = []
                self._send(200, {"lines": lines})
            elif path == "/api/state":
                self._send(200, get_state())
            elif path == "/api/export_cloud":
                body = cloud_export()
                self.send_response(200)
                self.send_header("Content-Type", "application/zip")
                self.send_header("Content-Disposition", 'attachment; filename="vali-za-github.zip"')
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)
            else:
                self._send(404, {"error": "Не е намерено"})
        except Exception as e:
            self._send(500, {"error": str(e)})

    def do_POST(self):
        path = urlparse(self.path).path
        try:
            body = self._json_body()
            if path == "/api/settings":
                new = clean_settings(body)
                if not new["cloud_key"]:  # страницата не знае ключа – не го губим при запис
                    new["cloud_key"] = load_settings()["cloud_key"]
                save_settings(new)
                self._send(200, {"ok": True})
            elif path == "/api/vali_refresh":
                start_job(bool(body.get("full")))
                self._send(200, {"ok": True})
            elif path == "/api/products":
                self._send(200, list_products(body))
            elif path == "/api/product":
                self._send(200, product_preview(body))
            elif path == "/api/matches":
                self._send(200, matches_view(body))
            elif path == "/api/shopify_check":
                self._send(200, check_connection(clean_settings(body.get("settings") or load_settings())))
            elif path == "/api/shopify_collections":
                self._send(200, list_store_collections(clean_settings(body.get("settings") or load_settings())))
            elif path == "/api/sync_start":
                mode = str(body.get("mode", ""))
                if mode not in ("dry", "test", "full", "update", "content"):
                    raise ValueError("Непознат режим.")
                start_sync_thread(mode)
                self._send(200, {"ok": True})
            elif path == "/api/sync_stop":
                set_sync(stop=True)
                self._send(200, {"ok": True})
            elif path == "/api/schedule":
                if body.get("action") == "on":
                    task_set(body.get("hours", 1))
                else:
                    task_remove()
                self._send(200, {"ok": True})
            elif path == "/api/preview":
                s = clean_settings(body.get("settings") or {})
                q = str(body.get("q", "")).strip().casefold()
                flt = body.get("filter", "upload")
                page = intclamp(body.get("page", 1), 1, 100000, 1)
                size = 200
                D = load_vali()
                matched = set()
                idx, a = load_shop_index(), load_asbis()
                if idx:
                    matched = set(build_matches(D, idx["items"], (a or {}).get("items") or {}, s, load_state())[0])
                rows, summary = build_new_rows(D, s, matched=matched)
                if flt == "upload":
                    rows = [r for r in rows if r["status"] == "ok"]
                elif flt == "skip":
                    rows = [r for r in rows if r["status"] != "ok"]
                if q:
                    rows = [r for r in rows if q in " ".join(str(r[k] or "") for k in ("ref", "sku", "title", "brand", "cat", "collection")).casefold()]
                total = len(rows)
                pages = max(1, (total + size - 1) // size)
                page = min(page, pages)
                self._send(200, {"rows": rows[(page - 1) * size:page * size], "summary": summary, "total": total, "page": page, "pages": pages})
            else:
                self._send(404, {"error": "Не е намерено"})
        except Exception as e:
            self._send(400, {"error": str(e)})


def main():
    if "--sync" in sys.argv:
        i = sys.argv.index("--sync")
        sys.exit(cli_sync(sys.argv[i + 1] if i + 1 < len(sys.argv) else "update"))
    url = "http://127.0.0.1:%d/" % PORT
    try:
        server = ThreadingHTTPServer(("127.0.0.1", PORT), Handler)
    except OSError:
        running = None
        try:
            with urllib.request.urlopen(url + "api/version", timeout=3) as r:
                running = json.loads(r.read().decode("utf-8")).get("version")
        except Exception:
            pass
        if running == APP_VERSION:
            print("Приложението вече работи. Отварям го в браузъра.")
            webbrowser.open(url)
        else:
            print("ВНИМАНИЕ: на порт %d работи друга/стара версия. Затвори другия черен прозорец и пусни start_vali.bat отново." % PORT)
        return
    print("Приложението за Vali работи на", url)
    print("Остави този прозорец отворен, докато го ползваш. За спиране го затвори.")
    if "--no-browser" not in sys.argv:
        threading.Timer(1.0, lambda: webbrowser.open(url)).start()
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass


if __name__ == "__main__":
    main()
