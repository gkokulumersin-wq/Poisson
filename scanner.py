import html
import hashlib
from bisect import bisect_left, bisect_right
import json
import math
from decimal import Decimal, ROUND_HALF_UP
import os
import re
import time
from datetime import datetime, timedelta, timezone
from difflib import SequenceMatcher

import requests

# ── AYARLAR (Environment variable ile workflow'dan ezilebilir) ────────────────
TELEGRAM_BOT_TOKEN = os.getenv("TELEGRAM_BOT_TOKEN", "").strip()
TELEGRAM_CHAT_ID = os.getenv("TELEGRAM_CHAT_ID", "").strip()
FORCE_SEND = os.getenv("FORCE_SEND", "false").lower() == "true"

TARIH_FILTRE = os.getenv("TARIH_FILTRE", "BUGUN").strip()
TOLERANS_YUZDE = float(os.getenv("TOLERANS_YUZDE", "4"))
MIN_BENZER_MAC = int(os.getenv("MIN_BENZER_MAC", "30"))
MS_MIN_PCT = float(os.getenv("MS_MIN_PCT", "8"))
SIRALA_BY = os.getenv("SIRALA_BY", "MS_AU_TOPLAM").strip().upper()  # MS_AU_TOPLAM | TOPLAM_YUZDE | MAX_FARK_PUAN

# Arşiv karşılaştırma filtreleri (ana tablo/n ve detay kartı için)
KULLAN_25_ALT = os.getenv("KULLAN_25_ALT", "false").lower() == "true"
KULLAN_25_UST = os.getenv("KULLAN_25_UST", "false").lower() == "true"
KULLAN_KG = os.getenv("KULLAN_KG", "false").lower() == "true"
KULLAN_IY = os.getenv("KULLAN_IY", "false").lower() == "true"
ALT_UST_TERS = os.getenv("ALT_UST_TERS", "false").lower() == "true"
LIG_FILTRE = os.getenv("LIG_FILTRE", "").strip()

# Önbellek (başlamış maçları son yakalanan oranıyla listede tutar)
GECMIS_GOSTER_DK = int(os.getenv("GECMIS_GOSTER_DK", "150"))
CACHE_SAKLAMA_SAAT = int(os.getenv("CACHE_SAKLAMA_SAAT", "36"))
SENT_SAKLAMA_GUN = int(os.getenv("SENT_SAKLAMA_GUN", "7"))
GITHUB_EKSIK_EKLE = os.getenv("GITHUB_EKSIK_EKLE", "true").lower() == "true"
GITHUB_YEDEK = os.getenv("GITHUB_YEDEK", "true").lower() == "true"
GITHUB_LIG_ESLE = os.getenv("GITHUB_LIG_ESLE", "false").lower() == "true"

# Doğrulanan Nesine pazar kodları
MTID_25 = int(os.getenv("MTID_25", "12"))
MTID_KG = int(os.getenv("MTID_KG", "38"))
MTID_IY = int(os.getenv("MTID_IY", "7"))

# GitHub arşiv ve çıktı dosyaları
GITHUB_REPO = os.getenv("GITHUB_REPO", "strouch/Oran-analiz").strip()
GITHUB_BRANCH = os.getenv("GITHUB_BRANCH", "main").strip()
STATE_FILE = os.getenv("STATE_FILE", "state.json").strip()
README_FILE = os.getenv("README_FILE", "README.md").strip()
DETAY_SIRA = int(os.getenv("DETAY_SIRA", "1"))
PAGES_FILE = os.getenv("PAGES_FILE", "docs/index.html").strip()
SCAN_LOG_FILE = os.getenv("SCAN_LOG_FILE", "data/tarama_kayit.json").strip()

# Profil V1: sabit kesim tarihi, ayrı %4/%5 keşif. Yeni versiyon için cutoff
# kontrollü değiştirilir; mevcut alarm, Top ve MS toleransı etkilenmez.
PROFILE_ENABLED = os.getenv("PROFILE_ENABLED", "true").lower() == "true"
PROFILE_CUTOFF = os.getenv("PROFILE_CUTOFF", "2026-12-28").strip()
PROFILE_MIN_N4 = max(1, int(os.getenv("PROFILE_MIN_N4", "15")))
PROFILE_MIN_N5 = max(1, int(os.getenv("PROFILE_MIN_N5", "20")))
PROFILE_MIN_HITS = max(1, int(os.getenv("PROFILE_MIN_HITS", "3")))
PROFILE_MIN_PCT = float(os.getenv("PROFILE_MIN_PCT", "10"))

# ── SABİTLER & YARDIMCILAR ────────────────────────────────────────────────────
TR_TZ = timezone(timedelta(hours=3))
IYMS_KEYS = ["1/1", "1/X", "1/2", "X/1", "X/X", "X/2", "2/1", "2/X", "2/2"]
IDX_12 = 2
IDX_21 = 6
IYMS_2_COL = "İY/MS %2 (n|2/1/1/2|%)"
IYMS_4_COL = "İY/MS %4 (n|2/1/1/2|%)"
CONSENSUS_COL = "Consensus"
PROFILE_COL = "İY/MS Profil"
IYMS_ARCHIVE_START = 15  # D[0:15] temel oranlar; IM[0:9] dokuz İY/MS oranıdır.

_TR_MAP = str.maketrans("çğıöşüÇĞİÖŞÜ", "cgiosuCGIOSU")
SESSION = requests.Session()


def js_round(x):
    return int(math.floor(x + 0.5))


def yz(a, n):
    return js_round(100 * a / n) if n else 0


def tr_f(v, dec=2):
    if v is None or (isinstance(v, float) and math.isnan(v)) or v <= 0:
        return "–"
    return f"{v:.{dec}f}".replace(".", ",")


def parse_odd(val):
    if val is None or val == "":
        return None
    try:
        v = float(str(val).replace(",", "."))
        return v if 1.01 < v < 1000.0 else None
    except (TypeError, ValueError):
        return None


def parse_float_or_none(val):
    if val is None or val == "":
        return None
    try:
        return float(str(val).replace(",", "."))
    except (TypeError, ValueError):
        return None


def _as_int(val, default=0):
    try:
        return int(val)
    except (TypeError, ValueError):
        return default


def md_cell(val):
    return str("" if val is None else val).replace("\r", " ").replace("\n", " ").replace("|", r"\|").strip()


def _norm_team(name):
    s = str(name or "").translate(_TR_MAP).lower()
    s = re.sub(r"[^a-z0-9\s]", " ", s)
    s = re.sub(
        r"\b(fc|cf|sc|fk|sk|ac|as|cd|ca|rc|sv|vfl|vfb|tsv|afc|bk|ik|if|ifk|nk|hjk|ks|ss|us|ud|sd|ad|kv)\b",
        " ",
        s,
    )
    return re.sub(r"\s+", " ", s).strip()


def _team_flags(name):
    s = str(name or "").translate(_TR_MAP).lower()
    flags = set()
    if re.search(r"\b(u\d{2}|gencler|youth|akademi)\b", s):
        flags.add("YOUTH")
    if re.search(r"\b(kadin|women|ladies|\bw\b|\(k\)|\(w\)|femenino|feminin)\b", s):
        flags.add("WOMEN")
    if re.search(r"\b(res|rezerv|reserve|ii|b)\b", s):
        flags.add("RES")
    return frozenset(flags)


def _name_sim(a, b):
    if not a or not b:
        return 0.0
    if a == b:
        return 1.0
    return SequenceMatcher(None, a, b).ratio()


def _pair_sim(match_str, home, away):
    parts = re.split(r"\s+[-–]\s+", str(match_str), maxsplit=1)
    if len(parts) != 2:
        return 0.0
    sh = _name_sim(_norm_team(parts[0]), _norm_team(home))
    sa = _name_sim(_norm_team(parts[1]), _norm_team(away))
    return (sh + sa) / 2.0


def match_nesine_event(code, match_str, json_date_str, by_code, all_events):
    try:
        j_dt = datetime.strptime(json_date_str, "%Y-%m-%d").date()
    except Exception:
        j_dt = None

    if code and code in by_code:
        cand = by_code[code]
        if _pair_sim(match_str, cand["home"], cand["away"]) >= 0.35:
            return cand

    parts = re.split(r"\s+[-–]\s+", str(match_str), maxsplit=1)
    if len(parts) != 2:
        return None

    jh_raw, ja_raw = parts[0].strip(), parts[1].strip()
    jh_n, ja_n = _norm_team(jh_raw), _norm_team(ja_raw)
    jh_f, ja_f = _team_flags(jh_raw), _team_flags(ja_raw)

    best, best_score = None, 0.0
    for ev in all_events:
        if ev["flags_h"] != jh_f or ev["flags_a"] != ja_f:
            continue
        day_bonus = 0.0
        if j_dt and ev.get("ko_dt"):
            diff_days = abs((ev["ko_dt"].date() - j_dt).days)
            if diff_days > 1:
                continue
            if diff_days == 0:
                day_bonus = 0.04
        sh = _name_sim(jh_n, ev["home_n"])
        sa = _name_sim(ja_n, ev["away_n"])
        if sh < 0.50 or sa < 0.50:
            continue
        score = ((sh + sa) / 2.0) + day_bonus
        if score > best_score:
            best_score = score
            best = ev

    return best if best_score >= 0.62 else None


# ── TELEGRAM GÖNDERİM ─────────────────────────────────────────────────────────
def send_telegram_html(text):
    if not TELEGRAM_BOT_TOKEN or not TELEGRAM_CHAT_ID:
        print("⚠️ TELEGRAM_BOT_TOKEN veya TELEGRAM_CHAT_ID eksik; mesaj sadece loga yazılıyor:\n")
        print(text)
        return
    api_url = f"https://api.telegram.org/bot{TELEGRAM_BOT_TOKEN}/sendMessage"
    chunks, cur = [], ""
    for line in text.split("\n"):
        if len(cur) + len(line) + 1 > 3900:
            chunks.append(cur)
            cur = line
        else:
            cur = f"{cur}\n{line}" if cur else line
    if cur:
        chunks.append(cur)
    for idx, part in enumerate(chunks):
        resp = requests.post(
            api_url,
            json={
                "chat_id": TELEGRAM_CHAT_ID,
                "text": part,
                "parse_mode": "HTML",
                "disable_web_page_preview": True,
            },
            timeout=20,
        )
        if resp.status_code != 200:
            raise RuntimeError(f"Telegram hata ({resp.status_code}, parça {idx + 1}): {resp.text[:300]}")
        time.sleep(0.5)


# ── NESİNE ANLIK BÜLTEN ÇEKİMİ ────────────────────────────────────────────────
def _resolve_target_date(tarih_str):
    t = str(tarih_str or "").strip().upper()
    now_tr = datetime.now(TR_TZ)
    if t in ("TUMU", "ALL", ""):
        return None
    if t == "BUGUN":
        return now_tr.date()
    if t == "YARIN":
        return (now_tr + timedelta(days=1)).date()
    return datetime.strptime(t, "%Y-%m-%d").date()


def fetch_nesine_bulletin(filter_date="BUGUN"):
    """Nesine futbol bültenini çeker; MS oranları eksik olan fikstürleri de korur."""
    url = "https://cdnbulten.nesine.com/api/bulten/getprebultenfull"
    headers = {
        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36",
        "Accept": "application/json, text/plain, */*",
        "Referer": "https://www.nesine.com/iddaa/futbol",
        "Cache-Control": "no-cache",
    }
    by_code, all_events = {}, []
    target_date = _resolve_target_date(filter_date)

    try:
        resp = SESSION.get(url, headers=headers, params={"t": int(time.time())}, timeout=25)
        if resp.status_code != 200:
            print(f"⚠️ Nesine API HTTP {resp.status_code} döndü.")
            return by_code, all_events
        payload = resp.json()
        ea = payload.get("sg", {}).get("EA", [])
        if not isinstance(ea, list):
            raise ValueError("Nesine yanıtındaki sg.EA alanı liste değil.")
    except Exception as e:
        print(f"⚠️ Nesine API bağlantı/JSON hatası: {e}")
        return by_code, all_events

    football_count = 0
    for ev in ea:
        if _as_int(ev.get("TYPE"), -1) != 1:
            continue
        football_count += 1

        home = str(ev.get("HN", "")).strip()
        away = str(ev.get("AN", "")).strip()
        if not home or not away:
            continue

        code = str(ev.get("C", "")).strip()
        esd = _as_int(ev.get("ESD", 0), 0)
        ko_dt = datetime.fromtimestamp(esd / 1000.0, tz=TR_TZ) if esd > 0 else None
        if target_date and (not ko_dt or ko_dt.date() != target_date):
            continue

        ms1 = msx = ms2 = None
        a25 = u25 = None
        kgv = kgy = None
        iy1 = iyx = iy2 = None
        odds9 = None

        for market in ev.get("MA", []) or []:
            mtid = _as_int(market.get("MTID"), -1)
            mst = _as_int(market.get("MST"), -1)
            oca = market.get("OCA", []) or []
            if not oca:
                continue

            try:
                oc = sorted(oca, key=lambda x: _as_int(x.get("N"), 0))
                by_n = {
                    _as_int(x.get("N"), 0): parse_odd(x.get("O"))
                    for x in oc
                }
            except Exception:
                continue

            if mtid == 1 and len(oc) == 3 and ms1 is None:
                v1, vx, v2 = by_n.get(1), by_n.get(2), by_n.get(3)
                if v1 and vx and v2:
                    ms1, msx, ms2 = v1, vx, v2

            elif (mtid == MTID_25 or (MTID_25 == 12 and mst == 101)) and len(oc) == 2 and a25 is None:
                sov_raw = market.get("SOV")
                if sov_raw is None or sov_raw == "":
                    sov_raw = oc[0].get("SOV")
                sov = parse_float_or_none(sov_raw)
                if sov is not None and abs(sov - 2.5) < 1e-6:
                    v1, v2 = by_n.get(1), by_n.get(2)
                    if v1 and v2:
                        a25, u25 = (v2, v1) if ALT_UST_TERS else (v1, v2)

            elif MTID_KG and (mtid == MTID_KG or (MTID_KG == 38 and mst == 89)) and len(oc) == 2 and kgv is None:
                v1, v2 = by_n.get(1), by_n.get(2)
                if v1 and v2:
                    kgv, kgy = v1, v2

            elif MTID_IY and (mtid == MTID_IY or (MTID_IY == 7 and mst == 88)) and len(oc) == 3 and iy1 is None:
                v1, vx, v2 = by_n.get(1), by_n.get(2), by_n.get(3)
                if v1 and vx and v2:
                    iy1, iyx, iy2 = v1, vx, v2

            elif (mtid == 5 or (mst == 90 and len(oc) == 9)) and len(oc) == 9 and odds9 is None:
                # Dokuz İY/MS seçeneği N=1..9 sırasına göre eşlenmeli;
                # yalnızca sıralanmış dokuz eleman olması yeterli değildir.
                by_n9 = {
                    _as_int(x.get("N"), 0): parse_odd(x.get("O"))
                    for x in oc
                }
                vals = [by_n9.get(i) for i in range(1, 10)]
                if all(v is not None for v in vals):
                    odds9 = vals

        rec = {
            "code": code,
            "home": home,
            "away": away,
            "title": f"{home} - {away}",
            "home_n": _norm_team(home),
            "away_n": _norm_team(away),
            "flags_h": _team_flags(home),
            "flags_a": _team_flags(away),
            "date": ko_dt.strftime("%Y-%m-%d") if ko_dt else "",
            "time": ko_dt.strftime("%H:%M") if ko_dt else "",
            "ko_dt": ko_dt,
            "lig": "",
            "odds": {
                "ms1": ms1, "msx": msx, "ms2": ms2,
                "a25": a25, "u25": u25,
                "kgv": kgv, "kgy": kgy,
                "iy1": iy1, "iyx": iyx, "iy2": iy2,
            },
            "odds9": odds9,
            "ms_ready": bool(ms1 and msx and ms2),
        }

        if code:
            by_code[code] = rec
        all_events.append(rec)

    ready = sum(1 for e in all_events if e.get("ms_ready"))
    odds9_ready = sum(1 for e in all_events if isinstance(e.get("odds9"), list) and len(e["odds9"]) == 9)
    print(
        f"📡 Nesine API: futbol etkinliği {football_count} | "
        f"tarih filtresine uyan fikstür {len(all_events)} | "
        f"MS oranı tam {ready} | MS oranı eksik {len(all_events) - ready} | "
        f"9'lu İY/MS oranı tam {odds9_ready}"
    )
    return by_code, all_events


# ── GITHUB ARŞİV & GÜNLÜK BÜLTEN ──────────────────────────────────────────────
# GitHub API kotası ortak Actions IP'lerinde kolayca dolabildiğinden,
# herkese açık arşiv dosyalarında önce REST API kullanmıyoruz.
GITHUB_TOKEN = os.getenv("GITHUB_TOKEN", "").strip()


def github_get_text(path):
    """Public repo dosyasını rate-limit'e takılmadan kaynak/CDN üzerinden okur.

    Öncelik: raw.githubusercontent.com -> jsDelivr -> raw.githack.
    GitHub REST API yalnızca GITHUB_TOKEN tanımlıysa son çare olarak kullanılır.
    """
    clean_path = str(path or "").lstrip("/").replace("\\", "/")
    if not clean_path or ".." in clean_path.split("/"):
        raise ValueError(f"Geçersiz GitHub dosya yolu: {path!r}")

    headers = {
        "User-Agent": "Mozilla/5.0 (compatible; OranAnalizScanner/1.0)",
        "Cache-Control": "no-cache",
        "Pragma": "no-cache",
    }
    encoded_path = "/".join(requests.utils.quote(part, safe="") for part in clean_path.split("/"))
    encoded_repo = GITHUB_REPO.strip("/")
    encoded_branch = requests.utils.quote(GITHUB_BRANCH, safe="")

    public_accept = {**headers, "Accept": "text/plain, */*"}
    urls = [
        (
            "GitHub Raw",
            f"https://raw.githubusercontent.com/{encoded_repo}/{encoded_branch}/{encoded_path}",
            public_accept,
        ),
        (
            "GitHub Pages",
            f"https://strouch.github.io/Oran-analiz/{encoded_path}",
            public_accept,
        ),
        (
            "jsDelivr",
            f"https://cdn.jsdelivr.net/gh/{encoded_repo}@{encoded_branch}/{encoded_path}",
            public_accept,
        ),
        (
            "jsDelivr Fastly",
            f"https://fastly.jsdelivr.net/gh/{encoded_repo}@{encoded_branch}/{encoded_path}",
            public_accept,
        ),
        (
            "raw.githack",
            f"https://raw.githack.com/{encoded_repo}/{encoded_branch}/{encoded_path}",
            public_accept,
        ),
    ]

    failures = []
    for source_name, url, req_headers in urls:
        try:
            response = SESSION.get(url, headers=req_headers, timeout=35)
            if response.ok:
                body = response.text
                # Bazı proxy/CDN hataları 200 ile HTML hata sayfası döndürebilir.
                head = body.lstrip()[:300].lower()
                content_type = str(response.headers.get("Content-Type", "")).lower()
                if "text/html" in content_type or head.startswith(("<!doctype html", "<html")):
                    failures.append(f"{source_name}: HTML hata/içerik sayfası döndü")
                    continue
                print(f"📥 GitHub dosyası {source_name} üzerinden alındı: {clean_path}")
                return body
            failures.append(f"{source_name}: HTTP {response.status_code}")
        except requests.RequestException as exc:
            failures.append(f"{source_name}: {type(exc).__name__}: {exc}")

    # REST API'yi anonim kullanmak Actions ortak IP kotasını tüketebilir.
    # Yalnızca kullanıcı açıkça token tanımladıysa API fallback'e izin ver.
    if GITHUB_TOKEN:
        api_url = f"https://api.github.com/repos/{encoded_repo}/contents/{encoded_path}"
        try:
            response = SESSION.get(
                api_url,
                params={"ref": GITHUB_BRANCH},
                headers={
                    **headers,
                    "Accept": "application/vnd.github.raw+json",
                    "Authorization": f"Bearer {GITHUB_TOKEN}",
                },
                timeout=35,
            )
            if response.ok:
                return response.text
            failures.append(f"GitHub API (token): HTTP {response.status_code} {response.text[:180]}")
        except requests.RequestException as exc:
            failures.append(f"GitHub API (token): {type(exc).__name__}: {exc}")

    details = " | ".join(failures)
    raise RuntimeError(
        f"GitHub public dosyası indirilemedi: {clean_path}. "
        f"REST API anonim çağrısı devre dışı (rate-limit koruması). "
        f"Denemeler: {details}"
    )


# Açılış arşivi — önceki TR günleri, tüm oranlarda sabit ±%5.
from pathlib import Path
from functools import lru_cache

OPEN_FIELDS = [(market, side) for market, sides in (
    ("MS", ("1","X","2")), ("2,5", ("Alt","Üst")),
    ("KG", ("Var","Yok")), ("İY", ("1","X","2"))) for side in sides]


def opening_record(mx, day):
    code = str(mx.get("kod") or "").strip()
    if not code.isdigit() or not mx.get("ev") or not mx.get("dep"):
        return None
    lookup = {(p.get("pazar"), s.get("ad")): parse_odd(s.get("ilk"))
              for p in (mx.get("ek") or {}).get("oranlar") or []
              for s in p.get("secenek") or []}
    odds = [lookup.get(key) for key in OPEN_FIELDS]
    rec = dict(day=day, time=mx.get("saat") or "", code=code, home=mx["ev"],
               away=mx["dep"], league=mx.get("lig") or "", odds=odds)
    score = mx.get("mds") or {}
    if score.get("d") == "post":
        parts = [str(score.get(f) or "").strip() for f in ("iy", "s")]
        if all(re.fullmatch(r"\d+-\d+", s) for s in parts):
            ht, ft = (list(map(int,s.split("-"))) for s in parts)
            if all(a <= b for a,b in zip(ht,ft)):
                rec.update(ht=parts[0], ft=parts[1])
    return rec


def ko_snapshot():
    """Tek ZIP isteği. Yalnızca gerekli JSON üyeleri bellekte okunur."""
    import io
    import zipfile
    url = "https://codeload.github.com/{}/zip/refs/heads/{}".format(
        GITHUB_REPO.strip("/"), requests.utils.quote(GITHUB_BRANCH, safe="/"))
    buf = io.BytesIO()
    with SESSION.get(url, timeout=(5, 25), stream=True) as resp:
        resp.raise_for_status()
        for block in resp.iter_content(262144):
            if buf.tell()+len(block)>64*1024*1024:
                raise ValueError("ZIP boyut sınırı aşıldı")
            buf.write(block)
    return zipfile.ZipFile(buf)


def ko_odds(doc):
    # Aynı indislerdeki io (ilk) değerlerini al. Sıfırları o (son) ile doldurma.
    markets = doc.get("o") or []
    first = doc.get("io") or []
    if len(markets)!=len(first):
        return [None]*10
    values={}
    for r,price in zip(markets,first):
        if len(r)<3 or str(r[0]) not in ("1","12","38","7"):
            continue
        code=int(r[0])
        if code==12 and str(r[1]).replace(",",".") not in ("2.5","2.50"):
            continue
        if code!=12 and str(r[1]) not in ("0.0","0",""):
            continue
        values[code,str(r[2])]=parse_odd(price)
    return [values.get((market,str(i))) for market,n in ((1,3),(12,2),(38,2),(7,3))
            for i in range(1,n+1)]


def add_ko(now, events, db, dirty):
    # Açılış arşivini güncel bülten günlerinde saatte bir genişlet.
    days={e["date"] for e in events if e.get("date")} | {now.date().isoformat()}
    hour=now.strftime("%Y-%m-%dT%H")
    checked={r["day"] for r in db.values() if r.get("ko_hour")==hour}
    days-=checked
    if not days:
        return
    counts=[0,0,0]
    with ko_snapshot() as z:
        index=next(f for f in z.namelist() if f.endswith("/veri/ko/liste.json"))
        def read(name):
            info=z.getinfo(index[:-10]+name)
            if info.file_size>4000000:
                raise ValueError("KO JSON çok büyük")
            return json.loads(z.read(info))
        for row in read("liste.json")["m"]:
            try:
                code=str(row[0])
                ko=datetime.fromtimestamp(float(row[1])/1000,tz=TR_TZ)
                day=ko.date().isoformat()
                if day not in days or not code.isdigit():
                    continue
                old=db.get(code)
                if old and (old["day"]!=day or all(old["odds"])):
                    continue
                doc=read(code+".json")
                if str(doc.get("k"))!=code:
                    continue
                v=ko_odds(doc)
                if old:
                    v=[a or b for a,b in zip(old["odds"],v)]
                if not any(v):
                    continue
                rec=old or dict(code=code,day=day,time=ko.strftime("%H:%M"),
                                home=row[2],away=row[3],league=row[4],source="Strouch KO")
                db[code]={**rec,"odds":v,"ko_hour":hour}
                dirty.add(day[:7])
                counts[0]+=int(all(v[:5]))
                counts[1]+=int(all(v[:5]+v[7:]))
                counts[2]+=int(all(v))
            except (ValueError,TypeError,KeyError,IndexError,OverflowError):
                continue
    print(f"KO taraması • P5 {counts[0]} • P8 {counts[1]} • tam {counts[2]}")


def opening_sync(now, events):
    root = Path(os.environ.get("ACILIS_DIR", "data/acilis"))
    root.mkdir(parents=True, exist_ok=True)
    db, dirty = {}, set()
    for f in root.glob("????-??.json"):
        month = json.loads(f.read_text(encoding="utf-8"))
        if not isinstance(month,dict) or any(k!=r["code"] or r["day"][:7]!=f.stem
                                             for k,r in month.items()):
            raise ValueError(f"Arşiv biçimi bozuk: {f}")
        db.update(month)
    for rec in opening_seed():
        if rec["code"] not in db:
            db[rec["code"]] = rec
            dirty.add(rec["day"][:7])
    today = now.date().isoformat()
    days = {today, (now.date()-timedelta(days=1)).isoformat()}
    days.update(e["date"] for e in events if e.get("date"))
    try:
        listed = set(github_get_json("veri/gunler.json")["gunler"])
        days.update(x for x in listed if x>=today)
        days.update(r["day"] for r in db.values() if "ft" not in r and r["day"] in listed)
        # Geçmişte kaçırılan günleri de tamamla.
        seen = {r["day"] for r in db.values()}
        days.update(x for x in listed if x not in seen)
    except Exception as exc:
        print("Açılış tarih listesi alınamadı:",exc)
        days.update(r["day"] for r in db.values() if "ft" not in r and
                    r["day"] >= (now.date()-timedelta(days=7)).isoformat())
    for day in sorted(days,reverse=True):
        if not re.fullmatch(r"\d{4}-\d{2}-\d{2}", day):
            continue
        try:
            data = github_get_json(f"veri/{day}.json")
            if data.get("gun") != day:
                raise ValueError("Tarih uyuşmuyor")
            for mx in data["maclar"]:
                rec = opening_record(mx, day)
                if not rec:
                    continue
                key = rec["code"]
                old = db.get(key)
                if not old and not any(rec["odds"]):
                    continue
                if old:
                    if old["day"] != day or (old["home"],old["away"]) != (rec["home"],rec["away"]):
                        continue
                    filled = [a or b for a,b in zip(old["odds"],rec["odds"])]
                    rec = {**old, "odds":filled, **{k:rec[k] for k in ("ht","ft") if k in rec}}
                    if not old.get("time") and mx.get("saat"):
                        rec["time"] = mx["saat"]
                if old != rec:
                    db[key] = rec
                    dirty.add(day[:7])
        except Exception as exc:
            print(f"Açılış {day} alınamadı, arşiv korunuyor: {exc}")
    try:
        add_ko(now, events, db, dirty)
    except Exception as exc:
        print("KO yedeği alınamadı, günlük dosya ve kayıtlı verilerle devam:",exc)
    for month in sorted(dirty):
        dest = root / (month+".json")
        tmp = dest.with_suffix(".tmp")
        rows = {k:r for k,r in db.items() if r["day"][:7]==month}
        tmp.write_text(json.dumps(rows,ensure_ascii=False,sort_keys=True,indent=1)+"\n",encoding="utf-8")
        tmp.replace(dest)
    print(f"Açılış • {len(db)} kayıt • {sum('ft' in x for x in db.values())} sonuçlu")
    return db


def opening_target(ev, db):
    day = ev.get("date")
    direct = db.get(str(ev.get("code","")))
    if direct and direct["day"]==day:
        return direct
    # Kod yoksa yalnızca aynı tarih ve iki takımın tekil tam eşleşmesi.
    candidates = [x for x in db.values() if x["day"]==day and all(
        _norm_team(ev.get(k)) and _norm_team(ev[k])==_norm_team(x[k])
        and _team_flags(ev[k])==_team_flags(x[k]) for k in ("home","away"))]
    return candidates[0] if len(candidates)==1 else None


def opening_mirror(v):
    return [v[i] for i in (2,1,0,3,4,5,6,9,8,7)] if v[0]>v[2] else v


def opening_side(score):
    a,b = map(int,score.split("-"))
    return "1" if a>b else "2" if a<b else "X"


def opening_models(target, history):
    if not target:
        return None
    v = target["odds"]
    ready=[all(v[:5]),all(v[:5]+v[7:]),all(v),all(v)]
    vm = opening_mirror(v) if ready[2] else None
    pools = [[],[],[],[]]
    def close(a,b):
        return bool(a and b and abs(a/b-1) <= .0500000001)
    for x in history:  # newest first
        if not ready[0]:
            break
        if x["day"]>=target["day"] or x["code"]==target["code"]:
            continue
        u = x["odds"]
        if not close(u[1],v[1]) or not close(u[3],v[3]) or not close(u[4],v[4]):
            continue
        p5 = close(u[0],v[0]) and close(u[2],v[2])
        p8 = p5 and all(close(u[i],v[i]) for i in (7,8,9))
        p10 = p8 and close(u[5],v[5]) and close(u[6],v[6])
        mirrored = ready[2] and (u[0]>u[2]) != (v[0]>v[2])
        mirror_hit = all(close(a,b) for a,b in zip(opening_mirror(u),vm)) if mirrored else p10
        if not (p5 or mirror_hit):
            continue
        raw = opening_side(x["ht"])+"/"+opening_side(x["ft"])
        for i,hit in enumerate((p5,p8,p10,mirror_hit)):
            if hit:
                how = raw.translate(str.maketrans("12","21")) if i==3 and mirrored else raw
                pools[i].append([x["day"],x["time"],x["home"],x["away"],x["ht"],x["ft"],raw,how,x["code"]])
    stats=[]
    for i,rows in enumerate(pools):
        results=[r[7] for r in rows]
        counts=[results.count(side) for side in ("2/1","1/2")]
        distances=[results.index(side) if side in results else None for side in ("2/1","1/2")]
        stats.append(dict(ready=ready[i],n=len(rows),counts=counts,d=distances,rows=rows,
                          ok=len(rows)>=(5 if i<2 else 1) and sum(counts)>0))
    return dict(odds=v,stats=stats,both=(stats[1]["ok"] and stats[3]["ok"]) if ready[3] else None)


@lru_cache(maxsize=48)
def github_get_json(path):
    return json.loads(github_get_text(path))


def load_archive():
    """Arşivi eksiksiz yükler: D=veri_2..9, IM=veri_15, SKR=veri_16."""
    print("Arşiv indiriliyor (arsiv/veri_2.js .. veri_9.js)...")

    t1 = github_get_text("arsiv/veri_1.js")
    m_meta = re.search(r"const\s+META\s*=\s*(\{.*?\});", t1, re.S)
    meta = json.loads(m_meta.group(1)) if m_meta else {}

    D = []
    for i in range(2, 10):  # veri_9.js de dahil; önceki kod burada 2.640 maçı atlıyordu.
        txt = github_get_text(f"arsiv/veri_{i}.js").strip()
        m = re.search(r"D\.push\((.*)\);\s*$", txt, re.S)
        if not m:
            raise ValueError(f"arsiv/veri_{i}.js formatı okunamadı.")
        D.extend(json.loads("[" + m.group(1) + "]"))

    expected = _as_int(meta.get("n"), 0)
    if expected and len(D) != expected:
        raise ValueError(
            f"ARŞİV EKSİK: META {expected:,} maç bekliyor, "
            f"yalnızca {len(D):,} maç yüklendi. Analiz durduruldu."
        )

    # İY/MS pazar oranları veri_15.js içindeki IM nesnesinde.
    IM = {}
    try:
        t15 = github_get_text("arsiv/veri_15.js")
        m_im = re.search(r"const\s+IM\s*=\s*(\{.*?\});", t15, re.S)
        if m_im:
            IM = json.loads(m_im.group(1))
    except Exception as e:
        print(f"⚠️ İY/MS oranları (veri_15.js) yüklenemedi: {e}")

    # Skor oranı geçmişi veri_16.js içindeki SKR dizisinde.
    SKR = {}
    try:
        t16 = github_get_text("arsiv/veri_16.js")
        m_skr = re.search(r"const\s+SKR\s*=\s*(\[.*\]);", t16, re.S)
        if m_skr:
            SKR = {int(row[0]): row[1:] for row in json.loads(m_skr.group(1))}
    except Exception as e:
        print(f"⚠️ Skor oranları (veri_16.js) yüklenemedi: {e}")

    kapanis = []
    for i, row in enumerate(D):
        base = list(row) + [0] * max(0, 15 - len(row))
        im_ext = IM.get(str(i), [0] * 11)
        kapanis.append((base + im_ext, SKR.get(i)))

    iyms9_count = sum(
        1 for row, _ in kapanis
        if len(row) >= IYMS_ARCHIVE_START + 9
        and all(1.0 < float(row[j]) < 100.0 for j in range(IYMS_ARCHIVE_START, IYMS_ARCHIVE_START + 9))
    )
    print(
        f"✅ Arşiv hazır: {len(kapanis):,} maç "
        f"({meta.get('ilk', '?')} – {meta.get('son', '?')}) | "
        f"İY/MS ek kayıtları: {len(IM):,} | 9'lu İY/MS oranı tam maç: {iyms9_count:,} | "
        f"Skor oranı kayıtları: {len(SKR):,}."
    )
    return meta, kapanis


def _parse_github_ko_dt(date_str, time_str):
    try:
        return datetime.strptime(f"{date_str} {time_str}", "%Y-%m-%d %H:%M").replace(tzinfo=TR_TZ)
    except Exception:
        return None


def load_github_bulletin_events(filter_date="BUGUN"):
    gunler_obj = github_get_json("veri/gunler.json")
    gunler = gunler_obj.get("gunler", [])
    bugun = gunler_obj.get("bugun") or (gunler[-1] if gunler else "")
    t = str(filter_date or "").strip().upper()
    if t in ("BUGUN", "TUMU", "ALL", ""):
        secili = bugun
    elif t == "YARIN":
        if bugun in gunler and gunler.index(bugun) + 1 < len(gunler):
            secili = gunler[gunler.index(bugun) + 1]
        else:
            secili = (datetime.strptime(bugun, "%Y-%m-%d") + timedelta(days=1)).strftime("%Y-%m-%d")
    else:
        secili = str(filter_date).strip()

    data = github_get_json(f"veri/{secili}.json")
    events = []
    for mx in data.get("maclar", []):
        od = {}
        for p in (mx.get("ek") or {}).get("oranlar", []):
            pz = p.get("pazar")
            cz = str(p.get("cizgi") or "")
            for s in p.get("secenek", []):
                val = parse_odd(s.get("son"))
                if val:
                    od[(pz, cz, s.get("ad"))] = val

        ms1, msx, ms2 = od.get(("MS", "", "1")), od.get(("MS", "", "X")), od.get(("MS", "", "2"))
        home = mx.get("ev", "")
        away = mx.get("dep", "")
        saat = mx.get("saat", "")
        events.append({
            "code": str(mx.get("kod", "")).strip(),
            "home": home,
            "away": away,
            "title": f"{home} - {away}",
            "home_n": _norm_team(home),
            "away_n": _norm_team(away),
            "flags_h": _team_flags(home),
            "flags_a": _team_flags(away),
            "date": secili,
            "time": saat,
            "ko_dt": _parse_github_ko_dt(secili, saat),
            "lig": mx.get("lig", ""),
            "odds": {
                "ms1": ms1, "msx": msx, "ms2": ms2,
                "a25": od.get(("2,5", "", "Alt")),
                "u25": od.get(("2,5", "", "Üst")),
                "kgv": od.get(("KG", "", "Var")),
                "kgy": od.get(("KG", "", "Yok")),
                "iy1": od.get(("İY", "", "1")),
                "iyx": od.get(("İY", "", "X")),
                "iy2": od.get(("İY", "", "2")),
            },
            "odds9": None,
            "ms_ready": bool(ms1 and msx and ms2),
            "kaynak": "GitHub",
            "son_gorulme": "JSON son",
        })
    return secili, events


def enrich_leagues_from_github(by_code, all_events):
    dates = sorted({e["date"] for e in all_events if e["date"]})
    if not dates:
        return
    gunler = set(github_get_json("veri/gunler.json").get("gunler", []))
    matched_cnt = 0
    for d_str in dates:
        if gunler and d_str not in gunler:
            continue
        try:
            data = github_get_json(f"veri/{d_str}.json")
        except Exception:
            continue
        for mx in data.get("maclar", []):
            ev = match_nesine_event(
                str(mx.get("kod", "")).strip(),
                f"{mx.get('ev', '')} - {mx.get('dep', '')}",
                d_str,
                by_code,
                all_events,
            )
            if ev and mx.get("lig"):
                ev["lig"] = mx.get("lig")
                matched_cnt += 1
    print(f"GitHub lig eşlemesi: {matched_cnt} maçına lig adı eklendi.")


# ── STATE.JSON ÖNBELLEK & TEKRAR ENGELLEME ────────────────────────────────────
def _event_to_dict(ev):
    d = {k: v for k, v in ev.items() if k not in ("ko_dt", "flags_h", "flags_a", "durum")}
    d["ko_iso"] = ev["ko_dt"].isoformat() if ev.get("ko_dt") else ""
    d["flags_h"] = sorted(ev.get("flags_h", ()))
    d["flags_a"] = sorted(ev.get("flags_a", ()))
    return d


def _dict_to_event(d):
    ev = {k: v for k, v in d.items() if k not in ("ko_iso", "flags_h", "flags_a", "durum")}
    ko_iso = d.get("ko_iso", "")
    if ko_iso:
        dt = datetime.fromisoformat(ko_iso)
        ev["ko_dt"] = dt.astimezone(TR_TZ) if dt.tzinfo else dt.replace(tzinfo=TR_TZ)
    else:
        ev["ko_dt"] = None
    ev["flags_h"] = frozenset(d.get("flags_h", ()))
    ev["flags_a"] = frozenset(d.get("flags_a", ()))
    if not ev.get("home_n"):
        ev["home_n"] = _norm_team(ev.get("home", ""))
    if not ev.get("away_n"):
        ev["away_n"] = _norm_team(ev.get("away", ""))
    ev.setdefault("odds", {})
    ev["ms_ready"] = bool(
        ev["odds"].get("ms1") and ev["odds"].get("msx") and ev["odds"].get("ms2")
    )
    return ev


def load_state():
    if not os.path.exists(STATE_FILE):
        return {"cache": {}, "sent": {}, "last_run": ""}
    try:
        with open(STATE_FILE, "r", encoding="utf-8") as f:
            raw = json.load(f)
        if not isinstance(raw, dict):
            return {"cache": {}, "sent": {}, "last_run": ""}
        cache = raw.get("cache") if isinstance(raw.get("cache"), dict) else {}
        sent = raw.get("sent") if isinstance(raw.get("sent"), dict) else {}
        return {"cache": cache, "sent": sent, "last_run": str(raw.get("last_run", "")),
                "profile_catalog": raw.get("profile_catalog")}
    except Exception as e:
        print(f"⚠️ {STATE_FILE} okunamadı, sıfırdan oluşturulacak: {e}")
        return {"cache": {}, "sent": {}, "last_run": ""}


def save_state(state):
    tmp_path = STATE_FILE + ".tmp"
    with open(tmp_path, "w", encoding="utf-8") as f:
        json.dump(state, f, ensure_ascii=False, indent=2)
    os.replace(tmp_path, STATE_FILE)


def _match_status_label(ko_dt, now_tr):
    if not ko_dt:
        return "Bilinmiyor"
    diff_dk = int((now_tr - ko_dt).total_seconds() // 60)
    if diff_dk < 0:
        kalan = abs(diff_dk)
        return f"⏳ {kalan // 60}s {kalan % 60}dk sonra" if kalan >= 60 else f"⏳ {kalan} dk sonra"
    if diff_dk <= 47:
        return f"🔴 1Y (+{diff_dk} dk)"
    if diff_dk <= 65:
        return f"⏸️ İY? (+{diff_dk} dk)"
    if diff_dk <= 115:
        return f"🔴 2Y (+{diff_dk} dk)"
    return f"🏁 Bitti? (+{diff_dk} dk)"


def merge_with_state_cache(nesine_events, state, filter_date="BUGUN"):
    now_tr = datetime.now(TR_TZ)
    now_lbl = now_tr.strftime("%d.%m %H:%M")
    target_date = _resolve_target_date(filter_date)

    cache = {}
    for k, v in state.get("cache", {}).items():
        if isinstance(v, dict):
            try:
                cache[str(k)] = _dict_to_event(v)
            except Exception:
                continue

    for ev in nesine_events:
        key = str(ev.get("code") or f"{ev.get('date', '')}_{ev.get('title', '')}").strip()
        prev = cache.get(key)

        if prev is None:
            gh_items = [(k, v) for k, v in cache.items() if v.get("kaynak") == "GitHub"]
            if gh_items:
                gh_by_code = {str(v["code"]): v for _, v in gh_items if v.get("code")}
                gh_list = [v for _, v in gh_items]
                dup = match_nesine_event(
                    ev.get("code", ""), ev.get("title", ""), ev.get("date", ""), gh_by_code, gh_list
                )
                if dup is not None:
                    prev = dup
                    for old_key, old_event in gh_items:
                        if old_event is dup:
                            cache.pop(old_key, None)
                            break

        # Nesine'de o an bulunmayan alanlarda önceki geçerli oranları koru.
        if prev:
            old_odds = prev.get("odds") or {}
            new_odds = ev.setdefault("odds", {})

            for k in (
                "ms1", "msx", "ms2",
                "a25", "u25",
                "kgv", "kgy",
                "iy1", "iyx", "iy2",
            ):
                if new_odds.get(k) is None and old_odds.get(k) is not None:
                    new_odds[k] = old_odds[k]

            if not ev.get("odds9") and prev.get("odds9"):
                ev["odds9"] = prev["odds9"]

            if not ev.get("lig") and prev.get("lig"):
                ev["lig"] = prev["lig"]

        ev["ms_ready"] = bool(
            (ev.get("odds") or {}).get("ms1")
            and (ev.get("odds") or {}).get("msx")
            and (ev.get("odds") or {}).get("ms2")
        )
        ev["kaynak"] = "Nesine"
        ev["son_gorulme"] = now_lbl
        cache[key] = ev

    used_github_fallback = False
    if GITHUB_EKSIK_EKLE or (not nesine_events and GITHUB_YEDEK):
        if target_date:
            gh_dates = [target_date.strftime("%Y-%m-%d")]
        else:
            gh_dates = [now_tr.strftime("%Y-%m-%d")]
        if now_tr.hour < 4 and (not target_date or target_date == now_tr.date()):
            gh_dates.append((now_tr - timedelta(days=1)).strftime("%Y-%m-%d"))

        cache_by_code = {str(e["code"]): e for e in cache.values() if e.get("code")}
        cache_list = list(cache.values())
        eklenen = 0
        for d_str in sorted(set(gh_dates)):
            try:
                _, gh_events = load_github_bulletin_events(filter_date=d_str)
            except Exception as e:
                print(f"⚠️ GitHub günlük JSON ({d_str}) okunamadı: {e}")
                continue
            if not nesine_events and gh_events:
                used_github_fallback = True

            for gev in gh_events:
                gkey = str(gev.get("code") or f"{gev.get('date', '')}_{gev.get('title', '')}").strip()
                existing = cache.get(gkey) or match_nesine_event(
                    gkey, f"{gev.get('home', '')} - {gev.get('away', '')}", d_str, cache_by_code, cache_list
                )
                if existing is not None:
                    if not existing.get("lig") and gev.get("lig"):
                        existing["lig"] = gev["lig"]
                    continue
                cache[gkey] = gev
                if gev.get("code"):
                    cache_by_code[str(gev["code"])] = gev
                cache_list.append(gev)
                eklenen += 1

        if eklenen:
            print(f"GitHub eksik/yedek tamamlama: {eklenen} maç önbelleğe eklendi.")

    max_age = timedelta(hours=CACHE_SAKLAMA_SAAT)
    cache = {
        k: v for k, v in cache.items()
        if v.get("ko_dt") is None or (now_tr - v["ko_dt"]) <= max_age
    }
    state["cache"] = {k: _event_to_dict(v) for k, v in cache.items()}

    merged = []
    for ev in cache.values():
        ko = ev.get("ko_dt")
        diff_dk = int((now_tr - ko).total_seconds() // 60) if ko else -1
        if target_date:
            tarih_uyumlu = bool(ko and ko.date() == target_date)
            pencere_ici_dun = bool(ko and 0 <= diff_dk <= GECMIS_GOSTER_DK and target_date == now_tr.date())
            if not (tarih_uyumlu or pencere_ici_dun):
                continue
        if diff_dk > GECMIS_GOSTER_DK:
            continue
        ev_copy = dict(ev)
        ev_copy["durum"] = _match_status_label(ko, now_tr)
        ev_copy.setdefault("kaynak", "Nesine")
        ev_copy.setdefault("son_gorulme", "?")
        merged.append(ev_copy)

    merged.sort(key=lambda x: x["ko_dt"] if x.get("ko_dt") else datetime.max.replace(tzinfo=TR_TZ))
    by_code_merged = {str(e["code"]): e for e in merged if e.get("code")}
    ms_ready_count = sum(1 for e in merged if (e.get("odds") or {}).get("ms1") and (e.get("odds") or {}).get("msx") and (e.get("odds") or {}).get("ms2"))
    print(
        f"Önbellek hazır: Nesine anlık {len(nesine_events)} | "
        f"Toplam gösterilen {len(merged)} (son {GECMIS_GOSTER_DK} dk başlamışlar dahil) | "
        f"MS oranı tam {ms_ready_count}, eksik {len(merged) - ms_ready_count}"
    )
    return by_code_merged, merged, used_github_fallback


# ── ARŞİV KARŞILAŞTIRMA & RAPOR ───────────────────────────────────────────────
def filter_similar(pool, odds_dict, tol=0.04, lig=""):
    checks = []
    for idx, k in [
        (0, "ms1"), (1, "msx"), (2, "ms2"),
        (3, "u25"), (4, "a25"),
        (10, "kgv"), (11, "kgy"),
        (12, "iy1"), (13, "iyx"), (14, "iy2"),
    ]:
        v = odds_dict.get(k)
        if v is not None and 1.0 < float(v) < 100.0:
            checks.append((idx, float(v)))
    if not checks:
        return []

    lig_q = lig.strip().casefold()
    matched = []
    for r, skr in pool:
        if lig_q:
            parts = (r[9] or "").split("|")
            lg = parts[3].casefold() if len(parts) > 3 else ""
            if lig_q not in lg:
                continue
        if all(
            len(r) > idx and r[idx] > 1.0 and abs(r[idx] - v) <= v * tol
            for idx, v in checks
        ):
            matched.append((r, skr))
    return matched


def filter_similar_iyms(pool, odds9, tol=0.02, lig=""):
    """Dokuz İY/MS kapanış oranının tamamına göre benzer tarihsel maçları bulur.

    Arşiv düzeni: r[0:15] temel oran/skor alanları, r[15:24] İY/MS 1/1..2/2
    kapanış oranlarıdır. Dokuz oranın tümü geçerli olmalı; eksik alanla eşleşme
    yapılmaz.
    """
    if not isinstance(odds9, (list, tuple)) or len(odds9) != 9:
        return []

    live = []
    for value in odds9:
        try:
            value = float(value)
        except (TypeError, ValueError):
            return []
        if not (1.0 < value < 100.0):
            return []
        live.append(value)

    start = IYMS_ARCHIVE_START
    end = start + 9
    lig_q = str(lig or "").strip().casefold()
    matched = []

    for r, skr in pool:
        if not isinstance(r, (list, tuple)) or len(r) < end:
            continue

        if lig_q:
            parts = str(r[9] or "").split("|") if len(r) > 9 else []
            archive_lig = parts[3].casefold() if len(parts) > 3 else ""
            if lig_q not in archive_lig:
                continue

        archive_odds = []
        valid = True
        for i in range(start, end):
            try:
                value = float(r[i])
            except (TypeError, ValueError):
                valid = False
                break
            if not (1.0 < value < 100.0):
                valid = False
                break
            archive_odds.append(value)

        if not valid:
            continue

        if all(abs(old - current) <= current * tol for old, current in zip(archive_odds, live)):
            matched.append((r, skr))

    return matched


def format_iyms_comparison(matched):
    n, c21, c12, p21, p12 = calc_21_12(matched)
    combined_pct = (100.0 * (c21 + c12) / n) if n else 0.0
    text = f"{n} | {c21}/{c12} | %{combined_pct:.1f}" if n else "–"
    return text, n, c21, c12, p21, p12, combined_pct


def expected_goals_from_25(u=None, a=None):
    if not u and not a:
        return None
    if u and a:
        p = min(0.95, (1 / u) / (1 / u + 1 / a))
    elif u:
        p = min(0.95, (1 / u) / 1.227)
    else:
        p = min(0.95, 1 - (1 / a) / 1.227)
    lo, hi = 0.1, 8.0
    for _ in range(40):
        m = (lo + hi) / 2
        pu = 1 - math.exp(-m) * (1 + m + m * m / 2)
        if pu < p:
            lo = m
        else:
            hi = m
    return (lo + hi) / 2


def calc_21_12(matched):
    n = len(matched)
    c21 = sum(1 for r, _ in matched if r[5] < r[6] and r[7] > r[8])
    c12 = sum(1 for r, _ in matched if r[5] > r[6] and r[7] < r[8])
    p21 = (100.0 * c21 / n) if n else 0.0
    p12 = (100.0 * c12 / n) if n else 0.0
    return n, c21, c12, p21, p12


def _archive_date_label(row):
    """Arşiv satırındaki tarih etiketini döndürür (örn. 27.12 veya 2026-12-27)."""
    try:
        parts = str(row[9] or "").split("|", 1)
        return parts[0].strip() if parts else ""
    except (IndexError, TypeError):
        return ""


def _archive_iyms_result(row):
    """Arşiv skorlarından İY/MS sonucunu üretir; hesaplama calc_21_12 ile aynıdır."""
    if not isinstance(row, (list, tuple)) or len(row) < 9:
        return None
    try:
        iy_home, iy_away, ms_home, ms_away = (int(row[i]) for i in (5, 6, 7, 8))
    except (TypeError, ValueError):
        return None

    if iy_home == iy_away:
        first_half = "X"
    else:
        first_half = "1" if iy_home > iy_away else "2"

    if ms_home == ms_away:
        full_time = "X"
    else:
        full_time = "1" if ms_home > ms_away else "2"

    return f"{first_half}/{full_time}"


def calc_iyms_distances(matched):
    """Aynı benzer-maç havuzunda son 2/1 ve 1/2'den beri kaç kayıt geçtiğini bulur.

    load_archive() D kayıtlarını eski tarihten yeni tarihe doğru birleştirir.
    filter_similar() bu sırayı koruduğu için matched listesini tersten taramak,
    en yeni benzer maçı ilk sırada verir. Distance=0, en yeni benzer maçın
    ilgili sonuç olduğu anlamına gelir; Distance=4 ise son olaydan sonra dört
    benzer maç daha oynanmıştır.

    Arşiv satırlarında saat alanı bulunmadığından aynı gün içindeki sıralama,
    arşiv dosyasındaki orijinal satır sırasına dayanır.
    """
    distance_21 = None
    distance_12 = None
    last_21_date = ""
    last_12_date = ""
    newer_similar_matches = 0

    for row, _ in reversed(matched):
        outcome = _archive_iyms_result(row)
        if outcome == "2/1" and distance_21 is None:
            distance_21 = newer_similar_matches
            last_21_date = _archive_date_label(row)
        elif outcome == "1/2" and distance_12 is None:
            distance_12 = newer_similar_matches
            last_12_date = _archive_date_label(row)

        newer_similar_matches += 1
        if distance_21 is not None and distance_12 is not None:
            break

    return distance_21, distance_12, last_21_date, last_12_date


def _distance_display(value):
    return str(value) if value is not None else "–"


def _distance_detail(value, date_label):
    if value is None:
        return "arşivde bulunamadı"
    date_part = f", son kayıt: {date_label}" if date_label else ""
    return f"{value} benzer maç önce{date_part}"


def _comparison_with_distances(base_text, distance_21, distance_12):
    """README/Telegram gibi düz metin çıktıları için kompakt Distance eki."""
    if base_text in (None, "", "–"):
        return "–"
    return (
        f"{base_text} | D 2/1: {_distance_display(distance_21)}"
        f" | D 1/2: {_distance_display(distance_12)}"
    )


# ── İY/MS PROFİL MOTORU (araştırma, alarmdan bağımsız) ──────────────────────────
def _profile_odds9(values):
    try:
        if len(values) != 9:
            return None
        v = tuple(float(x) for x in values)
        return v if all(1.0 < x < 100.0 for x in v) else None
    except (TypeError, ValueError):
        return None


def _profile_deviation(odds, reference):
    # Merkez, tarihsel referans setidir; mevcut filter_similar_iyms değişmez.
    return max(abs(a - b) / b for a, b in zip(odds, reference))


def _archive_dated_rows(pool, meta):
    """DD.MM tarihlerini META başlangıç yılı ve kronolojik yıl geçişiyle çöz."""
    try:
        year = datetime.strptime(str(meta["ilk"]), "%Y-%m-%d").year
    except (KeyError, ValueError):
        return
    last_md = None
    for row, skr in pool:
        lbl = _archive_date_label(row)
        try:
            if re.fullmatch(r"\d{4}-\d{2}-\d{2}", lbl):
                dt = datetime.strptime(lbl, "%Y-%m-%d").date()
                year = dt.year
            else:
                day, month = map(int, lbl.split("."))
                md = (month, day)
                if last_md and last_md[0] == 12 and month == 1:
                    year += 1
                dt = datetime(year, month, day).date()
            last_md = (dt.month, dt.day)
        except (TypeError, ValueError):
            continue
        yield dt.isoformat(), row, skr


def _profile_stats(matched, minimum):
    n, a, b, p21, p12 = calc_21_12(matched)
    d21, d12, date21, date12 = calc_iyms_distances(matched)
    eligible = []
    if n >= minimum:
        if a >= PROFILE_MIN_HITS and p21 >= PROFILE_MIN_PCT:
            eligible.append("2/1")
        if b >= PROFILE_MIN_HITS and p12 >= PROFILE_MIN_PCT:
            eligible.append("1/2")
    return {
        "n": n, "c21": a, "c12": b, "p21": round(p21, 4), "p12": round(p12, 4),
        "pct": round(p21 + p12, 4), "d21": d21, "d12": d12,
        "date21": date21, "date12": date12, "directions": eligible,
    }


def build_profile_catalog(pool, meta, cutoff):
    """Sadece cutoff dahil eski sonuçlar; referans maçın kendi sonucu hariç.
    %4 ve %5 keşfi ayrı, arşiv sırası korunarak D hesaplanır.
    """
    records = []
    for dt, row, skr in _archive_dated_rows(pool, meta):
        if dt > cutoff:
            continue
        odds = _profile_odds9(row[IYMS_ARCHIVE_START:IYMS_ARCHIVE_START + 9])
        if odds:
            records.append((dt, row, skr, odds))
    if not records:
        return None
    # İlk oran ile adayları daralt; sonrasında 9 oranın tamamını kontrol et.
    order = sorted(range(len(records)), key=lambda i: records[i][3][0])
    first = [records[i][3][0] for i in order]
    refs = []
    seen = set()
    for i, (dt, row, skr, ref) in enumerate(records):
        # Aynı oran seti birden fazla tarihsel maçta olabilir. Her merkez için
        # tek referans seç (ilk kayıt); eşleşme sonuçları çift sayılmaz.
        if ref in seen:
            continue
        seen.add(ref)
        low = bisect_left(first, ref[0] * .95 - 1e-10)
        high = bisect_right(first, ref[0] * 1.05 + 1e-10)
        candidates = []
        for k in sorted(order[low:high]):
            if k == i:
                continue
            d = _profile_deviation(records[k][3], ref)
            if d <= .05 + 1e-12:
                candidates.append((d, records[k][1], records[k][2]))
        stats = {}
        for pct, minimum in ((2, PROFILE_MIN_N4), (3, PROFILE_MIN_N4),
                             (4, PROFILE_MIN_N4), (5, PROFILE_MIN_N5)):
            matched = [(r, s) for d, r, s in candidates if d <= pct / 100 + 1e-12]
            stats[str(pct)] = _profile_stats(matched, minimum)
        if not (stats["4"]["directions"] or stats["5"]["directions"]):
            continue
        parts = str(row[9]).split("|")
        label = " - ".join(parts[1:3]) if len(parts) >= 3 else str(row[9])
        # ID, arşiv satır indeksleri değişse de oran vektörü ile sabit kalır.
        pid = "P" + hashlib.sha256(json.dumps(ref, separators=(",", ":")).encode()).hexdigest()[:10]
        refs.append({"id": pid, "label": label, "date": dt, "odds": list(ref), "stats": stats})
    return {"cutoff": cutoff, "archive_n": len(records), "refs": refs}


def get_profile_catalog(state, pool, meta, now_tr):
    if not PROFILE_ENABLED:
        return None
    try:
        cutoff = datetime.strptime(PROFILE_CUTOFF, "%Y-%m-%d").date()
    except ValueError:
        print("⚠️ PROFILE_CUTOFF geçersiz, profil motoru kapalı.")
        return None
    # İlk versiyon bilinçli olarak sabit: yeni sonuçlar sessizce profili değiştirmez.
    if cutoff >= now_tr.date():
        print("⚠️ PROFILE_CUTOFF geçmiş bir gün olmalı, profil motoru kapalı.")
        return None
    signature = f"v1:{cutoff.isoformat()}:{PROFILE_MIN_N4}:{PROFILE_MIN_N5}:{PROFILE_MIN_HITS}:{PROFILE_MIN_PCT:g}"
    old = state.get("profile_catalog")
    if isinstance(old, dict) and old.get("signature") == signature and isinstance(old.get("refs"), list):
        print(f"🧬 Profil versiyonu korundu: {old.get('version')} | {len(old['refs'])} referans")
        return old
    if str(meta.get("son", "")) < cutoff.isoformat():
        print("⚠️ Profil kesim tarihi henüz arşivde yok, profil motoru kapalı.")
        return None
    cat = build_profile_catalog(pool, meta, cutoff.isoformat())
    if cat is None:
        print("⚠️ Profil motoru: geçerli 9'lu oran arşivi yok.")
        return None
    cat["signature"] = signature
    digest = hashlib.sha256(json.dumps(cat["refs"], ensure_ascii=False, sort_keys=True).encode()).hexdigest()[:12]
    cat["version"] = f"{signature}:{digest}"
    state["profile_catalog"] = cat
    print(f"🧬 Profil oluşturuldu: {cat['version']} | {cat['archive_n']} maç | {len(cat['refs'])} referans")
    return cat


def _retention(ms, au, full, iy4, iy2):
    """Her havuz (n, 2/1 adedi, 1/2 adedi). Payda sabit üç geçiştir."""
    votes = {}
    for label, parent, child in (
        ("MS → MS+AÜ", ms, au),
        ("MS+AÜ → Tam", au, full),
        ("İY/MS %4 → %2", iy4, iy2),
    ):
        n, a, b = parent
        m, x, y = child
        if not n or not m or not a or not b or m > n or x > a or y > b:
            vote = "–"
        else:
            # x/a ile y/b karşılaştırılır. Eşitlikte yön verilmez.
            diff = x*b - y*a
            vote = "2/1" if diff > 0 else "1/2" if diff < 0 else "nötr"
        votes[label] = vote
    c21 = list(votes.values()).count("2/1")
    c12 = list(votes.values()).count("1/2")
    count = max(c21, c12)
    direction = "2/1" if c21 > c12 else "1/2" if c12 > c21 else None
    if direction:
        text = f"{direction} · {count}/3"
    elif count:
        text = "Çelişkili · 1-1"
    else:
        text = "Nötr" if "nötr" in votes.values() else "–"
    return {"text": text, "direction": direction, "count": count, "votes": votes}


def _consensus_md(item):
    text = item.get(CONSENSUS_COL, "–")
    retention = (item.get("_retention") or {}).get("text", "–")
    return text if retention == "–" else f"{text}<br>Korunma {retention}"


def _consensus(pools):
    votes = {}
    for label, n, a, b in pools:
        votes[label] = ("eksik" if not n else "2/1" if a > b else "1/2" if b > a else "nötr")
    c21 = sum(x == "2/1" for x in votes.values())
    c12 = sum(x == "1/2" for x in votes.values())
    neutral = sum(x == "nötr" for x in votes.values())
    missing = sum(x == "eksik" for x in votes.values())
    top = max(c21, c12)
    direction = "2/1" if c21 > c12 else "1/2" if c12 > c21 else None
    if direction:
        text = f"{direction} · {top}/4"
        if min(c21, c12):
            text += f" · {min(c21,c12)} zıt"
        if neutral:
            text += f" · {neutral} nötr"
        if missing:
            text += f" · {missing} eksik"
    elif c21 or c12:
        text = f"Çelişkili · {c21}/{c12}"
    else:
        text = "–"
    return {"text": text, "direction": direction, "count": top,
            "c21": c21, "c12": c12, "neutral": neutral, "missing": missing,
            "unanimous": top == 4, "votes": votes}


def match_profiles(catalog, odds9, event_date):
    odds = _profile_odds9(odds9)
    out = {"status": "unavailable", "version": None, "tracks": {}, "matched": False,
           "matched4": False, "matched5": False, "text": "–"}
    if not odds:
        out["text"] = "9 oran eksik"
        return out
    if not catalog:
        out["text"] = "Profil arşivi hazır değil"
        return out
    if not event_date or event_date <= catalog["cutoff"]:
        out["text"] = "Profil kesim tarihinden önce"
        return out
    out.update(status="no_match", version=catalog["version"], text="Eşleşme yok")
    matched = []
    for ref in catalog["refs"]:
        d = _profile_deviation(odds, ref["odds"])
        if d <= .05 + 1e-12:
            band = next(p for p in (2, 3, 4, 5) if d <= p / 100 + 1e-12)
            matched.append((d, band, ref))
    for band in (4, 5):
        key = str(band)
        # Bu toleransta keşif koşulunu sağlayan referanslar, yalnız o kanala girer.
        found = [(d, narrow, ref) for d, narrow, ref in matched
                 if d <= band / 100 + 1e-12 and ref["stats"][key]["directions"]]
        if not found:
            continue
        found.sort(key=lambda a: (a[0], -a[2]["stats"][key]["n"], a[2]["id"]))
        d, narrow, best = found[0]
        dirs = {v for _, _, ref in found for v in ref["stats"][key]["directions"]}
        conflict = len(dirs) > 1
        direction = next(iter(dirs)) if not conflict else None
        out["tracks"][key] = {
            "profile_id": best["id"], "label": best["label"], "reference_date": best["date"],
            "reference_odds": best["odds"], "min_tolerance": narrow,
            "max_deviation_pct": round(d * 100, 4),
            "direction": direction, "conflict": conflict,
            "status": "conflict" if conflict else "match",
            "n_refs": len(found), "matches": [
                {"id": ref["id"], "directions": ref["stats"][key]["directions"],
                 "deviation_pct": round(dev * 100, 4)}
                for dev, _, ref in found],
            "stats": best["stats"],
        }
        out[f"matched{key}"] = True
    out["matched"] = out["matched4"] or out["matched5"]
    if out["matched"]:
        out["status"] = "match"
        if any(t["conflict"] for t in out["tracks"].values()):
            out["status"] = "conflict"
        dirs = {t["direction"] for t in out["tracks"].values() if t["direction"]}
        if len(dirs) > 1:
            out["status"] = "conflict"
        out["direction"] = next(iter(dirs)) if len(dirs) == 1 and out["status"] != "conflict" else None
    elif matched:
        # Merkeze yakın ama o banttaki keşif koşulu sağlanmıyor.
        out["status"] = "insufficient"
        out["text"] = "Bu bantta profil koşulu yok"
    lines = []
    for band, t in out["tracks"].items():
        st = t["stats"][band]
        direction = t["direction"] or "Çelişkili/iki yönlü"
        lines.append(f"P%{band} {direction} · {t['profile_id']} · ±%{t['min_tolerance']} · "
                     f"{st['n']} | {st['c21']}/{st['c12']} | %{st['pct']:.1f} | "
                     f"D 2/1: {_distance_display(st['d21'])} | D 1/2: {_distance_display(st['d12'])}")
    if lines:
        out["text"] = " ; ".join(lines) + (" · Çelişki" if out["status"] == "conflict" else "")
    return out


def profile5_di(profile, odds9):
    """Aynı P%5 referansının iki yönü. Katalogdaki istatistikleri değiştirme."""
    track = (profile.get("tracks") or {}).get("5")
    if not track:
        return {}
    st = track["stats"]["5"]
    n = st["n"]

    def index(side):
        count, distance = st.get("c" + side), st.get("d" + side)
        if not n or not count or distance is None or not 0 <= distance <= n - count:
            return None
        return distance * count / n

    di21, di12 = index("21"), index("12")
    odds = _profile_odds9(odds9)
    price = odds[IDX_21] if odds else None
    # Yalnız P%5 yönü esas alınır. Eşikler gösterimden önce uygulanır.
    flag = None
    if not track.get("conflict") and track.get("direction") and price is not None and di21 is not None:
        flag = track["direction"] == "2/1" and di21 >= 1 and price < 25
    elif track.get("direction") == "1/2" and not track.get("conflict"):
        flag = False
    return {"di21": di21, "di12": di12, "odd21": price, "match744": flag}


def profile_di_text(info):
    if not info:
        return ""
    def fmt(value):
        if value is None:
            return "–"
        rounded = Decimal(str(value)).quantize(Decimal("0.01"), rounding=ROUND_HALF_UP)
        return str(rounded).replace(".", ",")
    return f"DI 2/1: {fmt(info['di21'])} | 1/2: {fmt(info['di12'])}" + (" · 7/44" if info.get("match744") else "")


def profile_md(item):
    text = item.get(PROFILE_COL, "–")
    detail = profile_di_text(item.get("_di5"))
    return text + ("<br>" + detail if detail else "")


def build_detail_markdown(item, rank, tol_lbl):
    matched = item["_matched"]
    odds_dict = item["_odds"]
    odds9 = item["_odds9"]
    n = len(matched)
    title = f"#{rank} {item['Maç']} ({item['Tarih/Saat']})"
    if item.get("Lig"):
        title += f" · {item['Lig']}"
    if item.get("Durum"):
        title += f" · {item['Durum']}"

    lines = [f"## 🔍 Detay Kartı — {title}", ""]
    lines.append(f"- **Consensus:** {_consensus_md(item)}")
    profile = item.get("_profile") or {}
    lines.append(f"- **Profil:** {profile.get('text', '–')}")
    if item.get("_di5"):
        lines.append("- **P%5** " + profile_di_text(item["_di5"]))
    for band, track in (profile.get("tracks") or {}).items():
        lines.append(f"- **P%{band}:** {track['profile_id']} · {track['label']} · {track['reference_date']} · {track['n_refs']} eşleşen referans")
        lines.append("| Profil toleransı | n | 2/1 | 1/2 | Toplam | D 2/1 | D 1/2 |")
        lines.append("| --- | ---: | ---: | ---: | ---: | ---: | ---: |")
        for k, st in track["stats"].items():
            lines.append(f"| %{k} | {st['n']} | {st['c21']} | {st['c12']} | %{st['pct']:.1f} | {_distance_display(st['d21'])} | {_distance_display(st['d12'])} |")
        lines.append("")
    if n == 0:
        lines.append(f"Bu oranlara (±{tol_lbl}) yakın maç bulunamadı veya gerekli MS oranları henüz oluşmadı.")
        return "\n".join(lines)

    e = x = d = e2 = d2 = ue = u35 = a01 = a23 = a4 = kg = iyg = gt = 0
    sk, im = {}, {}
    for r, _ in matched:
        ie, id_, ge, gd = r[5], r[6], r[7], r[8]
        t = ge + gd
        gt += t
        if ge > gd:
            e += 1
        elif ge == gd:
            x += 1
        else:
            d += 1
        if ge > gd and t >= 2:
            e2 += 1
        if gd > ge and t >= 2:
            d2 += 1
        if t >= 3:
            ue += 1
        if t >= 4:
            u35 += 1
        if t <= 1:
            a01 += 1
        elif t <= 3:
            a23 += 1
        else:
            a4 += 1
        if ge > 0 and gd > 0:
            kg += 1
        if ie + id_ > 0:
            iyg += 1
        sk_k = f"{ge}-{gd}"
        sk[sk_k] = sk.get(sk_k, 0) + 1
        im_k = ("1" if ie > id_ else "X" if ie == id_ else "2") + "/" + ("1" if ge > gd else "X" if ge == gd else "2")
        im[im_k] = im.get(im_k, 0) + 1

    bg = expected_goals_from_25(odds_dict.get("u25"), odds_dict.get("a25"))
    en_sk = sorted(sk.items(), key=lambda z: -z[1])[:6]
    im_sorted = sorted([(k, im.get(k, 0)) for k in IYMS_KEYS], key=lambda z: -z[1])

    imp_map = odd_map = None
    if odds9 and len(odds9) == 9 and all(v and v > 0 for v in odds9):
        inv_s = sum(1.0 / v for v in odds9)
        imp_map = {k: (1.0 / odds9[i]) / inv_s * 100.0 for i, k in enumerate(IYMS_KEYS)}
        odd_map = {k: odds9[i] for i, k in enumerate(IYMS_KEYS)}

    lines.append(f"- **Benzer maç:** `{n}` (±{tol_lbl})" + (" ⚠️ *50 altı örneklem*" if n < 50 else ""))
    lines.append(
        f"- **Oranlar:** MS `{item['MS']}` · 2,5 A/Ü `{item['2,5 A/Ü']}` · "
        f"KG `{item['KG V/Y']}` · İY `{item['İY 1/X/2']}`"
    )
    lines.append(f"- **MS+AÜ+KG+İY tam havuz:** `{item.get('_combo_txt', '–')}`")
    lines.append(f"- **Dokuz İY/MS oran eşleşmesi:** ±%2 `{item.get('_iyms2_txt', '–')}` · ±%4 `{item.get('_iyms4_txt', '–')}`")
    lines.append(
        f"- **MS Distance:** 2/1 `{_distance_detail(item.get('_distance_21'), item.get('_last_21_date', ''))}` · "
        f"1/2 `{_distance_detail(item.get('_distance_12'), item.get('_last_12_date', ''))}`"
    )
    lines.append(
        f"- **MS+AÜ Distance:** 2/1 `{_distance_detail(item.get('_au_distance_21'), item.get('_au_last_21_date', ''))}` · "
        f"1/2 `{_distance_detail(item.get('_au_distance_12'), item.get('_au_last_12_date', ''))}`"
    )
    lines.append(
        f"- **İY/MS ±%4 Distance:** 2/1 `{_distance_detail(item.get('_iyms4_distance_21'), item.get('_iyms4_last_21_date', ''))}` · "
        f"1/2 `{_distance_detail(item.get('_iyms4_distance_12'), item.get('_iyms4_last_12_date', ''))}`"
    )
    extra_g = f"Beklenen gol (2,5): `{tr_f(bg, 1)}` · " if bg else ""
    lines.append(f"- **Gol:** {extra_g}Ort. gol: `{tr_f(gt / n, 1)}`")
    lines.append(
        f"- **MS %:** Ev `%{yz(e, n)}` · Berabere `%{yz(x, n)}` · Dep `%{yz(d, n)}` · "
        f"1X `%{yz(e + x, n)}` · X2 `%{yz(d + x, n)}` · Ev+2g `%{yz(e2, n)}` · Dep+2g `%{yz(d2, n)}`"
    )
    lines.append(
        f"- **Goller %:** 0-1 `%{yz(a01, n)}` · 2-3 `%{yz(a23, n)}` · 4+ `%{yz(a4, n)}` · "
        f"2,5 Üst `%{yz(ue, n)}` · 2,5 Alt `%{yz(n - ue, n)}` · 3,5 Alt `%{yz(n - u35, n)}` · "
        f"KG Var `%{yz(kg, n)}` · İY Gol `%{yz(iyg, n)}`"
    )
    lines.append("- **En sık skorlar:** " + " · ".join(f"`{k}` (%{yz(v, n)})" for k, v in en_sk))
    lines.append("")
    lines.append("| İY/MS | Adet | Gerçekleşen % | Nesine Oran | Marj Arınd. % | Fark |")
    lines.append("| :--- | :---: | :---: | :---: | :---: | :---: |")
    for k, v in im_sorted:
        name_k = f"**{k}**" if k in ("2/1", "1/2") else k
        if imp_map:
            q_pct = imp_map[k]
            fark = (100.0 * v / n) - q_pct
            flag = " ✅" if fark >= 3.0 and n >= 50 else ""
            lines.append(
                f"| {name_k} | {v} | %{yz(v, n)} | @{tr_f(odd_map[k])} | %{tr_f(q_pct, 1)} | {fark:+.1f}p{flag} |"
            )
        else:
            lines.append(f"| {name_k} | {v} | %{yz(v, n)} | – | – | – |")

    skrs = [skr for _, skr in matched if skr]
    if len(skrs) >= 5:
        tags = []
        for j, ad in [(0, "1-0"), (1, "0-1"), (2, "0-0"), (3, "1-1"), (4, "2-0"), (5, "2-1"), (6, "0-2"), (7, "1-2")]:
            xs = [s for s in skrs if len(s) > 2 * j + 1 and s[2 * j] > 1 and s[2 * j + 1] > 1]
            if len(xs) >= 5:
                ao = sum(s[2 * j] for s in xs) / len(xs)
                co = sum(s[2 * j + 1] for s in xs) / len(xs)
                tags.append(f"`{ad}` {tr_f(ao)}→{tr_f(co)}")
        if tags:
            lines.append("")
            lines.append(f"**Skor oranı hareketi ({len(skrs)} kayıt):** " + " · ".join(tags))

    return "\n".join(lines)


def build_readme_markdown(
    now_tr, kaynak_adi, meta, archive_len, total_events, liste, alert_all,
    tol_lbl, ms_col, au_col, show_lig, sent_count_new,
):
    lines = [
        "# ⚽ İY/MS 2/1 & 1/2 — Canlı Oran Analiz Raporu",
        "",
        f"> **Son Güncelleme:** `{now_tr.strftime('%d.%m.%Y %H:%M')} TR`  ",
        f"> **Kaynak:** {kaynak_adi}  ",
        f"> **Arşiv:** `{archive_len:,}` maç ({meta.get('ilk', '?')} – {meta.get('son', '?')})  ",
        f"> **Filtre:** Tarih `{TARIH_FILTRE}` · Tolerans `±{tol_lbl}` · Min `{MIN_BENZER_MAC}` maç · Alarm `MS {tol_lbl} ≥ %{MS_MIN_PCT:.1f}` · Sıralama `{SIRALA_BY}`  ",
        f"> **Özet:** Taranan `{total_events}` maç · Gösterilen `{len(liste)}` maç · Alarm koşulu `{len(alert_all)}` maç · Yeni TG mesajı `{sent_count_new}`",
        "> **Profil:** P%4 ve P%5 ayrı araştırma kanalları; eşleşme toleransı ve referansın tarihsel havuzu ayrı gösterilir. Consensus dört havuzun yön oyudur. Yeni alanlar alarmı değiştirmez.",
        "> **Distance:** MS, MS+AÜ ve İY/MS %4 sütunlarındaki D değerleri kendi benzerlik havuzlarından hesaplanır. `0` en yeni benzer maç ilgili sonuçtur; `–` o havuzda ilgili sonuç yoktur.",
        "",
    ]

    if alert_all:
        lines.append(f"## 🚨 Alarm Adayları (MS {tol_lbl} ≥ %{MS_MIN_PCT:.1f}, min {MIN_BENZER_MAC} maç)")
        lines.append("")
        combo_col = f"MS+AÜ+KG+İY {tol_lbl} (n|2/1/1/2|%)"
        alert_headers = [
            "Sıra", "Tarih/Saat", "Durum", "Kod", "Maç", "MS", "2,5 A/Ü",
            ms_col, au_col, combo_col, IYMS_2_COL, IYMS_4_COL, CONSENSUS_COL, PROFILE_COL, "Top",
            "2/1", "1/2",
        ]
        lines.append("| " + " | ".join(md_cell(h) for h in alert_headers) + " |")
        lines.append("| " + " | ".join(":---" for _ in alert_headers) + " |")
        for idx, t in enumerate(alert_all, 1):
            lines.append(
                "| " + " | ".join(md_cell(x) for x in [
                    idx,
                    t["Tarih/Saat"],
                    t["Durum"],
                    t["Kod"],
                    f"**{t['Maç']}**",
                    t["MS"],
                    t["2,5 A/Ü"],
                    _comparison_with_distances(t[ms_col], t.get("_distance_21"), t.get("_distance_12")),
                    _comparison_with_distances(t[au_col], t.get("_au_distance_21"), t.get("_au_distance_12")),
                    t.get(combo_col, "–"),
                    t.get(IYMS_2_COL, "–"),
                    _comparison_with_distances(t.get(IYMS_4_COL, "–"), t.get("_iyms4_distance_21"), t.get("_iyms4_distance_12")),
                    _consensus_md(t),
                    profile_md(t),
                    f"{t['MS+AÜ Top']:.1f}",
                    t["2/1 (Tuttu | Oran)"],
                    t["1/2 (Tuttu | Oran)"],
                ]) + " |"
            )
        lines.append("")
    else:
        lines.append(f"## 🚨 Alarm Adayları (MS {tol_lbl} ≥ %{MS_MIN_PCT:.1f})")
        lines.append("")
        lines.append(f"_Bu taramada koşulu sağlayan maç yok (min {MIN_BENZER_MAC} benzer maç)._ ")
        lines.append("")

    lines.append(f"## 📋 İY/MS 2/1 ve 1/2 Tablosu (±{tol_lbl}, sıralama: {SIRALA_BY})")
    lines.append("")

    if not liste:
        lines.append("_Taranacak maç bulunamadı._")
        return "\n".join(lines) + "\n"

    combo_col = f"MS+AÜ+KG+İY {tol_lbl} (n|2/1/1/2|%)"
    headers = [
        "Sıra", "Tarih/Saat", "Durum", "Kaynak", "Son Oran", "Kod", "Maç",
        *(["Lig"] if show_lig else []),
        "MS", "2,5 A/Ü", "KG V/Y", "İY 1/X/2", "n",
        ms_col, au_col, combo_col, IYMS_2_COL, IYMS_4_COL, CONSENSUS_COL, PROFILE_COL, "MS+AÜ Top",
        "2/1 (Tuttu | Oran)", "1/2 (Tuttu | Oran)",
    ]
    lines.append("| " + " | ".join(md_cell(h) for h in headers) + " |")
    lines.append("| " + " | ".join(":---" for _ in headers) + " |")

    for idx, t in enumerate(liste, 1):
        mac_str = f"🚨 {t['Maç']}" if t["_is_alert"] else t["Maç"]
        row_vals = [
            idx,
            t["Tarih/Saat"],
            t["Durum"],
            t["Kaynak"],
            t["Son Oran"],
            t["Kod"],
            mac_str,
            *([t.get("Lig", "")] if show_lig else []),
            t["MS"],
            t["2,5 A/Ü"],
            t["KG V/Y"],
            t["İY 1/X/2"],
            t["n"],
            _comparison_with_distances(t[ms_col], t.get("_distance_21"), t.get("_distance_12")),
            _comparison_with_distances(t[au_col], t.get("_au_distance_21"), t.get("_au_distance_12")),
            t.get(combo_col, "–"),
            t.get(IYMS_2_COL, "–"),
            _comparison_with_distances(t.get(IYMS_4_COL, "–"), t.get("_iyms4_distance_21"), t.get("_iyms4_distance_12")),
            _consensus_md(t),
            profile_md(t),
            f"{t['MS+AÜ Top']:.1f}",
            t["2/1 (Tuttu | Oran)"],
            t["1/2 (Tuttu | Oran)"],
        ]
        lines.append("| " + " | ".join(md_cell(v) for v in row_vals) + " |")

    if 1 <= DETAY_SIRA <= len(liste):
        lines.append("")
        lines.append(build_detail_markdown(liste[DETAY_SIRA - 1], DETAY_SIRA, tol_lbl))

    lines.append("")
    lines.append("_Otomatik olarak `scanner.py` tarafından GitHub Actions ile üretilmiştir._")
    return "\n".join(lines) + "\n"


def build_telegram_message(candidates, now_tr, kaynak_adi, tol_lbl, is_forced):
    baslik = (
        f"🚨 <b>İY/MS 2/1-1/2 {'[ZORLA GÖNDERİM]' if is_forced else 'ALARM'} "
        f"(MS {html.escape(tol_lbl)} ≥ %{MS_MIN_PCT:.1f})</b>\n"
        f"<i>{now_tr.strftime('%d.%m.%Y %H:%M')} TR · {html.escape(kaynak_adi)} · min {MIN_BENZER_MAC} maç</i>"
    )
    blocks = [baslik]
    ms_col = f"MS {tol_lbl} (n|2/1/1/2|%)"
    au_col = f"MS+AÜ {tol_lbl} (n|2/1/1/2|%)"
    combo_col = f"MS+AÜ+KG+İY {tol_lbl} (n|2/1/1/2|%)"
    for idx, t in enumerate(candidates, 1):
        lig_part = f" · {html.escape(t['Lig'])}" if t.get("Lig") else ""
        blocks.append(
            f"\n<b>{idx}. {html.escape(t['Maç'])}</b> (<code>{html.escape(t['Kod'])}</code>)\n"
            f"🕒 {html.escape(t['Tarih/Saat'])} · {html.escape(t['Durum'])} · {html.escape(t['Kaynak'])}{lig_part}\n"
            f"📊 MS: {html.escape(t['MS'])} | 2,5 A/Ü: {html.escape(t['2,5 A/Ü'])}\n"
            f"KG: {html.escape(t['KG V/Y'])} | İY: {html.escape(t['İY 1/X/2'])}\n"
            f"• <b>MS {html.escape(tol_lbl)}:</b> {html.escape(_comparison_with_distances(t[ms_col], t.get('_distance_21'), t.get('_distance_12')))}\n"
            f"• <b>MS+AÜ {html.escape(tol_lbl)}:</b> {html.escape(_comparison_with_distances(t[au_col], t.get('_au_distance_21'), t.get('_au_distance_12')))}\n"
            f"• <b>MS+AÜ+KG+İY {html.escape(tol_lbl)}:</b> {html.escape(t.get(combo_col, '–'))}\n"
            f"• <b>Dokuz İY/MS ±%2:</b> {html.escape(t.get(IYMS_2_COL, '–'))}\n"
            f"• <b>Dokuz İY/MS ±%4:</b> {html.escape(_comparison_with_distances(t.get(IYMS_4_COL, '–'), t.get('_iyms4_distance_21'), t.get('_iyms4_distance_12')))}\n"
            f"• <b>Consensus:</b> {html.escape(t.get(CONSENSUS_COL, '–'))}\n"
            f"• <b>Profil:</b> {html.escape(t.get(PROFILE_COL, '–'))}\n"
            f"• <b>Top:</b> {t['MS+AÜ Top']:.1f}\n"
            f"• <b>2/1:</b> {html.escape(t['2/1 (Tuttu | Oran)'])}\n"
            f"• <b>1/2:</b> {html.escape(t['1/2 (Tuttu | Oran)'])}\n"
            f"• <b>İY/MS ±%4 Distance son tarih:</b> 2/1 {html.escape(t.get('_iyms4_last_21_date', '') or '–')} | "
            f"1/2 {html.escape(t.get('_iyms4_last_12_date', '') or '–')}"
        )
    return "\n".join(blocks)


def prune_sent(sent_map, now_tr):
    cutoff = now_tr - timedelta(days=SENT_SAKLAMA_GUN)
    cleaned = {}
    for k, v in sent_map.items():
        if not isinstance(v, dict):
            continue
        ts_s = str(v.get("ts", ""))
        keep = True
        if ts_s:
            try:
                ts_dt = datetime.strptime(ts_s, "%Y-%m-%d %H:%M").replace(tzinfo=TR_TZ)
                keep = ts_dt >= cutoff
            except Exception:
                keep = True
        if keep:
            cleaned[k] = v
    return cleaned


def _leading_int(text):
    m = re.match(r"^\s*(\d+)", str(text or ""))
    return int(m.group(1)) if m else 0


def build_pages_html(
    now_tr, kaynak_adi, meta, archive_len, total_events, liste, alert_all,
    tol_lbl, ms_col, au_col, sent_count_new,
):
    rows_data = []
    for idx, t in enumerate(liste, 1):
        rows_data.append({
            "rank": idx,
            "opening": t.get("_opening"),
            "dt": t["Tarih/Saat"],
            "status": t["Durum"],
            "source": t["Kaynak"],
            "lastSeen": t["Son Oran"],
            "code": str(t["Kod"]),
            "match": t["Maç"],
            "lig": t.get("Lig", ""),
            "ms": t["MS"],
            "au": t["2,5 A/Ü"],
            "kg": t["KG V/Y"],
            "iy": t["İY 1/X/2"],
            "n": int(t["n"]),
            "nMs": int(t.get("_n_ms", t["n"])),
            "pMs": round(float(t.get("_p_ms", 0.0)), 1),
            "pAu": round(float(t["_p_au"]), 1) if t.get("_p_au") is not None else None,
            "nAu": _leading_int(t[au_col]),
            "msTxt": t[ms_col],
            "auTxt": t[au_col],
            "comboTxt": t.get(f"MS+AÜ+KG+İY {tol_lbl} (n|2/1/1/2|%)", "–"),
            "iyms2Txt": t.get(IYMS_2_COL, "–"),
            "iyms4Txt": t.get(IYMS_4_COL, "–"),
            # Filtre için ham yüzde: yalnızca İY/MS ±%4 havuzunda 2/1 veya 1/2 bulunanlar > 0 olur.
            "iyms4Pct": round(float(t.get("_iyms4_pct") or 0.0), 4) if t.get("_iyms4_pct") is not None else None,
            "diffTxt": t["Kıyas %"],
            "top": round(float(t["MS+AÜ Top"]), 1),
            "r21": t["2/1 (Tuttu | Oran)"],
            "r12": t["1/2 (Tuttu | Oran)"],
            "sumPct": round(float(t["2/1+1/2 %"]), 1),
            "distance21": t.get("Distance 2/1", "–"),
            "distance12": t.get("Distance 1/2", "–"),
            "last21Date": t.get("_last_21_date", ""),
            "last12Date": t.get("_last_12_date", ""),
            "auDistance21": _distance_display(t.get("_au_distance_21")),
            "auDistance12": _distance_display(t.get("_au_distance_12")),
            "auLast21Date": t.get("_au_last_21_date", ""),
            "auLast12Date": t.get("_au_last_12_date", ""),
            "iyms4Distance21": _distance_display(t.get("_iyms4_distance_21")),
            "iyms4Distance12": _distance_display(t.get("_iyms4_distance_12")),
            "iyms4Last21Date": t.get("_iyms4_last_21_date", ""),
            "iyms4Last12Date": t.get("_iyms4_last_12_date", ""),
            "consensus": t.get("_consensus") or {},
            "retention": t.get("_retention") or {},
            "profile": t.get("_profile") or {},
            "di5Text": profile_di_text(t.get("_di5")),
            "di744": (t.get("_di5") or {}).get("match744") is True,
            "isAlert": bool(t["_is_alert"]),
        })

    meta_data = {
        "updated": now_tr.strftime("%d.%m.%Y %H:%M TR"),
        "source": kaynak_adi,
        "archive": f"{archive_len:,} ({meta.get('ilk', '?')} – {meta.get('son', '?')})",
        "dateFilter": TARIH_FILTRE,
        "tolLbl": tol_lbl,
        "minMatch": MIN_BENZER_MAC,
        "msMin": round(MS_MIN_PCT, 1),
        "totalEvents": total_events,
        "shown": len(liste),
        "alerts": len(alert_all),
        "sentNew": sent_count_new,
        "msCol": ms_col,
        "auCol": au_col,
        "comboCol": f"MS+AÜ+KG+İY {tol_lbl} (n|2/1/1/2|%)",
        "iyms2Col": IYMS_2_COL,
        "iyms4Col": IYMS_4_COL,
        "profileCutoff": PROFILE_CUTOFF,
    }

    safe_meta = (
        json.dumps(meta_data, ensure_ascii=False)
        .replace("</", "<\\/")
        .replace("\u2028", "\\u2028")
        .replace("\u2029", "\\u2029")
    )
    safe_rows = (
        json.dumps(rows_data, ensure_ascii=False)
        .replace("</", "<\\/")
        .replace("\u2028", "\\u2028")
        .replace("\u2029", "\\u2029")
    )

    template = r'''<!doctype html>
<html lang="tr">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>İY/MS 2/1 &amp; 1/2 — Canlı Oran Analiz</title>
<style>
:root{--bg:#f4f3ef;--card:#fff;--ink:#1d1d1b;--muted:#66645e;--line:#e2dfd7;--acc:#1f6f5c;--accbg:#e4f2ed;--warn:#b45309;--warnbg:#fdf2df}
*{box-sizing:border-box}
body{margin:0;background:var(--bg);color:var(--ink);font-family:system-ui,-apple-system,Segoe UI,Roboto,sans-serif;font-size:14px;line-height:1.4}
.wrap{max-width:1520px;margin:0 auto;padding:14px}
.hdr{background:var(--card);border:1px solid var(--line);border-radius:14px;padding:14px 16px;margin-bottom:12px}
.hdr h1{margin:0 0 8px;font-size:19px}
.pills{display:flex;flex-wrap:wrap;gap:6px;font-size:12px;color:var(--muted)}
.pill{background:var(--bg);border:1px solid var(--line);padding:3px 8px;border-radius:999px}
.pill b{color:var(--ink)}
.pill.al{background:var(--warnbg);border-color:#f0c987;color:var(--warn)}
.ctrl{display:flex;flex-wrap:wrap;gap:8px;align-items:center;margin-bottom:12px;position:sticky;top:0;z-index:10;background:var(--bg);padding:6px 0}
.ctrl input{flex:1 1 220px;padding:9px 12px;border:1px solid var(--line);border-radius:10px;background:#fff;font-size:14px}
.ctrl select{padding:9px 10px;border:1px solid var(--line);border-radius:10px;background:#fff;font-size:13px}
.chips{display:flex;flex-wrap:wrap;gap:6px}
.chip{border:1px solid var(--line);background:#fff;color:var(--ink);padding:7px 11px;border-radius:999px;font-size:12px;font-weight:600;cursor:pointer}
.chip.on{background:var(--acc);border-color:var(--acc);color:#fff}
.count{font-size:12px;color:var(--muted);margin-bottom:8px}
.tbl-box{background:var(--card);border:1px solid var(--line);border-radius:12px;overflow:auto;max-height:78vh}
table{width:100%;border-collapse:collapse;font-size:12.5px;font-variant-numeric:tabular-nums}
th{position:sticky;top:0;background:var(--acc);color:#fff;text-align:left;padding:9px 8px;white-space:nowrap;font-weight:600}
td{padding:8px;border-top:1px solid var(--line);vertical-align:top;white-space:nowrap}
tr.al{background:var(--warnbg)}
tr:hover td{filter:brightness(.98)}
.mcell{font-weight:700;white-space:normal;min-width:190px}
.badge{display:inline-block;background:var(--warn);color:#fff;font-size:10px;font-weight:700;padding:1px 6px;border-radius:6px;margin-right:5px;vertical-align:middle}
.dist-sep{color:#8b8983;margin:0 2px}
.dist-red{display:inline-block;background:#fee2e2;color:#991b1b;padding:0 4px;border-radius:5px;font-weight:400;white-space:nowrap}
.dist-wrap{display:inline-flex;gap:4px;align-items:center;white-space:nowrap;font-size:11.5px}
.retention{display:block;font-size:12px;font-weight:400;color:var(--muted,#52645f);margin-top:3px;white-space:nowrap}
.retention.all-three{color:var(--acc);background:var(--accbg);width:fit-content;padding:1px 5px;border-radius:5px}
.consensus-tag{display:inline-block;padding:2px 6px;border-radius:6px;background:var(--accbg);color:var(--acc);font-weight:600}
.profile-cell{min-width:220px;white-space:normal}
.profile-line{font-size:12px;line-height:1.5;margin-bottom:4px}
.profile-line summary{cursor:pointer;white-space:normal}
.profile-sub{color:var(--muted);font-size:11px;white-space:normal}
.profile-label{color:var(--acc);font-weight:600}
.cards{display:none;flex-direction:column;gap:10px}
.card{background:var(--card);border:1px solid var(--line);border-radius:12px;padding:12px}
.card.al{border-color:#e5a94c;background:#fffaf0}
.c-top{display:flex;justify-content:space-between;gap:8px;align-items:flex-start;margin-bottom:4px}
.c-title{font-size:15px;font-weight:700}
.c-rank{background:var(--accbg);color:var(--acc);font-weight:700;font-size:12px;padding:2px 7px;border-radius:7px;white-space:nowrap}
.c-meta{font-size:12px;color:var(--muted);margin-bottom:8px}
.kpis{display:grid;grid-template-columns:1fr 1fr auto;gap:6px;margin-bottom:8px}
.kpi{background:var(--bg);border:1px solid var(--line);border-radius:9px;padding:6px 8px;font-variant-numeric:tabular-nums}
.kpi span{display:block;font-size:10.5px;color:var(--muted)}
.kpi b{font-size:12.5px}
.kpi.top{background:var(--accbg);border-color:#bddfd3;text-align:center;min-width:62px}
.kpi.top b{color:var(--acc);font-size:14px}
.c-odds{font-size:12px;display:flex;flex-wrap:wrap;gap:6px 12px;margin-bottom:6px;font-variant-numeric:tabular-nums}
.c-sub{font-size:12px;color:var(--ink);border-top:1px dashed var(--line);padding-top:6px;display:grid;gap:2px;font-variant-numeric:tabular-nums}
.empty{padding:28px;text-align:center;color:var(--muted);background:var(--card);border:1px solid var(--line);border-radius:12px}
@media(max-width:959px){.tbl-box{display:none}.cards{display:flex}.wrap{padding:10px}.kpis{grid-template-columns:minmax(0,1fr) minmax(0,1fr) auto}.kpi{min-width:0}}
@media(max-width:480px){.kpis{grid-template-columns:minmax(0,1fr) minmax(0,1fr)}.kpi.top{grid-column:1/-1}}
.op-row td{background:#eff6ff;border-top:2px solid #bfd7ee;vertical-align:middle}
.op-set{display:flex;gap:6px;flex-wrap:wrap;margin:4px 0}
.op-btn{background:white;color:#1b4163;font-family:inherit;border:1px solid #cedeea;border-radius:7px;cursor:pointer;padding:5px 9px;text-align:left;font-size:12px;line-height:1.6}
.op-btn small{font-size:11px}.op-btn:hover{border-color:#246599}
.op-btn.op-ok{background:#dcfce7;border-color:#86dca6;color:#135c37}
.op-empty{color:#64748b}.op-current{color:#ac5005}
#op-dialog{width:min(760px,92vw);max-height:82vh;border:0;border-radius:14px;color:#172d42;padding:18px}
#op-dialog::backdrop{background:#11294088}
#op-dialog form{position:sticky;top:0;text-align:right;z-index:4}
#op-dialog button{cursor:pointer;padding:7px 12px;border:1px solid #bdd0de;background:white;border-radius:7px}
#op-dialog p{line-height:1.55}
body .dist-red{color:#b91c1c;background:#fee2e2;font-weight:400!important;font-style:normal}
@media(max-width:850px){.op-set{display:grid;grid-template-columns:repeat(auto-fit,minmax(143px,1fr))}.op-btn{padding:5px}}
</style>
</head>
<body>
<div class="wrap">
  <div class="hdr">
    <h1>⚽ İY/MS 2/1 &amp; 1/2 — Canlı Oran Analiz</h1>
    <div class="pills" id="metaPills"></div>
  </div>
  <div class="ctrl">
    <input id="q" type="search" placeholder="Takım, lig veya kod ara...">
    <div class="chips" id="chips">
      <button class="chip on" data-f="all">Tümü</button>
      <button class="chip" data-f="alert" id="btnAlert">Alarmlar</button>
      <button class="chip" data-f="au20">MS+AÜ n≥20</button>
      <button class="chip" data-f="upcoming">Başlamamış</button>
      <button class="chip" data-f="iyms4pos">İY/MS %4 &gt; 0</button>
      <button class="chip" data-f="consensus4">4/4 Consensus</button>
      <button class="chip" data-f="profile">Profil Eşleşenler</button>
      <button class="chip" data-f="profile4">Profil %4</button>
      <button class="chip" data-f="profile5">Profil %5</button>
      <button class="chip" data-f="di744" title="P%5 yönü 2/1, DI 2/1 ≥ 1 ve 2/1 oranı &lt; 25,00">P%5 DI · 7/44</button>
    </div>
    <select id="sortSel">
      <option value="top">Sırala: MS+AÜ Top</option>
      <option value="pMs">Sırala: MS %</option>
      <option value="pAu">Sırala: MS+AÜ %</option>
      <option value="sumPct">Sırala: 2/1+1/2 %</option>
      <option value="n">Sırala: Benzer Maç (n)</option>
      <option value="dt">Sırala: Maç Saati</option>
    </select>
  </div>
  <div class="count" id="cnt"></div>
  <div class="count">MS, MS+AÜ ve İY/MS %4 hücrelerindeki D değerleri kendi benzerlik havuzlarından hesaplanır. D=0 en yeni benzer maçın ilgili sonuç olduğunu, – ise o havuzda ilgili sonucun bulunmadığını gösterir.</div>
  <div class="tbl-box"><table id="tbl"><thead id="thead"></thead><tbody id="tbody"></tbody></table></div>
  <div class="cards" id="cards"></div>
</div>
<dialog id="op-dialog"><form method="dialog"><button>Kapat ×</button></form><div id="op-history"></div></dialog>
<script>
const META = __META_JSON__;
const ROWS = __ROWS_JSON__;
let mode = "all";
const labelsOpen = ['P5','P8','P10','P10-Ayna','P8 + P10-Ayna'];
function openingBlock(r){
  if(!r.opening) return '<span class="op-empty">Kaynakta açılış bulunamadı</span>';
  const o=r.opening;
  function distance(v){return '<span class="dist-red">'+(v==null?'–':v)+'</span>'}
  const missing=['MS 1','MS X','MS 2','2,5 Alt','2,5 Üst','KG Var','KG Yok','İY 1','İY X','İY 2'].filter((_,i)=>o.odds[i]==null);
  if(!o.stats[0].ready) return '<span class="op-empty">Açılış eksik · '+missing.join(', ')+'</span>';
  const cells=o.stats.map((s,i)=>!s.ready?'<span class="op-btn op-empty"><strong>'+labelsOpen[i]+'</strong><br>Eksik</span>':'<button type="button" class="op-btn '+(s.ok?'op-ok':'')+'" onclick="openHistory('+r.rank+','+i+')"><strong>'+labelsOpen[i]+'</strong> '+s.n+' | '+s.counts.join('/')+
    '<br><small>D 2/1: '+distance(s.d[0])+'　D 1/2: '+distance(s.d[1])+'</small></button>');
  cells.push(o.both==null?'<span class="op-btn op-empty">P8 + P10-Ayna<br>–</span>':'<button type="button" class="op-btn '+(o.both?'op-ok':'')+'" onclick="openHistory('+r.rank+',4)"><strong>'+labelsOpen[4]+'</strong><br>'+(o.both?'✓ Evet':'Hayır')+'</button>');
  return '<div class="op-set">'+cells.join('')+(missing.length?'<small>Eksik · '+missing.join(', ')+'</small>':'')+'</div>';
}
function openHistory(rank,i){
  const r=ROWS.find(x=>x.rank===rank),o=r.opening,box=document.getElementById('op-dialog');
  const parts=(i===4?[1,3]:[i]).map(k=>{
    const s=o.stats[k];
    const rows=s.rows.map(x=>'<tr>'+[x[0]+' '+x[1],x[2]+' – '+x[3],x[4],x[5],x[6],x[7]].map(t=>'<td>'+esc(t)+'</td>').join('')+'</tr>').join('');
    return '<h3>'+labelsOpen[k]+' · '+s.n+' benzer · 2/1: '+s.counts[0]+' · 1/2: '+s.counts[1]+'</h3>'+
      (k===3?'<p>Ayna sütununda yön, hedef maçın favorisine göre çevrilir.</p>':'')+
      (rows?'<div style="overflow:auto"><table><thead><tr><th>Tarih</th><th>Maç</th><th>İY</th><th>MS</th><th>Gerçek</th><th>'+(k===3?'Ayna':'Yön')+'</th></tr></thead><tbody>'+rows+'</tbody></table></div>':'Benzer maç yok.');
  });
  document.getElementById('op-history').innerHTML='<h2>'+esc(r.match)+'</h2><p>Açılış ±%5 · Önceki günler · En yeni maç üstte</p><p>MS / Alt, Üst / KG Var, Yok / İY<br>'+[[0,3],[3,5],[5,7],[7,10]].map(b=>o.odds.slice(...b).map(v=>v==null?"–":v.toFixed(2).replace(".",",")).join(" · ")).join(" / ")+'</p><p>İlk sayı benzer maç sayısıdır. Ardındaki iki sayı sırasıyla 2/1 ve 1/2 adetleridir. D, son ilgili dönüşten sonra oynanan benzer maç sayısıdır. P5 ve P8 en az 5, diğer modeller en az 1 benzer ve hepsi en az 1 dönüş gerektirir.</p>'+parts.join('');
  box.showModal();box.scrollTop=0;
}


function esc(s){
  return String(s == null ? "" : s)
    .replace(/&/g,"&amp;").replace(/</g,"&lt;").replace(/>/g,"&gt;")
    .replace(/"/g,"&quot;").replace(/'/g,"&#39;");
}
function comparisonCell(base, d21, d12, date21, date12){
  if (base == null || base === "" || base === "–") return "–";
  const a = d21 == null || d21 === "–" ? "–" : String(d21);
  const b = d12 == null || d12 === "–" ? "–" : String(d12);
  const title = [date21 ? "2/1 son: " + date21 : "", date12 ? "1/2 son: " + date12 : ""].filter(Boolean).join(" · ");
  return esc(base) + ' <span class="dist-sep">|</span> D 2/1:<span class="dist-red" title="' + esc(title) + '">' + esc(a) + '</span>' +
    ' <span class="dist-sep">|</span> D 1/2:<span class="dist-red">' + esc(b) + '</span>';
}

function consensusCell(c, r){
  const base = consensusOnly(c);
  if (!r || !r.text || r.text === "–") return base;
  const tip = Object.entries(r.votes || {}).map(([k,v]) => k + ": " + v).join(" · ");
  return base + '<span class="retention' + (r.count === 3 ? ' all-three' : '') +
    '" title="' + esc(tip) + '">Korunma ' + esc(r.text) + '</span>';
}
function consensusOnly(c){
  if (!c || !c.direction && !c.count) return "–";
  const title = Object.entries(c.votes || {}).map(([k,v]) => k + ": " + v).join(" · ");
  return '<span class="' + (c.unanimous ? 'consensus-tag' : '') + '" title="' + esc(title) + '">' + esc(c.text) + '</span>';
}
function profileCell(r){
  const p=r.profile;
  if (!p || !p.matched) return esc(p && p.text || "–");
  const lines = Object.entries(p.tracks || {}).map(([band,t]) => {
    const st=t.stats[band];
    const di=band==="5" && r.di5Text ? '<br><span class="'+(r.di744?'profile-label':'profile-sub')+'" title="DI = D × yön adedi / n. 7/44 için P%5 yönü 2/1, DI ≥ 1 ve oran &lt; 25,00">'+esc(r.di5Text)+'</span>' : '';
    const direction=t.direction || "Çelişkili/iki yönlü";
    const base=st.n+" | "+st.c21+"/"+st.c12+" | %"+Number(st.pct).toFixed(1);
    const all=Object.entries(t.stats).map(([k,v]) => '<div>%'+esc(k)+': '+comparisonCell(v.n+" | "+v.c21+"/"+v.c12+" | %"+Number(v.pct).toFixed(1),v.d21,v.d12,v.date21,v.date12)+'</div>').join("");
    return '<details class="profile-line"><summary><span class="profile-label">P%'+esc(band)+' · '+esc(direction)+'</span> · '+esc(t.profile_id)+' · ±%'+esc(t.min_tolerance)+'<br>'+comparisonCell(base,st.d21,st.d12,st.date21,st.date12)+di+'</summary><div class="profile-sub">'+esc(t.label)+' · '+esc(t.reference_date)+' · '+esc(t.n_refs)+' profil<br>'+all+'</div></details>';
  });
  return lines.join("")+(p.status==="conflict"?'<span class="profile-sub">Yön çelişkisi</span>':"");
}

document.getElementById("btnAlert").textContent = "Alarmlar (MS ≥ %" + META.msMin + ")";
document.getElementById("metaPills").innerHTML = [
  ["Güncelleme", META.updated],
  ["Kaynak", META.source],
  ["Arşiv", META.archive],
  ["Tarih / Tol", META.dateFilter + " · ±" + META.tolLbl],
  ["Min maç", META.minMatch],
  ["Taranan", META.totalEvents],
  ["Gösterilen", META.shown],
  ["Yeni TG", META.sentNew],
  ["Profil kesim", META.profileCutoff],
].map(function(p){ return '<span class="pill">' + esc(p[0]) + ': <b>' + esc(p[1]) + '</b></span>'; }).join("") +
'<span class="pill al">Alarm: <b>' + esc(META.alerts) + '</b></span>';

document.getElementById("thead").innerHTML = "<tr>" + [
  "#","Tarih/Saat","Durum","Kod","Maç","Lig","MS","2,5 A/Ü","KG V/Y","İY 1/X/2","n",
  META.msCol, META.auCol, META.comboCol, META.iyms2Col, META.iyms4Col, "Consensus", "İY/MS Profil", "Top","2/1 (Tuttu | Oran)","1/2 (Tuttu | Oran)","Kaynak / Son"
].map(function(h){ return "<th>" + esc(h) + "</th>"; }).join("") + "</tr>";

function render(){
  const q = document.getElementById("q").value.trim().toLowerCase();
  const s = document.getElementById("sortSel").value;
  let data = ROWS.filter(function(r){
    if (mode === "alert" && !r.isAlert) return false;
    if (mode === "au20" && r.nAu < 20) return false;
    if (mode === "upcoming" && r.status.indexOf("⏳") === -1) return false;
    // Yalnızca dokuz İY/MS oranıyla ±%4 eşleşmesinde 2/1 veya 1/2 görülmüş maçlar.
    if (mode === "iyms4pos" && !(r.iyms4Pct > 0)) return false;
    if (mode === "consensus4" && !r.consensus.unanimous) return false;
    if (mode === "profile" && !r.profile.matched) return false;
    if (mode === "profile4" && !r.profile.matched4) return false;
    if (mode === "di744" && !r.di744) return false;
    if (mode === "profile5" && !r.profile.matched5) return false;
    if (q) {
      const hay = (r.match + " " + r.lig + " " + r.code).toLowerCase();
      if (hay.indexOf(q) === -1) return false;
    }
    return true;
  });
  data.sort(function(a, b){
    if (s === "dt") return a.dt.localeCompare(b.dt);
    if (s === "pAu") return ((b.pAu == null ? -1 : b.pAu) - (a.pAu == null ? -1 : a.pAu)) || (b.top - a.top);
    return (b[s] - a[s]) || (b.n - a.n);
  });

  document.getElementById("cnt").textContent = data.length + " / " + ROWS.length + " maç gösteriliyor";

  if (!data.length) {
    document.getElementById("tbody").innerHTML = '<tr><td colspan="22" style="text-align:center;padding:24px;color:#666">Bu filtreye uyan maç yok.</td></tr>';
    document.getElementById("cards").innerHTML = '<div class="empty">Bu filtreye uyan maç yok.</div>';
    return;
  }

  document.getElementById("tbody").innerHTML = data.map(function(r){
    const badge = r.isAlert ? '<span class="badge">ALARM</span>' : "";
    return '<tr class="op-row"><td colspan="4">🔵 Açılış ±%5</td><td class="mcell">'+esc(r.match)+'</td><td colspan="17">'+openingBlock(r)+'</td></tr>' +
    '<tr class="' + (r.isAlert ? "al" : "") + '">' +
      '<td>' + r.rank + '</td>' +
      '<td>' + esc(r.dt) + '</td>' +
      '<td>' + esc(r.status) + '</td>' +
      '<td>' + esc(r.code) + '</td>' +
      '<td class="mcell"><span class="op-current">🟠 Güncel</span><br>' + badge + esc(r.match) + '</td>' +
      '<td>' + esc(r.lig || "–") + '</td>' +
      '<td>' + esc(r.ms) + '</td>' +
      '<td>' + esc(r.au) + '</td>' +
      '<td>' + esc(r.kg) + '</td>' +
      '<td>' + esc(r.iy) + '</td>' +
      '<td><b>' + r.n + '</b></td>' +
      '<td><b>' + comparisonCell(r.msTxt, r.distance21, r.distance12, r.last21Date, r.last12Date) + '</b></td>' +
      '<td><b>' + comparisonCell(r.auTxt, r.auDistance21, r.auDistance12, r.auLast21Date, r.auLast12Date) + '</b></td>' +
      '<td><b>' + esc(r.comboTxt) + '</b></td>' +
      '<td><b>' + esc(r.iyms2Txt) + '</b></td>' +
      '<td><b>' + comparisonCell(r.iyms4Txt, r.iyms4Distance21, r.iyms4Distance12, r.iyms4Last21Date, r.iyms4Last12Date) + '</b></td>' +
      '<td>' + consensusCell(r.consensus, r.retention) + '</td>' +
      '<td class="profile-cell">' + profileCell(r) + '</td>' +
      '<td><b>' + r.top.toFixed(1) + '</b></td>' +
      '<td>' + esc(r.r21) + '</td>' +
      '<td>' + esc(r.r12) + '</td>' +
      '<td>' + esc(r.source + " · " + r.lastSeen) + '</td>' +
    '</tr>';
  }).join("");

  document.getElementById("cards").innerHTML = data.map(function(r){
    const badge = r.isAlert ? '<span class="badge">ALARM</span>' : "";
    const ligPart = r.lig ? " · " + esc(r.lig) : "";
    return '<div class="card ' + (r.isAlert ? "al" : "") + '">' +
      '<div class="c-top"><div class="c-title">' + badge + esc(r.match) + '</div><div class="c-rank">#' + r.rank + '</div></div>' +
      '<div class="c-meta">🕒 ' + esc(r.dt) + ' · ' + esc(r.status) + ' · Kod ' + esc(r.code) + ligPart + '<br>' + esc(r.source) + ' · Son: ' + esc(r.lastSeen) + ' · n=' + r.n + '</div>' +
      '<div>🔵 Açılış ±%5</div>'+openingBlock(r)+'<div class="op-current">🟠 Güncel</div>'+
      '<div class="kpis">' +
        '<div class="kpi"><span>MS ' + esc(META.tolLbl) + ' (n|2/1/1/2|%)</span><b>' + comparisonCell(r.msTxt, r.distance21, r.distance12, r.last21Date, r.last12Date) + '</b></div>' +
        '<div class="kpi"><span>MS+AÜ ' + esc(META.tolLbl) + ' (n|2/1/1/2|%)</span><b>' + comparisonCell(r.auTxt, r.auDistance21, r.auDistance12, r.auLast21Date, r.auLast12Date) + '</b></div>' +
        '<div class="kpi top"><span>Top</span><b>' + r.top.toFixed(1) + '</b></div>' +
      '</div>' +
      '<div class="c-odds">' +
        '<span><b>MS:</b> ' + esc(r.ms) + '</span>' +
        '<span><b>2,5:</b> ' + esc(r.au) + '</span>' +
        '<span><b>KG:</b> ' + esc(r.kg) + '</span>' +
        '<span><b>İY:</b> ' + esc(r.iy) + '</span>' +
      '</div>' +
      '<div class="c-sub">' +
        '<div><b>MS+AÜ+KG+İY ' + esc(META.tolLbl) + ':</b> ' + esc(r.comboTxt) + '</div>' +
        '<div><b>Dokuz İY/MS ±%2:</b> ' + esc(r.iyms2Txt) + '</div>' +
        '<div><b>Dokuz İY/MS ±%4:</b> ' + comparisonCell(r.iyms4Txt, r.iyms4Distance21, r.iyms4Distance12, r.iyms4Last21Date, r.iyms4Last12Date) + '</div>' +
        '<div><b>Consensus:</b> ' + consensusCell(r.consensus, r.retention) + '</div>' +
        '<div><b>İY/MS Profil:</b> ' + profileCell(r) + '</div>' +
        '<div><b>2/1:</b> ' + esc(r.r21) + '</div>' +
        '<div><b>1/2:</b> ' + esc(r.r12) + '</div>' +
      '</div>' +
    '</div>';
  }).join("");
}

document.getElementById("q").addEventListener("input", render);
document.getElementById("sortSel").addEventListener("change", render);
document.querySelectorAll("#chips .chip").forEach(function(btn){
  btn.addEventListener("click", function(){
    document.querySelectorAll("#chips .chip").forEach(function(b){ b.classList.remove("on"); });
    btn.classList.add("on");
    mode = btn.dataset.f;
    render();
  });
});
render();
</script>
</body>
</html>'''

    return template.replace("__META_JSON__", safe_meta).replace("__ROWS_JSON__", safe_rows)


def save_scan_log(liste, now_tr, tol_pct, ms_col, au_col):
    os.makedirs(os.path.dirname(SCAN_LOG_FILE) or ".", exist_ok=True)
    existing = {}
    if os.path.exists(SCAN_LOG_FILE):
        try:
            with open(SCAN_LOG_FILE, "r", encoding="utf-8") as f:
                raw = json.load(f)
            if isinstance(raw, dict):
                existing = raw
        except Exception:
            existing = {}

    now_str = now_tr.strftime("%Y-%m-%d %H:%M")
    for t in liste:
        d_str = str(t.get("_date", "")).strip()
        kod_s = str(t.get("Kod", "")).strip()
        key = f"{d_str}|{kod_s}" if kod_s else f"{d_str}|{_norm_team(t.get('Maç', ''))}"
        prev = existing.get(key, {})

        ko_iso = str(t.get("_ko_iso", "")).strip()
        started = False
        if ko_iso:
            try:
                ko_dt = datetime.fromisoformat(ko_iso)
                ko_dt = ko_dt.astimezone(TR_TZ) if ko_dt.tzinfo else ko_dt.replace(tzinfo=TR_TZ)
                started = now_tr >= ko_dt
            except Exception:
                started = False

        acilis_ms = prev.get("Acilis_MS") or t["MS"]
        if not started or not prev.get("Kapanis_MS"):
            kapanis_ms = t["MS"]
            kapanis_au = t["2,5 A/Ü"]
            kapanis_saat = now_str
            ms_kiyas = t[ms_col]
            au_kiyas = t[au_col]
            ms_n = int(t.get("_n_ms", t["n"]))
            ms_pct = round(float(t.get("_p_ms", 0.0)), 1)
            au_n = _leading_int(t[au_col])
            au_pct = round(float(t["_p_au"]), 1) if t.get("_p_au") is not None else ""
            combo_txt = t.get("_combo_txt", "–")
            combo_n = int(t.get("_n_combo", 0))
            combo_pct = round(float(t.get("_p_combo", 0.0)), 1) if t.get("_p_combo") is not None else ""
            iyms2_txt = t.get("_iyms2_txt", "–")
            iyms2_n = int(t.get("_iyms2_n", 0))
            iyms2_pct = round(float(t.get("_iyms2_pct", 0.0)), 1) if t.get("_iyms2_pct") is not None else ""
            iyms4_txt = t.get("_iyms4_txt", "–")
            iyms4_n = int(t.get("_iyms4_n", 0))
            iyms4_pct = round(float(t.get("_iyms4_pct", 0.0)), 1) if t.get("_iyms4_pct") is not None else ""
            kiyas_pct = t["Kıyas %"]
            ms_au_top = round(float(t["MS+AÜ Top"]), 1)
            r21 = t["2/1 (Tuttu | Oran)"]
            r12 = t["1/2 (Tuttu | Oran)"]
            sum_pct = round(float(t["2/1+1/2 %"]), 1)
            distance_21 = t.get("_distance_21")
            distance_12 = t.get("_distance_12")
            last_21_date = t.get("_last_21_date", "")
            last_12_date = t.get("_last_12_date", "")
            iyms4_distance_21 = t.get("_iyms4_distance_21")
            iyms4_distance_12 = t.get("_iyms4_distance_12")
            iyms4_last_21_date = t.get("_iyms4_last_21_date", "")
            iyms4_last_12_date = t.get("_iyms4_last_12_date", "")
            alarm = int(bool(t["_is_alert"]))
        else:
            kapanis_ms = prev["Kapanis_MS"]
            kapanis_au = prev.get("Kapanis_AÜ", t["2,5 A/Ü"])
            kapanis_saat = prev.get("Kapanis_Saat", now_str)
            ms_kiyas = prev.get("MS_Kiyas", t[ms_col])
            au_kiyas = prev.get("MS_AU_Kiyas", t[au_col])
            ms_n = prev.get("MS_n", int(t.get("_n_ms", t["n"])))
            ms_pct = prev.get("MS_Pct", round(float(t.get("_p_ms", 0.0)), 1))
            au_n = prev.get("MS_AU_n", _leading_int(t[au_col]))
            au_pct = prev.get("MS_AU_Pct", round(float(t["_p_au"]), 1) if t.get("_p_au") is not None else "")
            combo_txt = prev.get("MS_AU_KG_IY_Kiyas", t.get("_combo_txt", "–"))
            combo_n = prev.get("MS_AU_KG_IY_n", int(t.get("_n_combo", 0)))
            combo_pct = prev.get("MS_AU_KG_IY_Pct", round(float(t.get("_p_combo", 0.0)), 1) if t.get("_p_combo") is not None else "")
            iyms2_txt = prev.get("IYMS_2_Kiyas", t.get("_iyms2_txt", "–"))
            iyms2_n = prev.get("IYMS_2_n", int(t.get("_iyms2_n", 0)))
            iyms2_pct = prev.get("IYMS_2_Pct", round(float(t.get("_iyms2_pct", 0.0)), 1) if t.get("_iyms2_pct") is not None else "")
            iyms4_txt = prev.get("IYMS_4_Kiyas", t.get("_iyms4_txt", "–"))
            iyms4_n = prev.get("IYMS_4_n", int(t.get("_iyms4_n", 0)))
            iyms4_pct = prev.get("IYMS_4_Pct", round(float(t.get("_iyms4_pct", 0.0)), 1) if t.get("_iyms4_pct") is not None else "")
            kiyas_pct = prev.get("Kiyas_Pct", t["Kıyas %"])
            ms_au_top = prev.get("MS_AU_Toplam", round(float(t["MS+AÜ Top"]), 1))
            r21 = prev.get("2/1", t["2/1 (Tuttu | Oran)"])
            r12 = prev.get("1/2", t["1/2 (Tuttu | Oran)"])
            sum_pct = prev.get("2/1+1/2 %", round(float(t["2/1+1/2 %"]), 1))
            distance_21 = prev.get("Distance_21", t.get("_distance_21"))
            distance_12 = prev.get("Distance_12", t.get("_distance_12"))
            last_21_date = prev.get("Distance_21_Tarih", t.get("_last_21_date", ""))
            last_12_date = prev.get("Distance_12_Tarih", t.get("_last_12_date", ""))
            iyms4_distance_21 = prev.get("IYMS4_Distance_21", t.get("_iyms4_distance_21"))
            iyms4_distance_12 = prev.get("IYMS4_Distance_12", t.get("_iyms4_distance_12"))
            iyms4_last_21_date = prev.get("IYMS4_Distance_21_Tarih", t.get("_iyms4_last_21_date", ""))
            iyms4_last_12_date = prev.get("IYMS4_Distance_12_Tarih", t.get("_iyms4_last_12_date", ""))
            alarm = prev.get("Alarm", int(bool(t["_is_alert"])))

        # Yeni alanlar yalnız maç başlamadan kaydedilir. Eski loglara sonradan
        # profil/consensus doldurup backtest sızıntısı yaratma.
        if t.get("_pre_match"):
            consensus_saved = t.get("_consensus") or None
            profile_saved = t.get("_profile") or None
            odds9_saved = _profile_odds9(t.get("_odds9"))
            new_snapshot_time = now_str
        else:
            consensus_saved = prev.get("Consensus")
            profile_saved = prev.get("Profil")
            odds9_saved = prev.get("Profil_Odds9")
            new_snapshot_time = prev.get("Profil_Tarama_Saat", "")
        # Yeni Distance kayıtları yalnız başlama saati öncesi alınır.
        # Başlamış maçlarda var olan değer (0 dahil) korunur; eski kayda sonradan
        # Distance eklenmez. Boş değer, hesaplanamadı/kaydedilmedi anlamındadır.
        extra_distances = {}
        for prefix, item_prefix in (("MS_AU", "_au"), ("MS_AU_KG_IY", "_combo")):
            for direction in ("21", "12"):
                distance_key = f"{prefix}_Distance_{direction}"
                date_key = f"{distance_key}_Tarih"
                if t.get("_pre_match"):
                    value = t.get(f"{item_prefix}_distance_{direction}")
                    extra_distances[distance_key] = value if value is not None else ""
                    extra_distances[date_key] = t.get(f"{item_prefix}_last_{direction}_date", "") or ""
                else:
                    extra_distances[distance_key] = prev.get(distance_key, "")
                    extra_distances[date_key] = prev.get(date_key, "")

        existing[key] = {
            "Tarih": d_str,
            "Saat": str(t.get("_time", "")).strip(),
            "Kod": kod_s,
            "Maç": t["Maç"],
            "Lig": t.get("Lig", "") or prev.get("Lig", ""),
            "Tolerans": f"%{tol_pct}",
            "Alarm": alarm,
            "Acilis_MS": acilis_ms,
            "Kapanis_MS": kapanis_ms,
            "Kapanis_AÜ": kapanis_au,
            "Kapanis_Saat": kapanis_saat,
            "Son_Tarama": now_str,
            "MS_Kiyas": ms_kiyas,
            "MS_AU_Kiyas": au_kiyas,
            "MS_n": ms_n,
            "MS_Pct": ms_pct,
            "MS_AU_n": au_n,
            "MS_AU_Pct": au_pct,
            "MS_AU_KG_IY_Kiyas": combo_txt,
            "MS_AU_KG_IY_n": combo_n,
            "MS_AU_KG_IY_Pct": combo_pct,
            "IYMS_2_Kiyas": iyms2_txt,
            "IYMS_2_n": iyms2_n,
            "IYMS_2_Pct": iyms2_pct,
            "IYMS_4_Kiyas": iyms4_txt,
            "IYMS_4_n": iyms4_n,
            "IYMS_4_Pct": iyms4_pct,
            "Kiyas_Pct": kiyas_pct,
            "MS_AU_Toplam": ms_au_top,
            "2/1": r21,
            "1/2": r12,
            "2/1+1/2 %": sum_pct,
            "Distance_21": distance_21 if distance_21 is not None else "",
            "Distance_12": distance_12 if distance_12 is not None else "",
            "Distance_21_Tarih": last_21_date,
            "Distance_12_Tarih": last_12_date,
            "IYMS4_Distance_21": iyms4_distance_21 if iyms4_distance_21 is not None else "",
            "IYMS4_Distance_12": iyms4_distance_12 if iyms4_distance_12 is not None else "",
            "IYMS4_Distance_21_Tarih": iyms4_last_21_date,
            "IYMS4_Distance_12_Tarih": iyms4_last_12_date,
            **extra_distances,
            "Consensus": consensus_saved,
            "Korunma": t.get("_retention") if t.get("_pre_match") else prev.get("Korunma"),
            "Consensus_Yon": (consensus_saved or {}).get("direction"),
            "Consensus_Adet": (consensus_saved or {}).get("count"),
            "Consensus_Metin": (consensus_saved or {}).get("text"),
            "Profil": profile_saved,
            "Profil_5_DI": t.get("_di5") if t.get("_pre_match") else prev.get("Profil_5_DI"),
            "Profil_Metin": (profile_saved or {}).get("text"),
            "Profil_Versiyon": (profile_saved or {}).get("version"),
            "Profil_4_Eslesme": (profile_saved or {}).get("matched4"),
            "Profil_5_Eslesme": (profile_saved or {}).get("matched5"),
            "Profil_Odds9": odds9_saved,
            "Profil_Tarama_Saat": new_snapshot_time,
        }

    tmp = SCAN_LOG_FILE + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(existing, f, ensure_ascii=False, indent=2)
    os.replace(tmp, SCAN_LOG_FILE)
    print(f"📦 {SCAN_LOG_FILE} güncellendi ({len(existing)} kayıt).")


# ── ÇALIŞTIR ──────────────────────────────────────────────────────────────────
def main():
    github_get_json.cache_clear()
    now_tr = datetime.now(TR_TZ)
    now_str = now_tr.strftime("%Y-%m-%d %H:%M")
    tol = float(TOLERANS_YUZDE) / 100.0
    tol_pct = int(round(float(TOLERANS_YUZDE)))
    tol_lbl = f"%{tol_pct}"
    ms_col = f"MS {tol_lbl} (n|2/1/1/2|%)"
    au_col = f"MS+AÜ {tol_lbl} (n|2/1/1/2|%)"
    combo_col = f"MS+AÜ+KG+İY {tol_lbl} (n|2/1/1/2|%)"

    state = load_state()
    state["sent"] = prune_sent(state.get("sent", {}), now_tr)

    meta, kapanis_pool = load_archive()
    profile_catalog = get_profile_catalog(state, kapanis_pool, meta, now_tr)
    try:
        with open(SCAN_LOG_FILE, encoding="utf-8") as f:
            previous_scan = json.load(f)
        if not isinstance(previous_scan, dict):
            previous_scan = {}
    except (OSError, ValueError):
        previous_scan = {}

    print(f"Nesine bülteni çekiliyor ({TARIH_FILTRE})...")
    by_code, nesine_events = fetch_nesine_bulletin(filter_date=TARIH_FILTRE)
    by_code, events, used_fallback = merge_with_state_cache(nesine_events, state, filter_date=TARIH_FILTRE)

    if nesine_events:
        kaynak_adi = "Nesine + state önbellek" + (" + GitHub" if GITHUB_EKSIK_EKLE else "")
    elif used_fallback:
        kaynak_adi = "GitHub yedek (strouch/Oran-analiz) + state önbellek"
    else:
        kaynak_adi = "state önbellek"

    if GITHUB_LIG_ESLE and not GITHUB_EKSIK_EKLE and events:
        enrich_leagues_from_github(by_code, events)

    print(f"Kaynak: {kaynak_adi} | Taranan maç: {len(events)}")
    print("ℹ️ İY/MS odds9 arşiv eşleştirmesi: ±%2 ve ±%4 ayrı havuzlarda hesaplanacak (9 oran tam olmalı).")
    print("ℹ️ Distance: aynı benzer maç havuzunda son 2/1 ve 1/2 sonuçlarından sonra geçen benzer maç adedi hesaplanacak.")

    try:
        op_db = opening_sync(now_tr, events)
    except Exception as exc:
        print("Açılış arşivine yazılamadı, mevcut dosyalar korunuyor:", exc)
        op_db = {}
    op_history = sorted((r for r in op_db.values() if r.get("ft") and r.get("ht") and all(r["odds"])),
                        key=lambda r:(r["day"],r["time"],r["code"]),reverse=True)
    tarama = []
    for ev in events:
        od_raw = ev.get("odds") or {}
        has_ms = bool(od_raw.get("ms1") and od_raw.get("msx") and od_raw.get("ms2"))

        active_odds = {"ms1": od_raw.get("ms1"), "msx": od_raw.get("msx"), "ms2": od_raw.get("ms2")}
        if KULLAN_25_ALT and od_raw.get("a25"):
            active_odds["a25"] = od_raw["a25"]
        if KULLAN_25_UST and od_raw.get("u25"):
            active_odds["u25"] = od_raw["u25"]
        if KULLAN_KG:
            if od_raw.get("kgv"):
                active_odds["kgv"] = od_raw["kgv"]
            if od_raw.get("kgy"):
                active_odds["kgy"] = od_raw["kgy"]
        if KULLAN_IY:
            if od_raw.get("iy1"):
                active_odds["iy1"] = od_raw["iy1"]
            if od_raw.get("iyx"):
                active_odds["iyx"] = od_raw["iyx"]
            if od_raw.get("iy2"):
                active_odds["iy2"] = od_raw["iy2"]

        # MS 1/X/2 tamamlanmadıysa maçı listede tut; benzer maç analizi üretme.
        matched = filter_similar(kapanis_pool, active_odds, tol=tol, lig=LIG_FILTRE) if has_ms else []
        n, c21, c12, p21, p12 = calc_21_12(matched)

        # Tek MS havuzu; MS Distance yalnızca bu üç oranlı havuzdan hesaplanır.
        ms_only_odds = {"ms1": od_raw.get("ms1"), "msx": od_raw.get("msx"), "ms2": od_raw.get("ms2")}
        m_ms = filter_similar(kapanis_pool, ms_only_odds, tol=tol, lig=LIG_FILTRE) if has_ms else []
        n_ms, c21_ms, c12_ms, p21_ms, p12_ms = calc_21_12(m_ms)
        p_ms = (100.0 * (c21_ms + c12_ms) / n_ms) if n_ms else 0.0
        s_ms_kiyas = f"{n_ms} | {c21_ms}/{c12_ms} | %{p_ms:.1f}"
        distance_21, distance_12, last_21_date, last_12_date = calc_iyms_distances(m_ms)
        distance_21_txt = _distance_display(distance_21)
        distance_12_txt = _distance_display(distance_12)

        # MS + 2,5 A/Ü havuzu
        has_au = bool(has_ms and od_raw.get("a25") and od_raw.get("u25"))
        if has_au:
            ms_au_odds = {
                "ms1": od_raw["ms1"], "msx": od_raw["msx"], "ms2": od_raw["ms2"],
                "a25": od_raw["a25"], "u25": od_raw["u25"],
            }
            m_au = filter_similar(kapanis_pool, ms_au_odds, tol=tol, lig=LIG_FILTRE)
            n_au, c21_au, c12_au, _, _ = calc_21_12(m_au)
            p_au = (100.0 * (c21_au + c12_au) / n_au) if n_au else 0.0
            s_au_kiyas = f"{n_au} | {c21_au}/{c12_au} | %{p_au:.1f}"
            s_fark = f"%{p_ms:.1f} vs %{p_au:.1f} ({p_au - p_ms:+.1f}p)"
            ms_au_sum = p_ms + p_au
        else:
            m_au = []
            p_au = None
            s_au_kiyas = "–"
            s_fark = f"%{p_ms:.1f} vs –"
            ms_au_sum = p_ms

        au_distance_21, au_distance_12, au_last_21_date, au_last_12_date = calc_iyms_distances(m_au)

        # MS + 2,5 A/Ü + KG + İY 1/X/2: bu ayrı havuzda 10 oranın tamamı zorunludur.
        combo_keys = (
            "ms1", "msx", "ms2",
            "a25", "u25",
            "kgv", "kgy",
            "iy1", "iyx", "iy2",
        )
        combo_odds = {k: od_raw.get(k) for k in combo_keys}
        has_combo = all(
            combo_odds.get(k) is not None and 1.0 < float(combo_odds[k]) < 100.0
            for k in combo_keys
        )
        if has_combo:
            m_combo = filter_similar(kapanis_pool, combo_odds, tol=tol, lig=LIG_FILTRE)
            n_combo, c21_combo, c12_combo, p21_combo, p12_combo = calc_21_12(m_combo)
            p_combo = p21_combo + p12_combo
            s_combo_kiyas = f"{n_combo} | {c21_combo}/{c12_combo} | %{p_combo:.1f}"
            if p_au is not None:
                s_fark = (
                    f"%{p_ms:.1f} vs %{p_au:.1f} vs %{p_combo:.1f} "
                    f"(tam-MS {p_combo - p_ms:+.1f}p)"
                )
        else:
            m_combo = []
            n_combo = c21_combo = c12_combo = 0
            p21_combo = p12_combo = p_combo = None
            s_combo_kiyas = "–"

        # Tam havuz Distance yalnız JSON araştırma kaydında kullanılacak.
        combo_distance_21, combo_distance_12, combo_last_21_date, combo_last_12_date = calc_iyms_distances(m_combo)

        o9 = ev.get("odds9")
        if o9 and len(o9) == 9 and all(v and v > 0 for v in o9):
            inv_s = sum(1.0 / v for v in o9)
            or21, or12 = o9[IDX_21], o9[IDX_12]
            imp21 = (1.0 / or21) / inv_s * 100.0
            imp12 = (1.0 / or12) / inv_s * 100.0
            fark21 = p21 - imp21
            fark12 = p12 - imp12
            max_fark = max(fark21, fark12)
            s_21 = f"{c21} (%{p21:.1f}) | @{tr_f(or21)} (%{imp21:.1f}, {fark21:+.1f}p)"
            s_12 = f"{c12} (%{p12:.1f}) | @{tr_f(or12)} (%{imp12:.1f}, {fark12:+.1f}p)"
        else:
            max_fark = -999.0
            s_21 = f"{c21} (%{p21:.1f})"
            s_12 = f"{c12} (%{p12:.1f})"

        # Dokuz İY/MS oranının tamamıyla iki bağımsız geçmiş maç havuzu:
        # ±%2 ve ±%4. Arşivde oranlar IM[0:9] = satır[15:24] alanındadır.
        iyms2_matches = filter_similar_iyms(kapanis_pool, o9, tol=0.02, lig=LIG_FILTRE)
        iyms4_matches = filter_similar_iyms(kapanis_pool, o9, tol=0.04, lig=LIG_FILTRE)
        iyms2_txt, iyms2_n, iyms2_c21, iyms2_c12, iyms2_p21, iyms2_p12, iyms2_pct = format_iyms_comparison(iyms2_matches)
        iyms4_txt, iyms4_n, iyms4_c21, iyms4_c12, iyms4_p21, iyms4_p12, iyms4_pct = format_iyms_comparison(iyms4_matches)
        iyms4_distance_21, iyms4_distance_12, iyms4_last_21_date, iyms4_last_12_date = calc_iyms_distances(iyms4_matches)

        # Yeni katmanlar, mevcut is_alert/top/sıralamaya dokunmaz.
        # Başlamış veya saati belirsiz maç için geriye dönük sinyal üretme.
        pre_match = bool(ev.get("ko_dt") and ev["ko_dt"] > now_tr)
        if pre_match:
            retention = _retention(
                (n_ms, c21_ms, c12_ms),
                (n_au, c21_au, c12_au) if has_au else (0, 0, 0),
                (n_combo, c21_combo, c12_combo),
                (iyms4_n, iyms4_c21, iyms4_c12),
                (iyms2_n, iyms2_c21, iyms2_c12),
            )
            consensus = _consensus([
                ("MS", n_ms, c21_ms, c12_ms),
                ("MS+AÜ", n_au if has_au else 0, c21_au if has_au else 0, c12_au if has_au else 0),
                ("MS+AÜ+KG+İY", n_combo, c21_combo, c12_combo),
                ("İY/MS %4", iyms4_n, iyms4_c21, iyms4_c12),
            ])
            profile = match_profiles(profile_catalog, o9, ev.get("date", ""))
        else:
            key = f"{ev.get('date','')}|{ev.get('code') or _norm_team(ev.get('title',''))}"
            saved = previous_scan.get(key) or {}
            consensus = saved.get("Consensus") or {}
            retention = saved.get("Korunma") or {}
            profile = saved.get("Profil") or {}
        is_alert = (n_ms >= MIN_BENZER_MAC) and (p_ms >= MS_MIN_PCT)
        alert_key = f"{ev['date']}|{ev['code']}" if ev.get("code") else f"{ev['date']}|{_norm_team(ev['title'])}"

        tarama.append({
            "_opening": opening_models(opening_target(ev, op_db), op_history),
            "Tarih/Saat": f"{ev['date'][5:]} {ev['time']}" if ev.get("date") else ev.get("time", ""),
            "Durum": ev.get("durum", ""),
            "Kaynak": ev.get("kaynak", "Nesine"),
            "Son Oran": ev.get("son_gorulme", ""),
            "Kod": ev.get("code", ""),
            "Maç": ev.get("title", f"{ev.get('home', '')} - {ev.get('away', '')}"),
            "Lig": ev.get("lig", ""),
            "MS": f"{tr_f(od_raw.get('ms1'))} / {tr_f(od_raw.get('msx'))} / {tr_f(od_raw.get('ms2'))}",
            "2,5 A/Ü": f"{tr_f(od_raw.get('a25'))} / {tr_f(od_raw.get('u25'))}",
            "KG V/Y": f"{tr_f(od_raw.get('kgv'))} / {tr_f(od_raw.get('kgy'))}",
            "İY 1/X/2": f"{tr_f(od_raw.get('iy1'))} / {tr_f(od_raw.get('iyx'))} / {tr_f(od_raw.get('iy2'))}",
            "n": n,
            ms_col: s_ms_kiyas,
            au_col: s_au_kiyas,
            combo_col: s_combo_kiyas,
            IYMS_2_COL: iyms2_txt,
            IYMS_4_COL: iyms4_txt,
            "Kıyas %": s_fark,
            "MS+AÜ Top": round(ms_au_sum, 1),
            "2/1 (Tuttu | Oran)": s_21,
            "1/2 (Tuttu | Oran)": s_12,
            "2/1+1/2 %": round(p21 + p12, 1),
            "Distance 2/1": distance_21_txt,
            "Distance 1/2": distance_12_txt,
            "_distance_21": distance_21,
            "_distance_12": distance_12,
            "_last_21_date": last_21_date,
            "_last_12_date": last_12_date,
            "_au_distance_21": au_distance_21,
            "_au_distance_12": au_distance_12,
            "_au_last_21_date": au_last_21_date,
            "_au_last_12_date": au_last_12_date,
            "_combo_distance_21": combo_distance_21,
            "_combo_distance_12": combo_distance_12,
            "_combo_last_21_date": combo_last_21_date,
            "_combo_last_12_date": combo_last_12_date,
            "_iyms4_distance_21": iyms4_distance_21,
            "_iyms4_distance_12": iyms4_distance_12,
            "_iyms4_last_21_date": iyms4_last_21_date,
            "_iyms4_last_12_date": iyms4_last_12_date,
            "_ms_au_sum": ms_au_sum,
            "_max_fark": max_fark,
            "_n_ms": n_ms,
            "_p_ms": p_ms,
            "_p_au": p_au,
            "_n_combo": n_combo,
            "_p_combo": p_combo,
            "_combo_txt": s_combo_kiyas,
            "_matched_combo": m_combo,
            "_iyms2_txt": iyms2_txt,
            "_iyms2_n": iyms2_n,
            "_iyms2_c21": iyms2_c21,
            "_iyms2_c12": iyms2_c12,
            "_iyms2_pct": iyms2_pct if iyms2_n else None,
            "_iyms4_txt": iyms4_txt,
            "_iyms4_n": iyms4_n,
            "_iyms4_c21": iyms4_c21,
            "_iyms4_c12": iyms4_c12,
            "_iyms4_pct": iyms4_pct if iyms4_n else None,
            "_matched_iyms2": iyms2_matches,
            "_matched_iyms4": iyms4_matches,
            CONSENSUS_COL: consensus.get("text", "–"),
            PROFILE_COL: profile.get("text", "–"),
            "_consensus": consensus,
            "_retention": retention,
            "_profile": profile,
            "_di5": profile5_di(profile, o9) if pre_match else saved.get("Profil_5_DI"),
            "_pre_match": pre_match,
            "_is_alert": is_alert,
            "_alert_key": alert_key,
            "_odds": active_odds,
            "_odds9": o9,
            "_matched": matched,
            "_date": ev.get("date", ""),
            "_time": ev.get("time", ""),
            "_ko_iso": ev["ko_dt"].isoformat() if ev.get("ko_dt") else "",
        })

    def _sort_key(z):
        if SIRALA_BY == "MAX_FARK_PUAN":
            return (z["_max_fark"], z["_ms_au_sum"], z["2/1+1/2 %"], z["n"])
        if SIRALA_BY == "TOPLAM_YUZDE":
            return (z["2/1+1/2 %"], z["_max_fark"], z["n"])
        return (z["_ms_au_sum"], z["2/1+1/2 %"], z["n"])

    # Bütün bülten maçları gösterilir. Minimum örneklem yalnızca alarm koşuludur.
    liste = list(tarama)
    liste.sort(key=_sort_key, reverse=True)

    alert_all = sorted([t for t in tarama if t["_is_alert"]], key=_sort_key, reverse=True)
    to_send = alert_all if FORCE_SEND else [t for t in alert_all if t["_alert_key"] not in state["sent"]]

    if to_send:
        msg = build_telegram_message(to_send, now_tr, kaynak_adi, tol_lbl, FORCE_SEND)
        send_telegram_html(msg)
        for t in to_send:
            state["sent"][t["_alert_key"]] = {
                "ts": now_str,
                "title": t["Maç"],
                "p_ms": round(t["_p_ms"], 1),
                "p_au": round(t["_p_au"], 1) if t["_p_au"] is not None else None,
            }
        print(f"✅ Telegram'a {len(to_send)} maç gönderildi.")
    else:
        print(f"ℹ️ Gönderilecek yeni alarm yok (toplam aday: {len(alert_all)}, min MS {tol_lbl}: %{MS_MIN_PCT:.1f}).")

    show_lig = bool(GITHUB_LIG_ESLE or any(x.get("Lig") for x in liste))
    readme_md = build_readme_markdown(
        now_tr=now_tr,
        kaynak_adi=kaynak_adi,
        meta=meta,
        archive_len=len(kapanis_pool),
        total_events=len(events),
        liste=liste,
        alert_all=alert_all,
        tol_lbl=tol_lbl,
        ms_col=ms_col,
        au_col=au_col,
        show_lig=show_lig,
        sent_count_new=len(to_send),
    )
    with open(README_FILE, "w", encoding="utf-8") as f:
        f.write(readme_md)
    print(f"📝 {README_FILE} güncellendi ({len(liste)} satır).")

    pages_html = build_pages_html(
        now_tr=now_tr,
        kaynak_adi=kaynak_adi,
        meta=meta,
        archive_len=len(kapanis_pool),
        total_events=len(events),
        liste=liste,
        alert_all=alert_all,
        tol_lbl=tol_lbl,
        ms_col=ms_col,
        au_col=au_col,
        sent_count_new=len(to_send),
    )
    pages_dir = os.path.dirname(PAGES_FILE)
    if pages_dir:
        os.makedirs(pages_dir, exist_ok=True)
    with open(PAGES_FILE, "w", encoding="utf-8") as f:
        f.write(pages_html)
    print(f"🌐 {PAGES_FILE} güncellendi ({len(liste)} satır).")

    state["last_run"] = now_str
    save_scan_log(liste, now_tr, tol_pct, ms_col, au_col)
    save_state(state)


# Strouch günlük dosyaları, 04.12.2026–02.01.2027. Yalnızca veri, ağ erişimi gerekmez.
def opening_seed():
    return [
        {'day': '2026-12-04', 'time': '20:00', 'code': '3347951', 'home': 'Galatasaray', 'away': 'Rizespor', 'league': 'Türkiye Süper Ligi', 'odds': [1.19, 5.04, 6.13, 2.84, 1.17, 1.37, 2.11, 1.54, 2.67, 5.58], 'ht': '2-0', 'ft': '3-2'},
        {'day': '2026-12-04', 'time': '20:30', 'code': '3351865', 'home': 'A. Bielefeld', 'away': 'D. Dresden', 'league': 'Almanya Bundesliga 2', 'odds': [1.65, 3.34, 3.36, 1.88, 1.49, 1.46, 1.95, 2.16, 2.09, 3.82], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-04', 'time': '20:30', 'code': '3353742', 'home': 'E. Cottbus', 'away': 'Osnabrück', 'league': 'Almanya Bundesliga 2', 'odds': [2.24, 3.21, 2.26, 2.01, 1.42, 1.35, 2.17, 2.74, 2.11, 2.76], 'ht': '1-1', 'ft': '2-1'},
        {'day': '2026-12-04', 'time': '21:00', 'code': '3355819', 'home': 'Leixoes', 'away': 'CD Feirense', 'league': 'Portekiz 2. Lig', 'odds': [1.46, 3.13, 4.15, 1.5, 1.72, 1.69, 1.52, 1.97, 1.9, 4.67], 'ht': '0-0', 'ft': '0-1'},
        {'day': '2026-12-04', 'time': '22:00', 'code': '3348203', 'home': 'RFC Liege', 'away': 'KSC Lokeren Temse', 'league': 'Belçika 2. Lig, İlk Etap', 'odds': [2.71, 3.22, 1.76, 2.2, 1.26, 1.23, 2.28, 3.07, 2.17, 2.17], 'ht': '1-0', 'ft': '2-1'},
        {'day': '2026-12-04', 'time': '22:00', 'code': '3349008', 'home': 'KAA Gent II', 'away': 'Excelsior V.', 'league': 'Belçika 2. Lig, İlk Etap', 'odds': [2.28, 3.06, 2.08, 2.02, 1.33, 1.27, 2.18, 2.7, 2.08, 2.51], 'ht': '2-0', 'ft': '2-3'},
        {'day': '2026-12-04', 'time': '22:00', 'code': '3347723', 'home': 'Dijon', 'away': 'Sochaux', 'league': 'Fransa Ligue 2', 'odds': [1.65, 3.19, 3.57, 1.8, 1.54, 1.48, 1.9, 2.14, 2.08, 3.99], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-04', 'time': '22:00', 'code': '3348579', 'home': 'Grenoble', 'away': 'Guingamp', 'league': 'Fransa Ligue 2', 'odds': [2.82, 3.02, 1.94, 1.66, 1.66, 1.53, 1.84, 3.41, 1.96, 2.51], 'ht': '1-2', 'ft': '1-2'},
        {'day': '2026-12-04', 'time': '22:00', 'code': '3348624', 'home': 'Clermont', 'away': 'Metz', 'league': 'Fransa Ligue 2', 'odds': [2.83, 2.92, 1.98, 1.72, 1.62, 1.47, 1.91, 3.34, 1.99, 2.5], 'ht': '0-1', 'ft': '0-3'},
        {'day': '2026-12-04', 'time': '22:00', 'code': '3348674', 'home': 'Annecy', 'away': 'Stade Laval.', 'league': 'Fransa Ligue 2', 'odds': [1.95, 2.98, 2.84, 1.69, 1.64, 1.5, 1.87, 2.5, 1.97, 3.4], 'ht': '1-1', 'ft': '3-3'},
        {'day': '2026-12-04', 'time': '22:00', 'code': '3349036', 'home': 'US Boulogne', 'away': 'Pau', 'league': 'Fransa Ligue 2', 'odds': [2.04, 2.87, 2.75, 1.46, 1.95, 1.71, 1.63, 2.73, 1.83, 3.49], 'ht': '3-2', 'ft': '4-3'},
        {'day': '2026-12-04', 'time': '22:00', 'code': '3353369', 'home': 'Montpellier', 'away': 'Nantes', 'league': 'Fransa Ligue 2', 'odds': [2.32, 2.92, 2.33, 1.63, 1.7, 1.53, 1.84, 2.92, 1.93, 2.93], 'ht': '0-1', 'ft': '1-1'},
        {'day': '2026-12-04', 'time': '22:00', 'code': '3347874', 'home': 'TOP Oss', 'away': 'Almere City', 'league': 'Hollanda 1. Lig', 'odds': [3.68, 3.68, 1.42, 2.35, 1.22, 1.26, 2.19, 3.86, 2.29, 1.81], 'ht': '1-0', 'ft': '2-0'},
        {'day': '2026-12-04', 'time': '22:00', 'code': '3348074', 'home': 'Maastricht', 'away': 'Dordrecht', 'league': 'Hollanda 1. Lig', 'odds': [1.78, 3.04, 2.81, 1.78, 1.46, 1.38, 1.91, 2.26, 2.0, 3.28], 'ht': '0-2', 'ft': '0-2'},
        {'day': '2026-12-04', 'time': '22:00', 'code': '3348810', 'home': 'Helmond', 'away': 'Jong Utrecht', 'league': 'Hollanda 1. Lig', 'odds': [1.99, 3.18, 2.32, 2.26, 1.24, 1.21, 2.38, 2.39, 2.17, 2.71], 'ht': '1-0', 'ft': '3-1'},
        {'day': '2026-12-04', 'time': '22:00', 'code': '3347878', 'home': 'Waalwijk', 'away': 'Jong AZ Alkmaar', 'league': 'Hollanda 1. Lig', 'odds': [1.38, 3.86, 3.82, 2.67, 1.15, 1.21, 2.37, 1.74, 2.4, 3.88], 'ht': '2-0', 'ft': '4-0'},
        {'day': '2026-12-04', 'time': '22:00', 'code': '3348801', 'home': 'Vitesse', 'away': 'VVV Venlo', 'league': 'Hollanda 1. Lig', 'odds': [1.89, 3.15, 2.5, 1.98, 1.35, 1.29, 2.1, 2.36, 2.07, 2.95], 'ht': '0-1', 'ft': '2-3'},
        {'day': '2026-12-04', 'time': '22:00', 'code': '3349089', 'home': 'Telstar', 'away': 'Groningen', 'league': 'Hollanda Eredivisie', 'odds': [2.64, 3.34, 1.91, 2.26, 1.32, 1.28, 2.38, 3.06, 2.21, 2.37], 'ht': '0-1', 'ft': '1-1'},
        {'day': '2026-12-04', 'time': '22:30', 'code': '3348835', 'home': 'AC Pisa', 'away': 'Sampdoria', 'league': 'İtalya Serie B', 'odds': [1.7, 3.04, 3.54, 1.62, 1.71, 1.59, 1.75, 2.23, 1.97, 4.06], 'ht': '0-0', 'ft': '2-0'},
        {'day': '2026-12-04', 'time': '22:45', 'code': '3347881', 'home': 'Toulouse', 'away': 'PSG', 'league': 'Fransa Ligue 1', 'odds': [5.15, 4.39, 1.29, 2.45, 1.26, 1.4, 2.06, 5.02, 2.47, 1.67], 'ht': '0-2', 'ft': '0-2'},
        {'day': '2026-12-04', 'time': '22:45', 'code': '3349242', 'home': 'Bologna', 'away': 'AS Roma', 'league': 'İtalya Serie A', 'odds': [4.1, 3.58, 1.47, 1.92, 1.47, 1.49, 1.89, 4.42, 2.17, 1.95], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-04', 'time': '23:00', 'code': '3349092', 'home': 'Sheffield Utd', 'away': 'West Ham', 'league': 'İngiltere Championship', 'odds': [2.79, 3.07, 1.94, 1.67, 1.65, 1.52, 1.84, 3.39, 1.96, 2.52], 'ht': '1-0', 'ft': '1-1'},
        {'day': '2026-12-04', 'time': '23:00', 'code': '3357015', 'home': 'Alaves', 'away': 'Espanyol', 'league': 'İspanya La Liga', 'odds': [1.7, 3.02, 3.55, 1.52, 1.84, 1.7, 1.64, 2.29, 1.9, 4.19], 'ht': '1-1', 'ft': '2-2'},
        {'day': '2026-12-05', 'time': '07:00', 'code': '3351899', 'home': 'JEF Utd', 'away': 'Kashima', 'league': 'Japonya J Ligi', 'odds': [4.49, 3.49, 1.45, 1.78, 1.57, 1.59, 1.75, 4.8, 2.12, 1.92], 'ht': '1-1', 'ft': '3-2'},
        {'day': '2026-12-05', 'time': '08:00', 'code': '3353172', 'home': 'Urawa Red', 'away': 'Nagoya', 'league': 'Japonya J Ligi', 'odds': [1.93, 3.2, 2.7, 1.96, 1.45, 1.37, 2.11, 2.44, 2.1, 3.19], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-05', 'time': '08:00', 'code': '3353485', 'home': 'Tokyo Verdy', 'away': 'Kyoto Sanga', 'league': 'Japonya J Ligi', 'odds': [2.42, 2.83, 2.31, 1.41, 2.02, 1.74, 1.59, 3.17, 1.79, 3.05], 'ht': '0-0', 'ft': '1-0'},
        {'day': '2026-12-05', 'time': '09:00', 'code': '3352106', 'home': 'Cerezo Osaka', 'away': 'M. Hollyhock', 'league': 'Japonya J Ligi', 'odds': [1.64, 3.33, 3.44, 1.83, 1.53, 1.48, 1.9, 2.16, 2.08, 3.92], 'ht': '0-0', 'ft': '1-1'},
        {'day': '2026-12-05', 'time': '09:00', 'code': '3353672', 'home': 'V Varen', 'away': 'Shimizu', 'league': 'Japonya J Ligi', 'odds': [2.38, 2.89, 2.3, 1.5, 1.87, 1.65, 1.69, 3.07, 1.85, 2.98], 'ht': '0-0', 'ft': '2-2'},
        {'day': '2026-12-05', 'time': '11:40', 'code': '3352922', 'home': 'W. S. Wanderers', 'away': 'Perth Glory', 'league': 'Avustralya A-Ligi', 'odds': [1.37, 4.06, 4.46, 2.4, 1.28, 1.36, 2.14, 1.78, 2.39, 4.53], 'ht': '0-0', 'ft': '1-0'},
        {'day': '2026-12-05', 'time': '13:30', 'code': '3353581', 'home': 'Konyaspor', 'away': 'Gaziantep FK', 'league': 'Türkiye Süper Ligi', 'odds': [1.69, 3.18, 3.39, 1.72, 1.62, 1.53, 1.82, 2.23, 2.02, 3.92], 'ht': '0-0', 'ft': '2-0'},
        {'day': '2026-12-05', 'time': '14:00', 'code': '3355528', 'home': 'Porto B', 'away': 'Academica', 'league': 'Portekiz 2. Lig', 'odds': [2.38, 2.86, 2.09, 1.57, 1.64, 1.48, 1.74, 2.97, 1.86, 2.68], 'ht': '1-0', 'ft': '2-3'},
        {'day': '2026-12-05', 'time': '14:00', 'code': '3356181', 'home': 'Tondela', 'away': 'Penafiel', 'league': 'Portekiz 2. Lig', 'odds': [1.6, 2.92, 3.54, 1.47, 1.78, 1.65, 1.55, 2.15, 1.84, 4.15], 'ht': '1-1', 'ft': '1-1'},
        {'day': '2026-12-05', 'time': '15:00', 'code': '3352048', 'home': 'Nürnberg', 'away': 'Bochum', 'league': 'Almanya Bundesliga 2', 'odds': [1.9, 3.18, 2.76, 1.98, 1.43, 1.36, 2.14, 2.39, 2.11, 3.22], 'ht': '0-2', 'ft': '1-3'},
        {'day': '2026-12-05', 'time': '15:00', 'code': '3352665', 'home': 'Karlsruhe', 'away': 'Holstein Kiel', 'league': 'Almanya Bundesliga 2', 'odds': [2.36, 3.18, 2.16, 2.02, 1.41, 1.34, 2.2, 2.85, 2.12, 2.65], 'ht': '0-1', 'ft': '0-1'},
        {'day': '2026-12-05', 'time': '15:00', 'code': '3353753', 'home': 'Kaiserslautern', 'away': 'G. Furth', 'league': 'Almanya Bundesliga 2', 'odds': [1.69, 3.28, 3.29, 1.9, 1.47, 1.43, 2.0, 2.18, 2.1, 3.73], 'ht': '1-1', 'ft': '3-2'},
        {'day': '2026-12-05', 'time': '15:30', 'code': '3351985', 'home': 'Watford', 'away': 'Millwall', 'league': 'İngiltere Championship', 'odds': [2.56, 3.06, 2.07, 1.74, 1.59, 1.47, 1.92, 3.13, 1.99, 2.63], 'ht': '1-0', 'ft': '1-2'},
        {'day': '2026-12-05', 'time': '15:30', 'code': '3352011', 'home': 'Bolton', 'away': 'Blackburn R.', 'league': 'İngiltere Championship', 'odds': [2.02, 3.25, 2.5, 1.9, 1.47, 1.4, 2.06, 2.57, 2.07, 3.05], 'ht': '3-0', 'ft': '3-1'},
        {'day': '2026-12-05', 'time': '15:30', 'code': '3352359', 'home': 'Bristol City', 'away': 'Swansea City', 'league': 'İngiltere Championship', 'odds': [2.23, 2.98, 2.39, 1.66, 1.66, 1.51, 1.86, 2.83, 1.95, 2.99], 'ht': '1-2', 'ft': '2-4'},
        {'day': '2026-12-05', 'time': '15:30', 'code': '3353585', 'home': 'Middlesbrough', 'away': 'Derby County', 'league': 'İngiltere Championship', 'odds': [1.09, 5.7, 9.39, 2.39, 1.28, 1.69, 1.64, 1.42, 2.69, 7.87], 'ht': '0-1', 'ft': '1-1'},
        {'day': '2026-12-05', 'time': '15:30', 'code': '3352735', 'home': 'Chelsea', 'away': 'Liverpool', 'league': 'İngiltere Premier Lig', 'odds': [2.86, 3.34, 1.81, 2.26, 1.32, 1.29, 2.36, 3.24, 2.23, 2.26], 'ht': '1-0', 'ft': '3-0'},
        {'day': '2026-12-05', 'time': '16:00', 'code': '3352077', 'home': 'Dunkerque', 'away': 'Red Star', 'league': 'Fransa Ligue 2', 'odds': [2.47, 2.94, 2.2, 1.82, 1.53, 1.41, 2.03, 2.96, 2.03, 2.69], 'ht': '0-2', 'ft': '3-2'},
        {'day': '2026-12-05', 'time': '16:00', 'code': '3355682', 'home': 'Manisa FK', 'away': 'Bandırmaspor', 'league': 'Türkiye 1. Lig', 'odds': [1.94, 2.96, 2.54, 1.72, 1.51, 1.4, 1.87, 2.45, 1.95, 3.05], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-05', 'time': '16:00', 'code': '3353800', 'home': 'Amed Sportif', 'away': 'Alanyaspor', 'league': 'Türkiye Süper Ligi', 'odds': [1.34, 3.82, 5.23, 1.76, 1.58, 1.7, 1.64, 1.81, 2.15, 5.46], 'ht': '0-1', 'ft': '1-1'},
        {'day': '2026-12-05', 'time': '16:00', 'code': '3356791', 'home': 'R. Sociedad B', 'away': 'Leganes', 'league': 'İspanya 2. Lig', 'odds': [1.96, 3.08, 2.74, 1.79, 1.55, 1.44, 1.96, 2.49, 2.02, 3.28], 'ht': '2-0', 'ft': '2-0'},
        {'day': '2026-12-05', 'time': '16:00', 'code': '3356966', 'home': 'Santander', 'away': 'Dep. La Coruna', 'league': 'İspanya La Liga', 'odds': [2.02, 3.28, 2.5, 2.2, 1.34, 1.29, 2.34, 2.49, 2.19, 2.93], 'ht': '1-1', 'ft': '1-2'},
        {'day': '2026-12-05', 'time': '17:00', 'code': '3353561', 'home': 'AC Monza', 'away': 'Como 1907', 'league': 'İtalya Serie A', 'odds': [6.07, 4.53, 1.23, 2.26, 1.32, 1.52, 1.84, 5.75, 2.45, 1.61], 'ht': '1-0', 'ft': '2-0'},
        {'day': '2026-12-05', 'time': '17:00', 'code': '3352358', 'home': 'Mantova 1911', 'away': 'Ascoli', 'league': 'İtalya Serie B', 'odds': [1.78, 3.19, 3.09, 1.95, 1.46, 1.39, 2.08, 2.26, 2.12, 3.52], 'ht': '2-2', 'ft': '2-2'},
        {'day': '2026-12-05', 'time': '17:00', 'code': '3352422', 'home': 'AC Cesena', 'away': 'Carrarese C. 1908', 'league': 'İtalya Serie B', 'odds': [2.11, 2.8, 2.7, 1.56, 1.78, 1.57, 1.78, 2.69, 1.9, 3.29], 'ht': '0-2', 'ft': '0-2'},
        {'day': '2026-12-05', 'time': '17:00', 'code': '3353146', 'home': 'Modena', 'away': 'SS Arezzo', 'league': 'İtalya Serie B', 'odds': [1.24, 4.13, 6.43, 1.83, 1.53, 1.75, 1.59, 1.66, 2.26, 6.29], 'ht': '1-0', 'ft': '3-0'},
        {'day': '2026-12-05', 'time': '17:30', 'code': '3352087', 'home': 'Freiburg', 'away': 'Hoffenheim', 'league': 'Almanya Bundesliga', 'odds': [1.62, 3.5, 3.35, 2.2, 1.34, 1.34, 2.21, 2.08, 2.23, 3.7], 'ht': '1-1', 'ft': '1-1'},
        {'day': '2026-12-05', 'time': '17:30', 'code': '3352392', 'home': 'Leipzig', 'away': 'Mainz', 'league': 'Almanya Bundesliga', 'odds': [1.33, 4.42, 4.48, 3.05, 1.15, 1.24, 2.51, 1.7, 2.6, 4.38], 'ht': '1-1', 'ft': '1-3'},
        {'day': '2026-12-05', 'time': '17:30', 'code': '3352680', 'home': 'Union Berlin', 'away': 'Hamburg', 'league': 'Almanya Bundesliga', 'odds': [2.14, 3.03, 2.47, 1.77, 1.58, 1.45, 1.96, 2.7, 2.01, 3.02], 'ht': '1-1', 'ft': '1-2'},
        {'day': '2026-12-05', 'time': '17:30', 'code': '3353045', 'home': 'B. Leverkusen', 'away': "M'gladbach", 'league': 'Almanya Bundesliga', 'odds': [1.11, 5.81, 7.6, 3.08, 1.14, 1.41, 2.03, 1.44, 2.85, 6.44], 'ht': '0-1', 'ft': '3-1'},
        {'day': '2026-12-05', 'time': '17:30', 'code': '3353712', 'home': 'Augsburg', 'away': 'Köln', 'league': 'Almanya Bundesliga', 'odds': [1.81, 3.45, 2.79, 2.42, 1.27, 1.25, 2.48, 2.25, 2.27, 3.16], 'ht': '0-0', 'ft': '2-0'},
        {'day': '2026-12-05', 'time': '18:00', 'code': '3352710', 'home': 'J. KRC Genk U23', 'away': 'Francs Borains', 'league': 'Belçika 2. Lig, İlk Etap', 'odds': [2.37, 3.1, 1.99, 2.08, 1.3, 1.25, 2.22, 2.78, 2.11, 2.42], 'ht': '2-2', 'ft': '2-2'},
        {'day': '2026-12-05', 'time': '18:00', 'code': '3352788', 'home': 'Lierse K.', 'away': 'Sporting Hasselt', 'league': 'Belçika 2. Lig, İlk Etap', 'odds': [2.58, 3.2, 1.83, 2.11, 1.29, 1.26, 2.21, 2.98, 2.13, 2.26], 'ht': '1-1', 'ft': '3-2'},
        {'day': '2026-12-05', 'time': '18:00', 'code': '3352250', 'home': 'Charlton', 'away': 'Birmingham', 'league': 'İngiltere Championship', 'odds': [3.47, 3.13, 1.68, 1.65, 1.67, 1.58, 1.76, 4.02, 1.98, 2.23], 'ht': '1-1', 'ft': '2-1'},
        {'day': '2026-12-05', 'time': '18:00', 'code': '3352764', 'home': 'Portsmouth', 'away': 'W. Bromwich', 'league': 'İngiltere Championship', 'odds': [2.76, 2.92, 2.02, 1.53, 1.83, 1.63, 1.71, 3.44, 1.87, 2.65], 'ht': '0-1', 'ft': '0-2'},
        {'day': '2026-12-05', 'time': '18:00', 'code': '3352772', 'home': 'Cardiff City', 'away': 'Lincoln City', 'league': 'İngiltere Championship', 'odds': [1.48, 3.81, 3.78, 2.3, 1.3, 1.35, 2.19, 1.93, 2.3, 4.05], 'ht': '3-0', 'ft': '3-2'},
        {'day': '2026-12-05', 'time': '18:00', 'code': '3352981', 'home': 'Norwich City', 'away': 'Wrexham', 'league': 'İngiltere Championship', 'odds': [1.56, 3.4, 3.74, 1.78, 1.56, 1.53, 1.82, 2.08, 2.07, 4.22], 'ht': '0-0', 'ft': '1-1'},
        {'day': '2026-12-05', 'time': '18:00', 'code': '3353072', 'home': 'Wolverhampton', 'away': 'Southampton', 'league': 'İngiltere Championship', 'odds': [1.6, 3.36, 3.59, 1.82, 1.53, 1.5, 1.87, 2.11, 2.08, 4.06], 'ht': '2-0', 'ft': '4-1'},
        {'day': '2026-12-05', 'time': '18:00', 'code': '3353347', 'home': 'Stoke City', 'away': 'QPR', 'league': 'İngiltere Championship', 'odds': [2.14, 2.94, 2.54, 1.54, 1.81, 1.61, 1.72, 2.8, 1.88, 3.22], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-05', 'time': '18:00', 'code': '3352061', 'home': 'Leeds Utd', 'away': 'Ipswich Town', 'league': 'İngiltere Premier Lig', 'odds': [1.28, 4.13, 5.75, 1.9, 1.47, 1.65, 1.68, 1.71, 2.26, 5.75], 'ht': '1-0', 'ft': '2-1'},
        {'day': '2026-12-05', 'time': '18:00', 'code': '3352498', 'home': 'Bournemouth', 'away': 'Hull City', 'league': 'İngiltere Premier Lig', 'odds': [1.22, 4.53, 6.35, 2.08, 1.39, 1.62, 1.72, 1.62, 2.38, 6.08], 'ht': '0-1', 'ft': '0-2'},
        {'day': '2026-12-05', 'time': '18:00', 'code': '3353359', 'home': 'Aston Villa', 'away': 'Crystal Palace', 'league': 'İngiltere Premier Lig', 'odds': [1.47, 3.65, 4.0, 2.11, 1.37, 1.41, 2.04, 1.92, 2.25, 4.26], 'ht': '0-3', 'ft': '3-3'},
        {'day': '2026-12-05', 'time': '18:00', 'code': '3353362', 'home': 'Man. Utd', 'away': 'Coventry', 'league': 'İngiltere Premier Lig', 'odds': [1.29, 4.35, 5.22, 2.38, 1.29, 1.42, 2.01, 1.68, 2.44, 5.1], 'ht': '3-0', 'ft': '3-1'},
        {'day': '2026-12-05', 'time': '18:00', 'code': '3351971', 'home': 'Dundee', 'away': 'Falkirk', 'league': 'İskoçya Premiership', 'odds': [2.44, 3.29, 2.05, 2.05, 1.41, 1.34, 2.2, 2.95, 2.13, 2.56], 'ht': '0-0', 'ft': '1-0'},
        {'day': '2026-12-05', 'time': '18:00', 'code': '3352191', 'home': 'Motherwell', 'away': 'Kilmarnock', 'league': 'İskoçya Premiership', 'odds': [1.57, 3.63, 3.49, 2.29, 1.3, 1.32, 2.25, 2.01, 2.27, 3.79], 'ht': '0-1', 'ft': '0-1'},
        {'day': '2026-12-05', 'time': '18:00', 'code': '3353620', 'home': 'Aberdeen', 'away': 'Dundee Utd', 'league': 'İskoçya Premiership', 'odds': [1.96, 3.4, 2.51, 2.19, 1.35, 1.3, 2.31, 2.46, 2.18, 2.98], 'ht': '1-0', 'ft': '1-2'},
        {'day': '2026-12-05', 'time': '18:00', 'code': '3352285', 'home': 'Celtic', 'away': 'St. Johnstone', 'league': 'İskoçya Premiership', 'odds': [1.05, 6.53, 10.5, 2.78, 1.19, 1.63, 1.7, 1.35, 2.9, 8.31], 'ht': '0-0', 'ft': '5-1'},
        {'day': '2026-12-05', 'time': '18:15', 'code': '3356866', 'home': 'CE Sabadell', 'away': 'Eibar', 'league': 'İspanya 2. Lig', 'odds': [2.09, 2.85, 2.69, 1.43, 1.99, 1.73, 1.6, 2.8, 1.8, 3.46], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-05', 'time': '18:15', 'code': '3357058', 'home': 'Vallecano', 'away': 'Levante', 'league': 'İspanya La Liga', 'odds': [1.57, 3.35, 3.77, 1.86, 1.51, 1.48, 1.9, 2.05, 2.11, 4.16], 'ht': '1-0', 'ft': '2-1'},
        {'day': '2026-12-05', 'time': '18:30', 'code': '3351957', 'home': 'Willem II', 'away': 'Feyenoord', 'league': 'Hollanda Eredivisie', 'odds': [10.25, 6.47, 1.05, 2.89, 1.17, 1.58, 1.76, 8.07, 2.93, 1.35], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-05', 'time': '19:00', 'code': '3355945', 'home': 'İstanbulspor', 'away': 'Ümraniyespor', 'league': 'Türkiye 1. Lig', 'odds': [2.36, 2.85, 2.12, 1.57, 1.64, 1.48, 1.74, 2.94, 1.87, 2.69], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-05', 'time': '19:00', 'code': '3352483', 'home': 'Başakşehir', 'away': 'Fenerbahçe', 'league': 'Türkiye Süper Ligi', 'odds': [3.13, 3.51, 1.68, 2.29, 1.3, 1.3, 2.32, 3.49, 2.26, 2.13], 'ht': '1-0', 'ft': '2-2'},
        {'day': '2026-12-05', 'time': '19:15', 'code': '3352029', 'home': 'Lille', 'away': 'Auxerre', 'league': 'Fransa Ligue 1', 'odds': [1.33, 3.78, 5.39, 1.7, 1.64, 1.76, 1.58, 1.81, 2.12, 5.65], 'ht': '0-1', 'ft': '1-1'},
        {'day': '2026-12-05', 'time': '19:15', 'code': '3352835', 'home': 'Padova', 'away': 'LR Vicenza V.', 'league': 'İtalya Serie B', 'odds': [2.06, 2.85, 2.75, 1.58, 1.76, 1.56, 1.78, 2.63, 1.91, 3.34], 'ht': '0-1', 'ft': '1-1'},
        {'day': '2026-12-05', 'time': '20:00', 'code': '3352662', 'home': 'Frosinone', 'away': 'Inter', 'league': 'İtalya Serie A', 'odds': [4.7, 4.66, 1.29, 3.44, 1.1, 1.21, 2.67, 4.47, 2.71, 1.65], 'ht': '4-1', 'ft': '4-4'},
        {'day': '2026-12-05', 'time': '20:30', 'code': '3353503', 'home': 'E. Frankfurt', 'away': 'Werder Bremen', 'league': 'Almanya Bundesliga', 'odds': [1.81, 3.45, 2.79, 2.52, 1.24, 1.23, 2.57, 2.23, 2.31, 3.13], 'ht': '1-1', 'ft': '2-1'},
        {'day': '2026-12-05', 'time': '20:30', 'code': '3352289', 'home': 'Nottingham F.', 'away': 'Brighton', 'league': 'İngiltere Premier Lig', 'odds': [2.44, 2.99, 2.18, 1.74, 1.59, 1.46, 1.94, 3.0, 1.99, 2.74], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-05', 'time': '20:30', 'code': '3353529', 'home': 'St. Mirren', 'away': 'Hearts', 'league': 'İskoçya Premiership', 'odds': [3.91, 3.77, 1.47, 2.24, 1.33, 1.37, 2.13, 4.16, 2.29, 1.91], 'ht': '0-1', 'ft': '0-5'},
        {'day': '2026-12-05', 'time': '20:30', 'code': '3356779', 'home': 'Andorra', 'away': 'Real Oviedo', 'league': 'İspanya 2. Lig', 'odds': [1.92, 2.98, 2.91, 1.62, 1.72, 1.55, 1.79, 2.5, 1.94, 3.51], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-05', 'time': '20:30', 'code': '3356776', 'home': 'Villarreal', 'away': 'R. Sociedad', 'league': 'İspanya La Liga', 'odds': [1.54, 3.76, 3.47, 2.59, 1.23, 1.26, 2.46, 1.96, 2.38, 3.71], 'ht': '0-0', 'ft': '3-1'},
        {'day': '2026-12-05', 'time': '20:45', 'code': '3352244', 'home': 'S. Rotterdam', 'away': 'NEC Nijmegen', 'league': 'Hollanda Eredivisie', 'odds': [2.64, 3.5, 1.86, 2.49, 1.25, 1.23, 2.55, 3.04, 2.29, 2.3], 'ht': '0-3', 'ft': '0-3'},
        {'day': '2026-12-05', 'time': '21:00', 'code': '3355523', 'home': 'Santa Clara', 'away': 'Porto', 'league': 'Portekiz Premier Lig', 'odds': [6.58, 3.97, 1.25, 1.63, 1.7, 1.94, 1.46, 6.65, 2.14, 1.72], 'ht': '0-0', 'ft': '2-2'},
        {'day': '2026-12-05', 'time': '21:30', 'code': '3352454', 'home': 'Juve Stabia', 'away': 'Benevento', 'league': 'İtalya Serie B', 'odds': [2.8, 2.96, 1.97, 1.67, 1.66, 1.51, 1.85, 3.37, 1.96, 2.53], 'ht': '0-0', 'ft': '2-1'},
        {'day': '2026-12-05', 'time': '22:00', 'code': '3351926', 'home': 'AZ Alkmaar', 'away': 'PSV', 'league': 'Hollanda Eredivisie', 'odds': [2.49, 3.45, 1.96, 2.73, 1.2, 1.18, 2.79, 2.84, 2.35, 2.36], 'ht': '0-1', 'ft': '1-2'},
        {'day': '2026-12-05', 'time': '22:30', 'code': '3351913', 'home': 'Hannover 96', 'away': 'Hertha Berlin', 'league': 'Almanya Bundesliga 2', 'odds': [2.59, 3.27, 1.96, 2.1, 1.38, 1.32, 2.25, 3.05, 2.15, 2.44], 'ht': '0-2', 'ft': '3-3'},
        {'day': '2026-12-05', 'time': '22:45', 'code': '3352189', 'home': 'Paris', 'away': 'Le Mans', 'league': 'Fransa Ligue 1', 'odds': [1.28, 4.19, 5.59, 2.03, 1.41, 1.58, 1.77, 1.7, 2.32, 5.54], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-05', 'time': '22:45', 'code': '3352491', 'home': 'Monaco', 'away': 'Angers', 'league': 'Fransa Ligue 1', 'odds': [1.1, 5.61, 9.13, 2.3, 1.3, 1.72, 1.61, 1.44, 2.63, 7.79], 'ht': '1-1', 'ft': '2-1'},
        {'day': '2026-12-05', 'time': '22:45', 'code': '3352838', 'home': 'RC Lens', 'away': 'Le Havre', 'league': 'Fransa Ligue 1', 'odds': [1.17, 5.01, 6.92, 2.39, 1.28, 1.53, 1.82, 1.53, 2.56, 6.29], 'ht': '0-1', 'ft': '0-1'},
        {'day': '2026-12-05', 'time': '22:45', 'code': '3353720', 'home': 'Strasbourg', 'away': 'Lorient', 'league': 'Fransa Ligue 1', 'odds': [1.81, 3.0, 3.17, 1.59, 1.75, 1.6, 1.73, 2.39, 1.93, 3.78], 'ht': '0-0', 'ft': '0-2'},
        {'day': '2026-12-05', 'time': '22:45', 'code': '3352825', 'home': 'St Etienne', 'away': 'AS Nancy', 'league': 'Fransa Ligue 2', 'odds': [1.53, 3.22, 4.23, 1.63, 1.71, 1.66, 1.67, 2.04, 2.02, 4.67], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-05', 'time': '22:45', 'code': '3353776', 'home': 'Napoli', 'away': 'Lecce', 'league': 'İtalya Serie A', 'odds': [1.16, 4.93, 7.47, 2.1, 1.38, 1.7, 1.63, 1.54, 2.45, 6.86], 'ht': '0-1', 'ft': '0-1'},
        {'day': '2026-12-05', 'time': '23:00', 'code': '3353520', 'home': 'F. Sittard', 'away': 'Zwolle', 'league': 'Hollanda Eredivisie', 'odds': [1.9, 3.2, 2.75, 1.92, 1.47, 1.4, 2.07, 2.42, 2.08, 3.25], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-05', 'time': '23:00', 'code': '3353075', 'home': 'Brentford', 'away': 'Man. City', 'league': 'İngiltere Premier Lig', 'odds': [2.98, 3.42, 1.74, 2.19, 1.35, 1.32, 2.26, 3.39, 2.2, 2.21], 'ht': '0-1', 'ft': '1-1'},
        {'day': '2026-12-05', 'time': '23:00', 'code': '3356968', 'home': 'Tenerife', 'away': 'C. Dep. Eldense', 'league': 'İspanya 2. Lig', 'odds': [1.87, 2.79, 3.24, 1.38, 2.1, 1.82, 1.53, 2.55, 1.78, 4.01], 'ht': '1-1', 'ft': '1-1'},
        {'day': '2026-12-05', 'time': '23:30', 'code': '3355980', 'home': 'Braga', 'away': 'Arouca', 'league': 'Portekiz Premier Lig', 'odds': [1.37, 3.59, 5.16, 1.65, 1.69, 1.77, 1.58, 1.86, 2.08, 5.49], 'ht': '2-1', 'ft': '3-2'},
        {'day': '2026-12-06', 'time': '05:00', 'code': '3396896', 'home': 'Wellington P.', 'away': 'Adelaide Utd', 'league': 'Avustralya A-Ligi', 'odds': [1.65, 3.46, 3.25, 2.2, 1.34, 1.33, 2.24, 2.11, 2.23, 3.6], 'ht': '1-1', 'ft': '2-1'},
        {'day': '2026-12-06', 'time': '08:00', 'code': '3356093', 'home': 'S. Hiroshima', 'away': 'Vissel Kobe', 'league': 'Japonya J Ligi', 'odds': [1.7, 3.33, 3.2, 1.98, 1.44, 1.4, 2.07, 2.19, 2.14, 3.63], 'ht': '0-0', 'ft': '0-1'},
        {'day': '2026-12-06', 'time': '09:00', 'code': '3355977', 'home': 'Sydney', 'away': 'Melbourne V.', 'league': 'Avustralya A-Ligi', 'odds': [2.11, 3.21, 2.41, 1.84, 1.52, 1.42, 2.01, 2.67, 2.03, 2.98], 'ht': '0-2', 'ft': '2-2'},
        {'day': '2026-12-06', 'time': '09:00', 'code': '3355549', 'home': 'Gamba Osaka', 'away': 'Yokohama M.', 'league': 'Japonya J Ligi', 'odds': [1.99, 3.17, 2.6, 1.92, 1.47, 1.39, 2.08, 2.51, 2.08, 3.11], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-06', 'time': '10:00', 'code': '3356296', 'home': 'Kashiwa', 'away': 'Fukuoka', 'league': 'Japonya J Ligi', 'odds': [1.31, 3.77, 5.77, 1.66, 1.66, 1.81, 1.54, 1.78, 2.13, 5.96], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-06', 'time': '10:00', 'code': '3356435', 'home': 'Machida Zelvia', 'away': 'Fagiano', 'league': 'Japonya J Ligi', 'odds': [1.64, 3.15, 3.67, 1.61, 1.72, 1.63, 1.71, 2.19, 1.97, 4.23], 'ht': '0-0', 'ft': '1-1'},
        {'day': '2026-12-06', 'time': '13:30', 'code': '3355836', 'home': 'Kayserispor', 'away': 'Bodrum FK', 'league': 'Türkiye 1. Lig', 'odds': [1.28, 3.78, 5.02, 1.84, 1.42, 1.54, 1.66, 1.69, 2.16, 5.14], 'ht': '2-1', 'ft': '2-4'},
        {'day': '2026-12-06', 'time': '13:30', 'code': '3356345', 'home': 'Batman Petrol', 'away': 'A. Keçiörengücü', 'league': 'Türkiye 1. Lig', 'odds': [1.62, 3.22, 3.11, 1.99, 1.35, 1.32, 2.04, 2.06, 2.11, 3.47], 'ht': '0-0', 'ft': '2-0'},
        {'day': '2026-12-06', 'time': '13:30', 'code': '3356109', 'home': 'Erzurumspor FK', 'away': 'Kocaelispor', 'league': 'Türkiye Süper Ligi', 'odds': [2.23, 2.74, 2.57, 1.38, 2.1, 1.78, 1.56, 2.98, 1.77, 3.35], 'ht': '0-0', 'ft': '2-2'},
        {'day': '2026-12-06', 'time': '14:00', 'code': '3356169', 'home': 'Portimonense', 'away': 'Felgueiras 1932', 'league': 'Portekiz 2. Lig', 'odds': [1.75, 2.82, 3.1, 1.41, 1.86, 1.68, 1.53, 2.36, 1.78, 3.8], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-06', 'time': '14:15', 'code': '3356684', 'home': 'Heerenveen', 'away': 'SC Cambuur', 'league': 'Hollanda Eredivisie', 'odds': [1.4, 4.12, 4.12, 2.85, 1.17, 1.25, 2.48, 1.78, 2.5, 4.16], 'ht': '0-0', 'ft': '2-1'},
        {'day': '2026-12-06', 'time': '14:30', 'code': '3356429', 'home': 'Genoa', 'away': 'Torino', 'league': 'İtalya Serie A', 'odds': [1.97, 2.77, 3.0, 1.44, 1.96, 1.71, 1.62, 2.61, 1.83, 3.69], 'ht': '1-1', 'ft': '2-2'},
        {'day': '2026-12-06', 'time': '15:00', 'code': '3355968', 'home': 'Burnley', 'away': 'Preston', 'league': 'İngiltere Championship', 'odds': [1.44, 3.69, 4.2, 1.99, 1.43, 1.47, 1.91, 1.9, 2.2, 4.49], 'ht': '1-0', 'ft': '1-1'},
        {'day': '2026-12-06', 'time': '15:30', 'code': '3351871', 'home': 'Darmstadt 98', 'away': 'Braunschweig', 'league': 'Almanya Bundesliga 2', 'odds': [2.12, 3.16, 2.42, 1.98, 1.44, 1.35, 2.15, 2.62, 2.1, 2.92], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-06', 'time': '15:30', 'code': '3352737', 'home': 'St. Pauli', 'away': 'Heidenheim', 'league': 'Almanya Bundesliga 2', 'odds': [1.9, 3.24, 2.74, 2.1, 1.38, 1.32, 2.25, 2.36, 2.16, 3.17], 'ht': '0-1', 'ft': '2-1'},
        {'day': '2026-12-06', 'time': '15:30', 'code': '3353013', 'home': 'Wolfsburg', 'away': 'Magdeburg', 'league': 'Almanya Bundesliga 2', 'odds': [1.55, 3.67, 3.5, 2.48, 1.25, 1.28, 2.39, 1.97, 2.34, 3.75], 'ht': '0-2', 'ft': '0-3'},
        {'day': '2026-12-06', 'time': '16:00', 'code': '3356536', 'home': 'Muğlaspor', 'away': 'Antalyaspor', 'league': 'Türkiye 1. Lig', 'odds': [2.68, 2.84, 1.91, 1.55, 1.65, 1.5, 1.72, 3.26, 1.86, 2.48], 'ht': '0-0', 'ft': '1-1'},
        {'day': '2026-12-06', 'time': '16:00', 'code': '3356118', 'home': 'Gençlerbirliği', 'away': 'Eyüpspor', 'league': 'Türkiye Süper Ligi', 'odds': [1.28, 3.99, 6.04, 1.73, 1.6, 1.79, 1.55, 1.73, 2.18, 6.12], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-06', 'time': '16:00', 'code': '3356125', 'home': 'Beşiktaş', 'away': 'Samsunspor', 'league': 'Türkiye Süper Ligi', 'odds': [1.08, 5.87, 9.39, 2.52, 1.24, 1.65, 1.68, 1.41, 2.74, 7.78], 'ht': '1-0', 'ft': '6-2'},
        {'day': '2026-12-06', 'time': '16:00', 'code': '3356935', 'home': 'Celta Vigo B', 'away': 'Mallorca', 'league': 'İspanya 2. Lig', 'odds': [3.7, 3.28, 1.59, 1.73, 1.6, 1.55, 1.8, 4.18, 2.04, 2.12], 'ht': '0-0', 'ft': '0-1'},
        {'day': '2026-12-06', 'time': '16:00', 'code': '3356870', 'home': 'Osasuna', 'away': 'Elche', 'league': 'İspanya La Liga', 'odds': [1.84, 2.98, 3.09, 1.52, 1.84, 1.66, 1.66, 2.48, 1.88, 3.77], 'ht': '1-0', 'ft': '2-0'},
        {'day': '2026-12-06', 'time': '16:30', 'code': '3347718', 'home': 'Heracles', 'away': 'Emmen', 'league': 'Hollanda 1. Lig', 'odds': [1.09, 5.21, 7.14, 2.92, 1.11, 1.35, 1.96, 1.39, 2.74, 6.11], 'ht': '4-0', 'ft': '7-0'},
        {'day': '2026-12-06', 'time': '16:30', 'code': '3355884', 'home': 'Eindhoven', 'away': 'Roda', 'league': 'Hollanda 1. Lig', 'odds': [2.8, 3.17, 1.74, 1.95, 1.36, 1.32, 2.04, 3.22, 2.07, 2.2], 'ht': '0-0', 'ft': '1-0'},
        {'day': '2026-12-06', 'time': '16:30', 'code': '3355697', 'home': 'Ajax', 'away': 'Utrecht', 'league': 'Hollanda Eredivisie', 'odds': [1.15, 5.28, 6.93, 2.91, 1.17, 1.4, 2.06, 1.48, 2.75, 6.05], 'ht': '2-0', 'ft': '4-0'},
        {'day': '2026-12-06', 'time': '16:30', 'code': '3356030', 'home': 'Go Ahead Eagles', 'away': 'Twente', 'league': 'Hollanda Eredivisie', 'odds': [4.65, 4.29, 1.33, 2.78, 1.19, 1.29, 2.34, 4.55, 2.54, 1.71], 'ht': '1-0', 'ft': '3-2'},
        {'day': '2026-12-06', 'time': '17:00', 'code': '3355781', 'home': 'Troyes', 'away': 'Lyon', 'league': 'Fransa Ligue 1', 'odds': [3.45, 3.18, 1.68, 1.73, 1.6, 1.53, 1.84, 3.94, 2.02, 2.2], 'ht': '0-1', 'ft': '1-2'},
        {'day': '2026-12-06', 'time': '17:00', 'code': '3355871', 'home': 'Vizela', 'away': 'S. Farense', 'league': 'Portekiz 2. Lig', 'odds': [2.3, 2.74, 2.23, 1.46, 1.78, 1.57, 1.64, 2.92, 1.8, 2.86], 'ht': '0-0', 'ft': '0-1'},
        {'day': '2026-12-06', 'time': '17:00', 'code': '3356234', 'home': 'Everton', 'away': 'Fulham', 'league': 'İngiltere Premier Lig', 'odds': [2.09, 2.94, 2.61, 1.65, 1.68, 1.52, 1.84, 2.67, 1.95, 3.2], 'ht': '1-1', 'ft': '2-2'},
        {'day': '2026-12-06', 'time': '17:00', 'code': '3356631', 'home': 'Newcastle Utd', 'away': 'Sunderland', 'league': 'İngiltere Premier Lig', 'odds': [1.53, 3.37, 4.0, 1.76, 1.59, 1.56, 1.78, 2.03, 2.08, 4.42], 'ht': '0-1', 'ft': '0-1'},
        {'day': '2026-12-06', 'time': '17:00', 'code': '3356230', 'home': 'Lazio', 'away': 'Atalanta', 'league': 'İtalya Serie A', 'odds': [1.78, 3.37, 2.92, 2.33, 1.29, 1.27, 2.41, 2.21, 2.26, 3.28], 'ht': '1-2', 'ft': '2-2'},
        {'day': '2026-12-06', 'time': '17:00', 'code': '3355943', 'home': 'AS Avellino 1912', 'away': 'Sudtirol', 'league': 'İtalya Serie B', 'odds': [1.6, 3.13, 3.88, 1.65, 1.68, 1.6, 1.73, 2.12, 2.01, 4.36], 'ht': '0-0', 'ft': '1-1'},
        {'day': '2026-12-06', 'time': '17:00', 'code': '3356094', 'home': 'Cremonese', 'away': 'Catanzaro', 'league': 'İtalya Serie B', 'odds': [1.53, 3.33, 4.05, 1.73, 1.6, 1.58, 1.77, 2.03, 2.07, 4.46], 'ht': '0-0', 'ft': '1-1'},
        {'day': '2026-12-06', 'time': '17:30', 'code': '3352229', 'home': 'Schalke 04', 'away': 'B. Dortmund', 'league': 'Almanya Bundesliga', 'odds': [4.22, 3.75, 1.43, 2.11, 1.37, 1.42, 2.0, 4.43, 2.26, 1.88], 'ht': '0-1', 'ft': '0-1'},
        {'day': '2026-12-06', 'time': '18:00', 'code': '3355948', 'home': 'Eupen', 'away': 'RFC Seraing', 'league': 'Belçika 2. Lig, İlk Etap', 'odds': [1.35, 3.6, 4.29, 1.96, 1.35, 1.42, 1.84, 1.78, 2.18, 4.48], 'ht': '0-1', 'ft': '3-2'},
        {'day': '2026-12-06', 'time': '18:15', 'code': '3356924', 'home': 'Castellon', 'away': 'Almeria', 'league': 'İspanya 2. Lig', 'odds': [1.53, 3.4, 3.91, 2.01, 1.42, 1.42, 2.01, 1.97, 2.2, 4.18], 'ht': '0-0', 'ft': '2-0'},
        {'day': '2026-12-06', 'time': '18:15', 'code': '3356755', 'home': 'Ath Bilbao', 'away': 'Real Madrid', 'league': 'İspanya La Liga', 'odds': [4.42, 3.97, 1.38, 2.28, 1.31, 1.39, 2.07, 4.54, 2.34, 1.8], 'ht': '0-0', 'ft': '1-1'},
        {'day': '2026-12-06', 'time': '18:30', 'code': '3355643', 'home': 'Rio Ave', 'away': 'Casa Pia', 'league': 'Portekiz Premier Lig', 'odds': [1.94, 2.91, 2.93, 1.55, 1.79, 1.6, 1.73, 2.54, 1.9, 3.56], 'ht': '2-1', 'ft': '2-2'},
        {'day': '2026-12-06', 'time': '18:30', 'code': '3355942', 'home': 'Estrela', 'away': 'Gil Vicente', 'league': 'Portekiz Premier Lig', 'odds': [2.38, 2.89, 2.29, 1.56, 1.78, 1.59, 1.76, 3.03, 1.89, 2.93], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-06', 'time': '18:45', 'code': '3347762', 'home': 'Den Bosch', 'away': 'Jong Ajax', 'league': 'Hollanda 1. Lig', 'odds': [1.58, 3.71, 2.92, 3.41, 1.05, 1.08, 3.11, 1.9, 2.51, 3.08], 'ht': '0-1', 'ft': '2-2'},
        {'day': '2026-12-06', 'time': '18:45', 'code': '3355998', 'home': 'NAC Breda', 'away': 'Volendam', 'league': 'Hollanda 1. Lig', 'odds': [1.21, 4.46, 5.15, 2.84, 1.11, 1.26, 2.2, 1.53, 2.57, 4.81], 'ht': '0-0', 'ft': '0-1'},
        {'day': '2026-12-06', 'time': '19:00', 'code': '3355911', 'home': 'Trabzonspor', 'away': 'Çorum FK', 'league': 'Türkiye Süper Ligi', 'odds': [1.23, 4.55, 5.81, 2.42, 1.27, 1.45, 1.96, 1.61, 2.5, 5.5], 'ht': '2-0', 'ft': '3-0'},
        {'day': '2026-12-06', 'time': '19:15', 'code': '3356818', 'home': 'Rennes', 'away': 'Brest', 'league': 'Fransa Ligue 1', 'odds': [1.79, 3.22, 3.01, 1.95, 1.46, 1.39, 2.08, 2.28, 2.11, 3.46], 'ht': '2-1', 'ft': '4-3'},
        {'day': '2026-12-06', 'time': '19:15', 'code': '3356733', 'home': 'Hellas Verona', 'away': 'US Palermo', 'league': 'İtalya Serie B', 'odds': [1.98, 3.09, 2.68, 1.84, 1.52, 1.41, 2.02, 2.5, 2.05, 3.19], 'ht': '0-1', 'ft': '2-2'},
        {'day': '2026-12-06', 'time': '19:30', 'code': '3353048', 'home': 'Elversberg', 'away': 'Stuttgart', 'league': 'Almanya Bundesliga', 'odds': [3.15, 3.71, 1.63, 2.75, 1.19, 1.22, 2.65, 3.42, 2.4, 2.03], 'ht': '3-0', 'ft': '5-2'},
        {'day': '2026-12-06', 'time': '19:30', 'code': '3357092', 'home': 'Tottenham', 'away': 'Arsenal', 'league': 'İngiltere Premier Lig', 'odds': [3.14, 3.04, 1.8, 1.68, 1.65, 1.53, 1.84, 3.69, 1.99, 2.35], 'ht': '1-0', 'ft': '1-1'},
        {'day': '2026-12-06', 'time': '20:00', 'code': '3356955', 'home': 'Juventus', 'away': 'Udinese', 'league': 'İtalya Serie A', 'odds': [1.26, 4.08, 6.17, 1.76, 1.58, 1.79, 1.56, 1.71, 2.2, 6.2], 'ht': '1-0', 'ft': '4-0'},
        {'day': '2026-12-06', 'time': '20:30', 'code': '3356762', 'home': 'S. Gijon', 'away': 'Granada', 'league': 'İspanya 2. Lig', 'odds': [2.0, 2.86, 2.84, 1.53, 1.83, 1.62, 1.72, 2.62, 1.88, 3.49], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-06', 'time': '20:30', 'code': '3356826', 'home': 'AD Ceuta', 'away': 'Albacete', 'league': 'İspanya 2. Lig', 'odds': [2.23, 3.08, 2.33, 1.83, 1.53, 1.41, 2.02, 2.77, 2.03, 2.87], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-06', 'time': '20:30', 'code': '3356947', 'home': 'Getafe', 'away': 'Valencia', 'league': 'İspanya La Liga', 'odds': [2.18, 2.61, 2.79, 1.28, 2.39, 1.96, 1.45, 2.98, 1.69, 3.66], 'ht': '0-0', 'ft': '0-3'},
        {'day': '2026-12-06', 'time': '21:00', 'code': '3356183', 'home': 'Benfica B', 'away': 'Lusitania', 'league': 'Portekiz 2. Lig', 'odds': [2.13, 2.87, 2.33, 1.61, 1.59, 1.45, 1.79, 2.68, 1.9, 2.89], 'ht': '1-0', 'ft': '2-2'},
        {'day': '2026-12-06', 'time': '21:00', 'code': '3356604', 'home': 'Torreense', 'away': 'Sporting Lisbon B', 'league': 'Portekiz 2. Lig', 'odds': [1.83, 2.9, 2.81, 1.52, 1.7, 1.55, 1.65, 2.41, 1.84, 3.44], 'ht': '1-1', 'ft': '3-2'},
        {'day': '2026-12-06', 'time': '21:00', 'code': '3356184', 'home': 'Estoril Praia', 'away': 'V. Guimaraes', 'league': 'Portekiz Premier Lig', 'odds': [2.97, 3.19, 1.82, 1.85, 1.51, 1.43, 1.99, 3.46, 2.07, 2.33], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-06', 'time': '21:15', 'code': '3356902', 'home': 'RSC Anderlecht U23', 'away': 'FCV Dender EH', 'league': 'Belçika 2. Lig, İlk Etap', 'odds': [3.09, 3.23, 1.63, 2.08, 1.3, 1.29, 2.14, 3.41, 2.14, 2.05], 'ht': '1-1', 'ft': '1-2'},
        {'day': '2026-12-06', 'time': '21:30', 'code': '3357006', 'home': 'V. Entella', 'away': 'Empoli', 'league': 'İtalya Serie B', 'odds': [1.84, 2.95, 3.16, 1.55, 1.79, 1.63, 1.71, 2.43, 1.9, 3.78], 'ht': '0-0', 'ft': '1-1'},
        {'day': '2026-12-06', 'time': '22:45', 'code': '3356756', 'home': 'Marsilya', 'away': 'Nice', 'league': 'Fransa Ligue 1', 'odds': [1.72, 3.38, 3.1, 2.21, 1.34, 1.31, 2.28, 2.16, 2.22, 3.46], 'ht': '0-0', 'ft': '1-0'},
        {'day': '2026-12-06', 'time': '22:45', 'code': '3357119', 'home': 'AC Milan', 'away': 'Parma', 'league': 'İtalya Serie A', 'odds': [1.05, 6.09, 11.55, 2.18, 1.35, 1.96, 1.45, 1.39, 2.66, 9.48], 'ht': '0-0', 'ft': '1-0'},
        {'day': '2026-12-06', 'time': '23:00', 'code': '3356960', 'home': 'Girona', 'away': 'Real Valladolid', 'league': 'İspanya 2. Lig', 'odds': [1.52, 3.4, 4.05, 1.82, 1.53, 1.53, 1.84, 2.0, 2.11, 4.42], 'ht': '0-0', 'ft': '2-0'},
        {'day': '2026-12-06', 'time': '23:00', 'code': '3356957', 'home': 'Atl Madrid', 'away': 'Real Betis', 'league': 'İspanya La Liga', 'odds': [1.44, 3.76, 4.14, 2.2, 1.34, 1.39, 2.08, 1.87, 2.29, 4.34], 'ht': '2-1', 'ft': '5-6'},
        {'day': '2026-12-06', 'time': '23:30', 'code': '3356542', 'home': 'Famalicao', 'away': 'A. de Viseu', 'league': 'Portekiz Premier Lig', 'odds': [1.78, 2.97, 3.34, 1.59, 1.75, 1.6, 1.73, 2.33, 1.94, 3.91], 'ht': '1-0', 'ft': '3-1'},
        {'day': '2026-12-07', 'time': '17:00', 'code': '3355938', 'home': 'Iğdır FK', 'away': 'Sivasspor', 'league': 'Türkiye 1. Lig', 'odds': [1.22, 3.97, 5.63, 1.85, 1.41, 1.59, 1.6, 1.62, 2.2, 5.62], 'ht': '0-0', 'ft': '1-0'},
        {'day': '2026-12-07', 'time': '18:15', 'code': '3356839', 'home': 'Burgos', 'away': 'Cadiz', 'league': 'İspanya 2. Lig', 'odds': [1.59, 3.11, 3.93, 1.53, 1.82, 1.72, 1.61, 2.16, 1.93, 4.53], 'ht': '1-2', 'ft': '4-3'},
        {'day': '2026-12-07', 'time': '20:00', 'code': '3355757', 'home': 'F. Karagümrük', 'away': 'Vanspor FK', 'league': 'Türkiye 1. Lig', 'odds': [1.54, 3.11, 3.58, 1.63, 1.58, 1.53, 1.69, 2.04, 1.96, 4.06], 'ht': '1-0', 'ft': '3-1'},
        {'day': '2026-12-07', 'time': '20:00', 'code': '3356338', 'home': 'Esenler Erokspor', 'away': 'Pendikspor', 'league': 'Türkiye 1. Lig', 'odds': [1.36, 3.61, 4.26, 1.97, 1.35, 1.41, 1.84, 1.78, 2.18, 4.44], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-07', 'time': '20:00', 'code': '3359622', 'home': 'Kasımpaşa', 'away': 'Göztepe', 'league': 'Türkiye Süper Ligi', 'odds': [2.25, 3.03, 2.35, 1.76, 1.59, 1.45, 1.96, 2.8, 2.0, 2.91], 'ht': '0-0', 'ft': '1-1'},
        {'day': '2026-12-07', 'time': '20:30', 'code': '3356843', 'home': 'Cordoba', 'away': 'Las Palmas', 'league': 'İspanya 2. Lig', 'odds': [1.55, 3.57, 3.63, 2.23, 1.33, 1.34, 2.2, 1.99, 2.26, 3.9], 'ht': '0-0', 'ft': '4-1'},
        {'day': '2026-12-07', 'time': '20:30', 'code': '3359528', 'home': 'Venezia', 'away': 'Sassuolo', 'league': 'İtalya Serie A', 'odds': [1.99, 3.03, 2.71, 1.84, 1.52, 1.41, 2.03, 2.5, 2.05, 3.2], 'ht': '0-1', 'ft': '2-1'},
        {'day': '2026-12-07', 'time': '21:00', 'code': '3356701', 'home': 'Uniao Leiria', 'away': 'Chaves', 'league': 'Portekiz 2. Lig', 'odds': [1.62, 3.06, 3.3, 1.71, 1.51, 1.45, 1.79, 2.1, 1.98, 3.75], 'ht': '0-1', 'ft': '2-4'},
        {'day': '2026-12-07', 'time': '22:00', 'code': '3359514', 'home': 'Jong PSV', 'away': 'Graafschap', 'league': 'Hollanda 1. Lig', 'odds': [2.67, 3.41, 1.72, 2.68, 1.14, 1.15, 2.66, 2.95, 2.32, 2.09], 'ht': '1-0', 'ft': '3-1'},
        {'day': '2026-12-07', 'time': '22:00', 'code': '3441246', 'home': 'Jong AZ Alkmaar', 'away': 'TOP Oss', 'league': 'Hollanda 1. Lig', 'odds': [1.59, 3.17, 3.28, 2.63, 1.15, 1.2, 2.4, 1.78, 2.38, 3.79], 'ht': '0-0', 'ft': '1-0'},
        {'day': '2026-12-07', 'time': '22:00', 'code': '3441247', 'home': 'Dordrecht', 'away': 'Vitesse', 'league': 'Hollanda 1. Lig', 'odds': [2.51, 2.87, 1.99, 1.79, 1.45, 1.35, 1.98, 2.96, 1.99, 2.45], 'ht': '1-0', 'ft': '2-1'},
        {'day': '2026-12-07', 'time': '22:00', 'code': '3441701', 'home': 'Jong Utrecht', 'away': 'Almere City', 'league': 'Hollanda 1. Lig', 'odds': [3.26, 3.49, 1.53, 2.8, 1.12, 1.15, 2.66, 3.31, 2.38, 1.9], 'ht': '1-1', 'ft': '3-1'},
        {'day': '2026-12-07', 'time': '22:45', 'code': '3359616', 'home': 'Rodez AF', 'away': 'Reims', 'league': 'Fransa Ligue 2', 'odds': [2.68, 3.16, 1.96, 2.05, 1.4, 1.33, 2.22, 3.11, 2.14, 2.43], 'ht': '0-1', 'ft': '0-1'},
        {'day': '2026-12-07', 'time': '22:45', 'code': '3359581', 'home': 'Fiorentina', 'away': 'Cagliari', 'league': 'İtalya Serie A', 'odds': [1.45, 3.52, 4.44, 1.87, 1.5, 1.53, 1.82, 1.9, 2.17, 4.69], 'ht': '2-1', 'ft': '3-1'},
        {'day': '2026-12-07', 'time': '23:00', 'code': '3359538', 'home': 'Hibernian', 'away': 'Rangers', 'league': 'İskoçya Premiership', 'odds': [4.1, 3.74, 1.45, 2.12, 1.37, 1.41, 2.02, 4.35, 2.26, 1.9], 'ht': '0-1', 'ft': '1-2'},
        {'day': '2026-12-07', 'time': '23:00', 'code': '3356813', 'home': 'Sevilla', 'away': 'Malaga', 'league': 'İspanya La Liga', 'odds': [1.25, 4.13, 6.31, 1.77, 1.57, 1.8, 1.55, 1.69, 2.21, 6.3], 'ht': '2-1', 'ft': '6-1'},
        {'day': '2026-12-07', 'time': '23:15', 'code': '3355719', 'home': 'Alverca', 'away': 'Moreirense', 'league': 'Portekiz Premier Lig', 'odds': [1.72, 3.02, 3.48, 1.54, 1.81, 1.66, 1.66, 2.3, 1.91, 4.11], 'ht': '2-0', 'ft': '4-2'},
        {'day': '2026-12-08', 'time': '14:30', 'code': '3361261', 'home': 'Benevento', 'away': 'Padova', 'league': 'İtalya Serie B', 'odds': [1.27, 4.06, 6.0, 1.81, 1.54, 1.73, 1.6, 1.71, 2.22, 6.0], 'ht': '1-1', 'ft': '3-1'},
        {'day': '2026-12-08', 'time': '17:00', 'code': '3355748', 'home': 'Amarante', 'away': 'Avs Futebol Sad', 'league': 'Portekiz 2. Lig', 'odds': [1.69, 2.94, 3.17, 1.56, 1.65, 1.53, 1.68, 2.22, 1.89, 3.72], 'ht': '1-1', 'ft': '1-1'},
        {'day': '2026-12-08', 'time': '17:00', 'code': '3361448', 'home': 'Carrarese C. 1908', 'away': 'AC Pisa', 'league': 'İtalya Serie B', 'odds': [2.55, 2.86, 2.19, 1.62, 1.71, 1.53, 1.84, 3.12, 1.93, 2.75], 'ht': '0-0', 'ft': '2-0'},
        {'day': '2026-12-08', 'time': '17:00', 'code': '3361497', 'home': 'LR Vicenza V.', 'away': 'Mantova 1911', 'league': 'İtalya Serie B', 'odds': [2.97, 3.07, 1.86, 1.72, 1.61, 1.49, 1.88, 3.51, 2.0, 2.4], 'ht': '0-4', 'ft': '1-4'},
        {'day': '2026-12-08', 'time': '19:15', 'code': '3361603', 'home': 'Ascoli', 'away': 'Juve Stabia', 'league': 'İtalya Serie B', 'odds': [1.53, 3.33, 4.06, 1.79, 1.55, 1.53, 1.82, 2.01, 2.1, 4.42], 'ht': '1-1', 'ft': '3-3'},
        {'day': '2026-12-08', 'time': '20:45', 'code': '3441722', 'home': 'VVV Venlo', 'away': 'Waalwijk', 'league': 'Hollanda 1. Lig', 'odds': [2.16, 3.3, 2.08, 2.32, 1.23, 1.2, 2.4, 2.57, 2.19, 2.5], 'ht': '0-1', 'ft': '0-3'},
        {'day': '2026-12-08', 'time': '20:45', 'code': '3361550', 'home': 'Viking', 'away': 'Feyenoord', 'league': 'UEFA Şampiyonlar Ligi', 'odds': [2.12, 3.43, 2.28, 2.68, 1.21, 1.19, 2.77, 2.51, 2.33, 2.67], 'ht': '2-1', 'ft': '3-2'},
        {'day': '2026-12-08', 'time': '21:30', 'code': '3361391', 'home': 'Sampdoria', 'away': 'Modena', 'league': 'İtalya Serie B', 'odds': [2.62, 2.94, 2.09, 1.6, 1.73, 1.56, 1.78, 3.24, 1.91, 2.7], 'ht': '0-0', 'ft': '1-0'},
        {'day': '2026-12-08', 'time': '22:45', 'code': '3361268', 'home': 'QPR', 'away': 'Wolverhampton', 'league': 'İngiltere Championship', 'odds': [2.81, 3.01, 1.95, 1.7, 1.64, 1.5, 1.87, 3.38, 1.98, 2.5], 'ht': '0-0', 'ft': '0-1'},
        {'day': '2026-12-08', 'time': '22:45', 'code': '3361300', 'home': 'Blackburn R.', 'away': 'Norwich City', 'league': 'İngiltere Championship', 'odds': [2.9, 3.19, 1.84, 1.85, 1.51, 1.43, 2.0, 3.4, 2.06, 2.37], 'ht': '0-1', 'ft': '2-2'},
        {'day': '2026-12-08', 'time': '22:45', 'code': '3361404', 'home': 'Swansea City', 'away': 'Bolton', 'league': 'İngiltere Championship', 'odds': [1.48, 3.65, 3.96, 2.0, 1.42, 1.46, 1.95, 1.96, 2.2, 4.3], 'ht': '0-1', 'ft': '1-2'},
        {'day': '2026-12-08', 'time': '22:45', 'code': '3361548', 'home': 'Millwall', 'away': 'Sheffield Utd', 'league': 'İngiltere Championship', 'odds': [2.12, 2.99, 2.54, 1.68, 1.65, 1.5, 1.87, 2.7, 1.96, 3.12], 'ht': '1-0', 'ft': '2-2'},
        {'day': '2026-12-08', 'time': '22:45', 'code': '3361560', 'home': 'W. Bromwich', 'away': 'Cardiff City', 'league': 'İngiltere Championship', 'odds': [1.46, 3.7, 4.06, 2.21, 1.34, 1.38, 2.1, 1.89, 2.29, 4.25], 'ht': '1-0', 'ft': '1-1'},
        {'day': '2026-12-08', 'time': '22:45', 'code': '3361552', 'home': 'Wrexham', 'away': 'Charlton', 'league': 'İngiltere Championship', 'odds': [1.55, 3.21, 4.11, 1.58, 1.77, 1.71, 1.63, 2.09, 1.97, 4.65], 'ht': '0-0', 'ft': '2-0'},
        {'day': '2026-12-08', 'time': '23:00', 'code': '3361289', 'home': 'Aek', 'away': 'Galatasaray', 'league': 'UEFA Şampiyonlar Ligi', 'odds': [2.24, 3.21, 2.26, 2.14, 1.36, 1.29, 2.32, 2.69, 2.17, 2.72], 'ht': '1-1', 'ft': '3-3'},
        {'day': '2026-12-08', 'time': '23:00', 'code': '3361304', 'home': 'Man. Utd', 'away': 'Leipzig', 'league': 'UEFA Şampiyonlar Ligi', 'odds': [1.79, 3.61, 2.74, 2.91, 1.17, 1.17, 2.86, 2.18, 2.41, 3.05], 'ht': '1-0', 'ft': '1-1'},
        {'day': '2026-12-08', 'time': '23:00', 'code': '3361321', 'home': 'Aston Villa', 'away': 'PSG', 'league': 'UEFA Şampiyonlar Ligi', 'odds': [3.16, 3.53, 1.66, 2.37, 1.29, 1.29, 2.38, 3.49, 2.28, 2.1], 'ht': '1-0', 'ft': '1-1'},
        {'day': '2026-12-08', 'time': '23:00', 'code': '3361359', 'home': 'Napoli', 'away': 'Club Brugge', 'league': 'UEFA Şampiyonlar Ligi', 'odds': [1.53, 3.71, 3.58, 2.5, 1.25, 1.28, 2.39, 1.95, 2.36, 3.81], 'ht': '1-1', 'ft': '2-1'},
        {'day': '2026-12-08', 'time': '23:00', 'code': '3361395', 'home': 'AS Roma', 'away': 'Sporting CP', 'league': 'UEFA Şampiyonlar Ligi', 'odds': [1.29, 4.3, 5.21, 2.44, 1.26, 1.4, 2.07, 1.67, 2.47, 5.04], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-08', 'time': '23:00', 'code': '3361555', 'home': 'Barcelona', 'away': 'Man. City', 'league': 'UEFA Şampiyonlar Ligi', 'odds': [1.74, 3.82, 2.75, 3.42, 1.1, 1.12, 3.22, 2.11, 2.53, 3.02], 'ht': '1-0', 'ft': '2-1'},
        {'day': '2026-12-08', 'time': '23:00', 'code': '3361294', 'home': 'Bayern Münih', 'away': 'Slavia Prag', 'league': 'UEFA Şampiyonlar Ligi', 'odds': [1.05, 8.04, 13.6, 3.59, 1.08, 1.57, 1.78, 1.26, 3.33, 9.52], 'ht': '1-3', 'ft': '3-5'},
        {'day': '2026-12-08', 'time': '23:00', 'code': '3361282', 'home': 'Birmingham', 'away': 'Watford', 'league': 'İngiltere Championship', 'odds': [1.33, 3.9, 5.16, 1.94, 1.46, 1.57, 1.77, 1.77, 2.25, 5.25], 'ht': '2-0', 'ft': '3-3'},
        {'day': '2026-12-08', 'time': '23:00', 'code': '3361416', 'home': 'West Ham', 'away': 'Middlesbrough', 'league': 'İngiltere Championship', 'odds': [2.01, 3.28, 2.51, 2.14, 1.36, 1.31, 2.28, 2.49, 2.16, 2.98], 'ht': '0-1', 'ft': '0-2'},
        {'day': '2026-12-09', 'time': '16:00', 'code': '3422884', 'home': 'Etoile Sahel', 'away': 'Club Africain', 'league': 'Tunus 1. Lig', 'odds': [2.65, 2.38, 2.22, 1.17, 2.56, 2.02, 1.33, 3.54, 1.57, 3.05], 'ht': '1-1', 'ft': '1-1'},
        {'day': '2026-12-09', 'time': '20:30', 'code': '3457941', 'home': 'AmaZulu', 'away': 'Milford', 'league': 'Güney Afrika Premier Lig', 'odds': [1.66, 2.92, 3.31, 1.41, 1.84, 1.7, 1.52, 2.26, 1.79, 4.01], 'ht': '0-0', 'ft': '1-0'},
        {'day': '2026-12-09', 'time': '20:45', 'code': '3363818', 'home': 'S. Bratislava', 'away': 'Shakhtar D.', 'league': 'UEFA Şampiyonlar Ligi', 'odds': [4.3, 3.67, 1.44, 2.03, 1.41, 1.46, 1.95, 4.51, 2.24, 1.88], 'ht': '0-1', 'ft': '0-3'},
        {'day': '2026-12-09', 'time': '20:45', 'code': '3363842', 'home': 'Real Betis', 'away': 'Como 1907', 'league': 'UEFA Şampiyonlar Ligi', 'odds': [2.33, 3.36, 2.1, 2.17, 1.35, 1.3, 2.3, 2.82, 2.17, 2.6], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-09', 'time': '21:00', 'code': '3363914', 'home': 'Modern Sport Club', 'away': 'Alqana', 'league': 'Mısır Premier Lig', 'odds': [1.85, 2.58, 3.11, 1.29, 2.11, 1.8, 1.44, 2.5, 1.7, 3.86], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-09', 'time': '21:00', 'code': '3364091', 'home': 'Zamalek', 'away': 'Al Masry', 'league': 'Mısır Premier Lig', 'odds': [1.96, 2.7, 2.71, 1.43, 1.83, 1.6, 1.6, 2.56, 1.78, 3.34], 'ht': '1-1', 'ft': '1-1'},
        {'day': '2026-12-09', 'time': '21:00', 'code': '3363913', 'home': 'Hellas Verona', 'away': 'AS Avellino 1912', 'league': 'İtalya Serie B', 'odds': [1.53, 3.32, 4.1, 1.76, 1.58, 1.56, 1.78, 2.01, 2.08, 4.48], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-09', 'time': '22:00', 'code': '3363695', 'home': 'Empoli', 'away': 'Sudtirol', 'league': 'İtalya Serie B', 'odds': [2.19, 2.8, 2.57, 1.54, 1.8, 1.59, 1.76, 2.8, 1.89, 3.19], 'ht': '0-0', 'ft': '0-2'},
        {'day': '2026-12-09', 'time': '22:00', 'code': '3363844', 'home': 'SS Arezzo', 'away': 'AC Cesena', 'league': 'İtalya Serie B', 'odds': [2.62, 2.86, 2.12, 1.53, 1.83, 1.61, 1.72, 3.28, 1.88, 2.76], 'ht': '1-1', 'ft': '2-1'},
        {'day': '2026-12-09', 'time': '22:00', 'code': '3364073', 'home': 'Catanzaro', 'away': 'V. Entella', 'league': 'İtalya Serie B', 'odds': [2.06, 2.83, 2.75, 1.57, 1.78, 1.57, 1.77, 2.65, 1.9, 3.35], 'ht': '0-0', 'ft': '3-1'},
        {'day': '2026-12-09', 'time': '22:00', 'code': '3364124', 'home': 'US Palermo', 'away': 'Cremonese', 'league': 'İtalya Serie B', 'odds': [1.64, 3.29, 3.48, 1.84, 1.52, 1.47, 1.92, 2.14, 2.08, 3.93], 'ht': '1-1', 'ft': '2-2'},
        {'day': '2026-12-09', 'time': '22:45', 'code': '3363719', 'home': 'Derby County', 'away': 'Bristol City', 'league': 'İngiltere Championship', 'odds': [2.33, 2.95, 2.31, 1.64, 1.69, 1.52, 1.84, 2.93, 1.94, 2.92], 'ht': '1-0', 'ft': '3-0'},
        {'day': '2026-12-09', 'time': '22:45', 'code': '3363942', 'home': 'Lincoln City', 'away': 'Stoke City', 'league': 'İngiltere Championship', 'odds': [2.7, 2.93, 2.04, 1.53, 1.82, 1.62, 1.72, 3.37, 1.88, 2.68], 'ht': '2-0', 'ft': '2-0'},
        {'day': '2026-12-09', 'time': '22:45', 'code': '3363972', 'home': 'Preston', 'away': 'Portsmouth', 'league': 'İngiltere Championship', 'odds': [2.66, 2.87, 2.09, 1.52, 1.85, 1.63, 1.7, 3.34, 1.86, 2.74], 'ht': '0-0', 'ft': '0-1'},
        {'day': '2026-12-09', 'time': '23:00', 'code': '3456807', 'home': 'RSB Berkane', 'away': 'AS Far Rabat', 'league': 'Fas Premier Ligi', 'odds': [2.05, 2.69, 2.57, 1.35, 1.98, 1.72, 1.51, 2.74, 1.72, 3.32], 'ht': '0-0', 'ft': '1-0'},
        {'day': '2026-12-09', 'time': '23:00', 'code': '3363707', 'home': 'Arsenal', 'away': 'Real Madrid', 'league': 'UEFA Şampiyonlar Ligi', 'odds': [1.95, 3.44, 2.51, 2.15, 1.35, 1.32, 2.26, 2.46, 2.16, 3.01], 'ht': '2-4', 'ft': '2-4'},
        {'day': '2026-12-09', 'time': '23:00', 'code': '3363946', 'home': 'LASK', 'away': 'Fenerbahçe', 'league': 'UEFA Şampiyonlar Ligi', 'odds': [2.46, 3.23, 2.07, 2.26, 1.32, 1.27, 2.42, 2.87, 2.21, 2.5], 'ht': '0-1', 'ft': '2-2'},
        {'day': '2026-12-09', 'time': '23:00', 'code': '3364032', 'home': 'B. Dortmund', 'away': 'Inter', 'league': 'UEFA Şampiyonlar Ligi', 'odds': [2.18, 3.34, 2.26, 2.5, 1.24, 1.22, 2.63, 2.59, 2.28, 2.65], 'ht': '0-1', 'ft': '2-1'},
        {'day': '2026-12-09', 'time': '23:00', 'code': '3364053', 'home': 'Stuttgart', 'away': 'Lille', 'league': 'UEFA Şampiyonlar Ligi', 'odds': [1.59, 3.58, 3.44, 2.33, 1.29, 1.3, 2.3, 2.02, 2.29, 3.73], 'ht': '0-1', 'ft': '0-1'},
        {'day': '2026-12-09', 'time': '23:00', 'code': '3364069', 'home': 'Liverpool', 'away': 'Porto', 'league': 'UEFA Şampiyonlar Ligi', 'odds': [1.29, 4.21, 5.21, 2.31, 1.3, 1.43, 1.98, 1.69, 2.42, 5.09], 'ht': '0-0', 'ft': '1-2'},
        {'day': '2026-12-09', 'time': '23:00', 'code': '3364079', 'home': 'PSV', 'away': 'Atl Madrid', 'league': 'UEFA Şampiyonlar Ligi', 'odds': [2.98, 3.5, 1.72, 2.57, 1.23, 1.23, 2.59, 3.28, 2.33, 2.14], 'ht': '0-1', 'ft': '1-1'},
        {'day': '2026-12-09', 'time': '23:00', 'code': '3364088', 'home': 'RC Lens', 'away': 'Bodo Glimt', 'league': 'UEFA Şampiyonlar Ligi', 'odds': [2.05, 3.4, 2.38, 2.56, 1.23, 1.21, 2.67, 2.46, 2.31, 2.77], 'ht': '2-0', 'ft': '4-0'},
        {'day': '2026-12-09', 'time': '23:00', 'code': '3364001', 'home': 'Southampton', 'away': 'Burnley', 'league': 'İngiltere Championship', 'odds': [1.47, 3.7, 4.0, 2.22, 1.33, 1.37, 2.13, 1.9, 2.29, 4.21], 'ht': '0-0', 'ft': '1-1'},
        {'day': '2026-12-09', 'time': '23:00', 'code': '3400459', 'home': 'Castellon', 'away': 'Eibar', 'league': 'İspanya 2. Lig', 'odds': [1.45, 3.63, 4.25, 1.9, 1.48, 1.52, 1.84, 1.92, 2.17, 4.57], 'ht': '2-0', 'ft': '2-0'},
        {'day': '2026-12-09', 'time': '23:00', 'code': '3400460', 'home': 'Andorra', 'away': 'Mallorca', 'league': 'İspanya 2. Lig', 'odds': [2.1, 2.93, 2.61, 1.55, 1.8, 1.6, 1.73, 2.74, 1.88, 3.28], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-09', 'time': '23:00', 'code': '3409678', 'home': 'Granada', 'away': 'Tenerife', 'league': 'İspanya 2. Lig', 'odds': [1.72, 2.95, 3.59, 1.43, 1.99, 1.8, 1.55, 2.34, 1.84, 4.32], 'ht': '0-1', 'ft': '0-2'},
        {'day': '2026-12-10', 'time': '16:00', 'code': '3422885', 'home': 'AS Marsa', 'away': 'Club Sportif Sfaxien', 'league': 'Tunus 1. Lig', 'odds': [3.28, 2.45, 1.87, 1.15, 2.65, 2.16, 1.28, 4.3, 1.56, 2.67], 'ht': '0-1', 'ft': '0-1'},
        {'day': '2026-12-10', 'time': '18:00', 'code': '3364031', 'home': 'Petrojet', 'away': 'Pyramids', 'league': 'Mısır Premier Lig', 'odds': [5.67, 3.6, 1.26, 1.61, 1.59, 1.75, 1.47, 5.81, 2.07, 1.69], 'ht': '0-2', 'ft': '0-2'},
        {'day': '2026-12-10', 'time': '18:00', 'code': '3365994', 'home': 'Asyut Petroleum', 'away': 'ZED', 'league': 'Mısır Premier Lig', 'odds': [3.61, 2.78, 1.64, 1.32, 2.03, 1.84, 1.42, 4.37, 1.73, 2.26], 'ht': '0-1', 'ft': '0-2'},
        {'day': '2026-12-10', 'time': '18:30', 'code': '3366048', 'home': 'K. Almaty', 'away': 'Un. Craiova', 'league': 'UEFA Konferans Ligi', 'odds': [2.58, 2.86, 2.16, 1.53, 1.84, 1.61, 1.72, 3.24, 1.87, 2.8], 'ht': '0-2', 'ft': '0-3'},
        {'day': '2026-12-10', 'time': '20:45', 'code': '3365827', 'home': 'NK Celje', 'away': 'Olympiakos', 'league': 'UEFA Avrupa Ligi', 'odds': [4.66, 3.72, 1.39, 1.91, 1.47, 1.54, 1.81, 4.87, 2.2, 1.84], 'ht': '1-0', 'ft': '1-1'},
        {'day': '2026-12-10', 'time': '20:45', 'code': '3365843', 'home': 'Ararat', 'away': 'NEC Nijmegen', 'league': 'UEFA Avrupa Ligi', 'odds': [5.75, 4.78, 1.23, 2.63, 1.22, 1.4, 2.07, 5.39, 2.57, 1.59], 'ht': '2-1', 'ft': '2-3'},
        {'day': '2026-12-10', 'time': '20:45', 'code': '3365864', 'home': 'Omonia', 'away': 'Celtic', 'league': 'UEFA Avrupa Ligi', 'odds': [2.75, 3.22, 1.9, 2.11, 1.37, 1.32, 2.26, 3.17, 2.17, 2.36], 'ht': '2-1', 'ft': '2-3'},
        {'day': '2026-12-10', 'time': '20:45', 'code': '3365873', 'home': 'J. Bialystok', 'away': 'Crystal Palace', 'league': 'UEFA Avrupa Ligi', 'odds': [3.94, 3.68, 1.48, 2.13, 1.36, 1.4, 2.05, 4.21, 2.25, 1.93], 'ht': '2-1', 'ft': '2-2'},
        {'day': '2026-12-10', 'time': '20:45', 'code': '3365886', 'home': 'Rennes', 'away': 'D. Zagreb', 'league': 'UEFA Avrupa Ligi', 'odds': [1.55, 3.48, 3.71, 1.93, 1.47, 1.46, 1.94, 2.04, 2.14, 4.12], 'ht': '0-1', 'ft': '2-1'},
        {'day': '2026-12-10', 'time': '20:45', 'code': '3365982', 'home': 'AZ Alkmaar', 'away': 'Sturm Graz', 'league': 'UEFA Avrupa Ligi', 'odds': [1.22, 4.59, 6.23, 2.27, 1.31, 1.53, 1.84, 1.6, 2.47, 5.86], 'ht': '0-0', 'ft': '1-0'},
        {'day': '2026-12-10', 'time': '20:45', 'code': '3365985', 'home': 'HB Sheva', 'away': 'Juventus', 'league': 'UEFA Avrupa Ligi', 'odds': [7.47, 5.27, 1.14, 2.49, 1.25, 1.54, 1.81, 6.6, 2.63, 1.49], 'ht': '0-3', 'ft': '1-5'},
        {'day': '2026-12-10', 'time': '20:45', 'code': '3366025', 'home': 'Marsilya', 'away': 'Celta Vigo', 'league': 'UEFA Avrupa Ligi', 'odds': [2.12, 2.98, 2.55, 1.61, 1.72, 1.55, 1.8, 2.74, 1.92, 3.18], 'ht': '0-0', 'ft': '1-1'},
        {'day': '2026-12-10', 'time': '20:45', 'code': '3366096', 'home': 'Anderlecht', 'away': 'Hoffenheim', 'league': 'UEFA Avrupa Ligi', 'odds': [2.27, 3.28, 2.2, 2.21, 1.34, 1.29, 2.36, 2.73, 2.19, 2.65], 'ht': '0-3', 'ft': '1-4'},
        {'day': '2026-12-10', 'time': '20:45', 'code': '3365840', 'home': 'Brann', 'away': 'Braga', 'league': 'UEFA Konferans Ligi', 'odds': [3.23, 3.27, 1.71, 1.86, 1.5, 1.45, 1.96, 3.71, 2.08, 2.21], 'ht': '0-0', 'ft': '1-0'},
        {'day': '2026-12-10', 'time': '20:45', 'code': '3365881', 'home': 'Iberia 1999', 'away': 'Kızıl Yıldız', 'league': 'UEFA Konferans Ligi', 'odds': [4.5, 3.75, 1.41, 2.01, 1.42, 1.48, 1.9, 4.7, 2.24, 1.85], 'ht': '0-0', 'ft': '0-1'},
        {'day': '2026-12-10', 'time': '20:45', 'code': '3365907', 'home': 'Trabzonspor', 'away': 'Jablonec', 'league': 'UEFA Konferans Ligi', 'odds': [1.37, 3.95, 4.57, 2.09, 1.38, 1.47, 1.92, 1.81, 2.28, 4.75], 'ht': '1-0', 'ft': '2-0'},
        {'day': '2026-12-10', 'time': '20:45', 'code': '3365980', 'home': 'Kopenhag', 'away': 'Lugano', 'league': 'UEFA Konferans Ligi', 'odds': [1.54, 3.38, 3.9, 1.83, 1.53, 1.51, 1.85, 2.02, 2.11, 4.29], 'ht': '1-1', 'ft': '1-1'},
        {'day': '2026-12-10', 'time': '20:45', 'code': '3366052', 'home': 'Riga', 'away': 'Atalanta', 'league': 'UEFA Konferans Ligi', 'odds': [4.12, 3.78, 1.44, 2.14, 1.36, 1.41, 2.03, 4.36, 2.26, 1.89], 'ht': '0-2', 'ft': '1-6'},
        {'day': '2026-12-10', 'time': '20:45', 'code': '3366053', 'home': 'Kuopion', 'away': 'CSKA Sofya', 'league': 'UEFA Konferans Ligi', 'odds': [3.68, 3.28, 1.6, 1.83, 1.53, 1.49, 1.89, 4.09, 2.09, 2.09], 'ht': '0-1', 'ft': '0-1'},
        {'day': '2026-12-10', 'time': '20:45', 'code': '3366055', 'home': 'Lincoln Red', 'away': 'Midtjylland', 'league': 'UEFA Konferans Ligi', 'odds': [6.93, 4.97, 1.17, 2.38, 1.28, 1.54, 1.81, 6.29, 2.56, 1.53], 'ht': '0-1', 'ft': '0-4'},
        {'day': '2026-12-10', 'time': '20:45', 'code': '3366115', 'home': 'Freiburg', 'away': 'Panathinaikos', 'league': 'UEFA Konferans Ligi', 'odds': [1.57, 3.38, 3.75, 1.76, 1.59, 1.55, 1.8, 2.09, 2.06, 4.24], 'ht': '0-1', 'ft': '2-1'},
        {'day': '2026-12-10', 'time': '20:45', 'code': '3365900', 'home': 'Getafe', 'away': 'Inter Escaldes', 'league': 'UEFA Konferans Ligi', 'odds': [1.05, 6.21, 12.6, 2.02, 1.41, 2.16, 1.35, 1.39, 2.6, 10.4], 'ht': '0-1', 'ft': '4-1'},
        {'day': '2026-12-10', 'time': '21:00', 'code': '3365834', 'home': 'Ghazl El Mahallah', 'away': 'El Ahly (Mıs)', 'league': 'Mısır Premier Lig', 'odds': [4.9, 3.31, 1.35, 1.41, 1.85, 1.91, 1.38, 5.51, 1.88, 1.88], 'ht': '1-1', 'ft': '1-2'},
        {'day': '2026-12-10', 'time': '21:00', 'code': '3365957', 'home': 'ABO Qair Semads', 'away': 'Smouha SC', 'league': 'Mısır Premier Lig', 'odds': [3.46, 2.5, 1.79, 1.17, 2.55, 2.12, 1.29, 4.44, 1.59, 2.55], 'ht': '0-0', 'ft': '1-0'},
        {'day': '2026-12-10', 'time': '22:00', 'code': '3448776', 'home': 'MC Alger', 'away': 'ES Setif', 'league': 'Cezayir 1. Lig', 'odds': [1.33, 3.27, 5.33, 1.38, 1.92, 2.01, 1.34, 1.84, 1.87, 5.91], 'ht': '0-1', 'ft': '1-1'},
        {'day': '2026-12-10', 'time': '23:00', 'code': '3365813', 'home': 'Lech Poznan', 'away': 'Ferencvaros', 'league': 'UEFA Avrupa Ligi', 'odds': [2.38, 3.05, 2.2, 1.84, 1.52, 1.41, 2.04, 2.9, 2.04, 2.73], 'ht': '1-1', 'ft': '2-1'},
        {'day': '2026-12-10', 'time': '23:00', 'code': '3365913', 'home': 'Lyon', 'away': 'U. S. Gilloise', 'league': 'UEFA Avrupa Ligi', 'odds': [1.92, 3.06, 2.83, 1.78, 1.57, 1.46, 1.95, 2.45, 2.02, 3.35], 'ht': '1-1', 'ft': '2-2'},
        {'day': '2026-12-10', 'time': '23:00', 'code': '3365934', 'home': 'Levski Sofya', 'away': 'Lillestrom', 'league': 'UEFA Avrupa Ligi', 'odds': [1.52, 3.35, 4.1, 1.7, 1.64, 1.61, 1.72, 2.03, 2.04, 4.55], 'ht': '1-1', 'ft': '3-3'},
        {'day': '2026-12-10', 'time': '23:00', 'code': '3365987', 'home': 'Salzburg', 'away': 'Sparta Prag', 'league': 'UEFA Avrupa Ligi', 'odds': [1.78, 3.28, 2.99, 2.15, 1.35, 1.32, 2.26, 2.22, 2.2, 3.37], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-10', 'time': '23:00', 'code': '3365992', 'home': 'B. Leverkusen', 'away': 'Beşiktaş', 'league': 'UEFA Avrupa Ligi', 'odds': [1.36, 4.08, 4.5, 2.46, 1.26, 1.35, 2.18, 1.77, 2.42, 4.53], 'ht': '1-0', 'ft': '4-0'},
        {'day': '2026-12-10', 'time': '23:00', 'code': '3366117', 'home': 'AC Milan', 'away': 'Sunderland', 'league': 'UEFA Avrupa Ligi', 'odds': [1.56, 3.33, 3.85, 1.72, 1.61, 1.57, 1.77, 2.08, 2.04, 4.32], 'ht': '3-0', 'ft': '3-0'},
        {'day': '2026-12-10', 'time': '23:00', 'code': '3366085', 'home': 'Bournemouth', 'away': 'Viktoria Plzen', 'league': 'UEFA Avrupa Ligi', 'odds': [1.05, 6.65, 10.7, 2.75, 1.19, 1.65, 1.67, 1.35, 2.9, 8.45], 'ht': '2-1', 'ft': '2-3'},
        {'day': '2026-12-10', 'time': '23:00', 'code': '3365819', 'home': 'Thun', 'away': 'KAA Gent', 'league': 'UEFA Konferans Ligi', 'odds': [2.82, 3.23, 1.86, 1.85, 1.51, 1.43, 1.99, 3.36, 2.05, 2.4], 'ht': '2-2', 'ft': '2-3'},
        {'day': '2026-12-10', 'time': '23:00', 'code': '3365919', 'home': 'St. Truidense', 'away': 'Ajax', 'league': 'UEFA Konferans Ligi', 'odds': [2.92, 3.34, 1.78, 2.09, 1.38, 1.35, 2.19, 3.36, 2.16, 2.26], 'ht': '0-0', 'ft': '2-0'},
        {'day': '2026-12-10', 'time': '23:00', 'code': '3365928', 'home': 'Hajduk Split', 'away': 'Nordsjælland', 'league': 'UEFA Konferans Ligi', 'odds': [1.97, 3.09, 2.71, 1.82, 1.53, 1.43, 1.99, 2.5, 2.03, 3.23], 'ht': '0-2', 'ft': '0-4'},
        {'day': '2026-12-10', 'time': '23:00', 'code': '3365965', 'home': 'KF Egnatia R.', 'away': 'Zalgiris Kaunas', 'league': 'UEFA Konferans Ligi', 'odds': [1.61, 3.28, 3.63, 1.76, 1.58, 1.53, 1.83, 2.13, 2.05, 4.11], 'ht': '1-0', 'ft': '3-1'},
        {'day': '2026-12-10', 'time': '23:00', 'code': '3365998', 'home': 'AGF Aarhus', 'away': 'Twente', 'league': 'UEFA Konferans Ligi', 'odds': [3.51, 3.42, 1.6, 1.95, 1.46, 1.43, 1.98, 3.93, 2.14, 2.09], 'ht': '0-0', 'ft': '1-0'},
        {'day': '2026-12-10', 'time': '23:00', 'code': '3366035', 'home': 'Hearts', 'away': 'Banja Luka', 'league': 'UEFA Konferans Ligi', 'odds': [1.43, 3.65, 4.35, 2.16, 1.35, 1.41, 2.04, 1.84, 2.3, 4.47], 'ht': '0-0', 'ft': '1-0'},
        {'day': '2026-12-10', 'time': '23:00', 'code': '3366060', 'home': 'Brighton', 'away': 'Monaco', 'league': 'UEFA Konferans Ligi', 'odds': [1.41, 3.82, 4.35, 2.08, 1.39, 1.45, 1.95, 1.85, 2.26, 4.56], 'ht': '1-0', 'ft': '2-2'},
        {'day': '2026-12-10', 'time': '23:00', 'code': '3366091', 'home': 'Mjallby', 'away': 'Pafos', 'league': 'UEFA Konferans Ligi', 'odds': [2.25, 2.99, 2.37, 1.66, 1.67, 1.52, 1.85, 2.85, 1.95, 2.98], 'ht': '0-1', 'ft': '0-1'},
        {'day': '2026-12-11', 'time': '11:40', 'code': '3368631', 'home': 'Adelaide Utd', 'away': 'Macarthur', 'league': 'Avustralya A-Ligi', 'odds': [2.11, 3.37, 2.32, 2.18, 1.35, 1.3, 2.31, 2.61, 2.17, 2.8], 'ht': '0-1', 'ft': '0-1'},
        {'day': '2026-12-11', 'time': '13:45', 'code': '3368464', 'home': 'Perth Glory', 'away': 'Melbourne City', 'league': 'Avustralya A-Ligi', 'odds': [2.79, 3.22, 1.88, 1.86, 1.51, 1.42, 2.01, 3.32, 2.06, 2.42], 'ht': '0-0', 'ft': '0-1'},
        {'day': '2026-12-11', 'time': '20:00', 'code': '3448719', 'home': 'USM Alger', 'away': 'MC Oran', 'league': 'Cezayir 1. Lig', 'odds': [1.64, 2.53, 4.11, 1.23, 2.32, 2.02, 1.33, 2.25, 1.67, 4.87], 'ht': '2-0', 'ft': '2-0'},
        {'day': '2026-12-11', 'time': '20:00', 'code': '3374681', 'home': 'Antalyaspor', 'away': 'Manisa FK', 'league': 'Türkiye 1. Lig', 'odds': [1.56, 3.15, 3.46, 1.68, 1.53, 1.49, 1.74, 2.06, 1.97, 3.94], 'ht': '1-1', 'ft': '2-1'},
        {'day': '2026-12-11', 'time': '20:00', 'code': '3368484', 'home': 'Çorum FK', 'away': 'Amed Sportif', 'league': 'Türkiye Süper Ligi', 'odds': [2.29, 3.07, 2.28, 1.77, 1.58, 1.45, 1.96, 2.86, 2.0, 2.85], 'ht': '0-2', 'ft': '0-4'},
        {'day': '2026-12-11', 'time': '20:30', 'code': '3373151', 'home': 'A. Bielefeld', 'away': 'Kaiserslautern', 'league': 'Almanya Bundesliga 2', 'odds': [1.75, 3.16, 3.21, 1.65, 1.67, 1.57, 1.78, 2.32, 1.97, 3.81], 'ht': '1-1', 'ft': '2-2'},
        {'day': '2026-12-11', 'time': '20:30', 'code': '3373373', 'home': 'Magdeburg', 'away': 'Nürnberg', 'league': 'Almanya Bundesliga 2', 'odds': [1.65, 3.52, 3.22, 2.36, 1.29, 1.29, 2.37, 2.08, 2.28, 3.53], 'ht': '0-0', 'ft': '1-1'},
        {'day': '2026-12-11', 'time': '21:00', 'code': '3422894', 'home': 'K. Marrakech', 'away': 'Moghreb', 'league': 'Fas Premier Ligi', 'odds': [1.32, 3.13, 5.91, 1.29, 2.13, 2.24, 1.25, 1.84, 1.81, 6.58], 'ht': '0-0', 'ft': '1-0'},
        {'day': '2026-12-11', 'time': '22:00', 'code': '3368517', 'home': 'Eupen', 'away': 'KAA Gent II', 'league': 'Belçika 2. Lig, İlk Etap', 'odds': [1.24, 4.04, 5.07, 2.2, 1.26, 1.4, 1.88, 1.61, 2.34, 4.96], 'ht': '2-1', 'ft': '4-2'},
        {'day': '2026-12-11', 'time': '22:00', 'code': '3368837', 'home': 'Excelsior V.', 'away': 'RFC Liege', 'league': 'Belçika 2. Lig, İlk Etap', 'odds': [1.76, 3.18, 2.74, 2.01, 1.34, 1.29, 2.1, 2.21, 2.09, 3.15], 'ht': '0-1', 'ft': '0-3'},
        {'day': '2026-12-11', 'time': '22:00', 'code': '3368349', 'home': 'Guingamp', 'away': 'Dijon', 'league': 'Fransa Ligue 2', 'odds': [1.93, 3.05, 2.81, 1.86, 1.5, 1.41, 2.04, 2.43, 2.07, 3.28], 'ht': '0-0', 'ft': '0-1'},
        {'day': '2026-12-11', 'time': '22:00', 'code': '3368513', 'home': 'Stade Laval.', 'away': 'Dunkerque', 'league': 'Fransa Ligue 2', 'odds': [2.03, 3.1, 2.59, 1.86, 1.51, 1.41, 2.04, 2.56, 2.05, 3.1], 'ht': '2-0', 'ft': '2-4'},
        {'day': '2026-12-11', 'time': '22:00', 'code': '3368622', 'home': 'Nantes', 'away': 'Annecy', 'league': 'Fransa Ligue 2', 'odds': [1.41, 3.57, 4.69, 1.77, 1.58, 1.63, 1.71, 1.89, 2.13, 4.99], 'ht': '2-2', 'ft': '2-2'},
        {'day': '2026-12-11', 'time': '22:00', 'code': '3368751', 'home': 'US Boulogne', 'away': 'Rodez AF', 'league': 'Fransa Ligue 2', 'odds': [1.99, 2.92, 2.82, 1.67, 1.66, 1.5, 1.86, 2.53, 1.96, 3.36], 'ht': '2-1', 'ft': '3-2'},
        {'day': '2026-12-11', 'time': '22:00', 'code': '3368779', 'home': 'AS Nancy', 'away': 'Clermont', 'league': 'Fransa Ligue 2', 'odds': [1.38, 3.61, 5.07, 1.67, 1.65, 1.73, 1.6, 1.86, 2.09, 5.39], 'ht': '0-0', 'ft': '1-1'},
        {'day': '2026-12-11', 'time': '22:00', 'code': '3368326', 'home': 'Jong AZ Alkmaar', 'away': 'NAC Breda', 'league': 'Hollanda 1. Lig', 'odds': [4.36, 4.02, 1.29, 2.6, 1.16, 1.25, 2.21, 4.3, 2.43, 1.65], 'ht': '0-1', 'ft': '1-2'},
        {'day': '2026-12-11', 'time': '22:00', 'code': '3368384', 'home': 'Jong Utrecht', 'away': 'Waalwijk', 'league': 'Hollanda 1. Lig', 'odds': [3.35, 3.51, 1.51, 2.44, 1.19, 1.22, 2.34, 3.56, 2.29, 1.89], 'ht': '0-1', 'ft': '1-2'},
        {'day': '2026-12-11', 'time': '22:00', 'code': '3368427', 'home': 'Emmen', 'away': 'Jong PSV', 'league': 'Hollanda 1. Lig', 'odds': [1.61, 3.53, 2.9, 2.72, 1.14, 1.16, 2.62, 1.99, 2.34, 3.15], 'ht': '3-0', 'ft': '4-1'},
        {'day': '2026-12-11', 'time': '22:00', 'code': '3368471', 'home': 'Heracles', 'away': 'Volendam', 'league': 'Hollanda 1. Lig', 'odds': [1.09, 5.54, 6.71, 3.28, 1.06, 1.29, 2.14, 1.39, 2.82, 5.77], 'ht': '3-0', 'ft': '4-0'},
        {'day': '2026-12-11', 'time': '22:00', 'code': '3368502', 'home': 'Jong Ajax', 'away': 'Maastricht', 'league': 'Hollanda 1. Lig', 'odds': [1.66, 3.37, 2.86, 2.37, 1.21, 1.21, 2.38, 2.06, 2.23, 3.17], 'ht': '2-0', 'ft': '4-1'},
        {'day': '2026-12-11', 'time': '22:00', 'code': '3368651', 'home': 'Graafschap', 'away': 'Dordrecht', 'league': 'Hollanda 1. Lig', 'odds': [1.31, 3.86, 4.42, 2.2, 1.26, 1.35, 1.97, 1.7, 2.29, 4.48], 'ht': '1-0', 'ft': '2-0'},
        {'day': '2026-12-11', 'time': '22:00', 'code': '3368655', 'home': 'Roda', 'away': 'Den Bosch', 'league': 'Hollanda 1. Lig', 'odds': [1.64, 3.29, 3.02, 2.31, 1.23, 1.23, 2.32, 2.02, 2.22, 3.29], 'ht': '2-0', 'ft': '3-0'},
        {'day': '2026-12-11', 'time': '22:00', 'code': '3368667', 'home': 'Almere City', 'away': 'VVV Venlo', 'league': 'Hollanda 1. Lig', 'odds': [1.47, 3.56, 3.52, 2.59, 1.16, 1.2, 2.43, 1.83, 2.36, 3.64], 'ht': '2-1', 'ft': '6-2'},
        {'day': '2026-12-11', 'time': '22:00', 'code': '3368675', 'home': 'Vitesse', 'away': 'Helmond', 'league': 'Hollanda 1. Lig', 'odds': [1.47, 3.45, 3.65, 1.99, 1.34, 1.36, 1.95, 1.9, 2.14, 3.95], 'ht': '3-0', 'ft': '4-0'},
        {'day': '2026-12-11', 'time': '22:00', 'code': '3368767', 'home': 'TOP Oss', 'away': 'Eindhoven', 'league': 'Hollanda 1. Lig', 'odds': [1.91, 3.08, 2.5, 1.94, 1.36, 1.3, 2.08, 2.38, 2.06, 2.94], 'ht': '1-0', 'ft': '2-0'},
        {'day': '2026-12-11', 'time': '22:30', 'code': '3372991', 'home': 'Hamburg', 'away': 'Schalke 04', 'league': 'Almanya Bundesliga', 'odds': [2.04, 3.08, 2.59, 1.81, 1.54, 1.43, 1.99, 2.58, 2.02, 3.12], 'ht': '0-3', 'ft': '1-3'},
        {'day': '2026-12-11', 'time': '22:30', 'code': '3376005', 'home': 'Almeria', 'away': 'Albacete', 'league': 'İspanya 2. Lig', 'odds': [1.52, 3.44, 3.96, 1.89, 1.49, 1.48, 1.9, 1.99, 2.14, 4.3], 'ht': '2-1', 'ft': '3-3'},
        {'day': '2026-12-11', 'time': '22:45', 'code': '3368594', 'home': 'KRC Genk', 'away': 'O. H. Leuven', 'league': 'Belçika Pro Lig', 'odds': [1.36, 4.02, 4.55, 2.27, 1.31, 1.41, 2.05, 1.78, 2.35, 4.64], 'ht': '0-0', 'ft': '0-2'},
        {'day': '2026-12-11', 'time': '22:45', 'code': '3368496', 'home': 'Auxerre', 'away': 'Toulouse', 'league': 'Fransa Ligue 1', 'odds': [3.6, 3.25, 1.63, 1.78, 1.57, 1.52, 1.84, 4.06, 2.06, 2.14], 'ht': '0-0', 'ft': '1-1'},
        {'day': '2026-12-11', 'time': '22:45', 'code': '3368665', 'home': 'Udinese', 'away': 'Frosinone', 'league': 'İtalya Serie A', 'odds': [2.73, 3.31, 1.88, 2.26, 1.32, 1.28, 2.38, 3.12, 2.22, 2.32], 'ht': '1-2', 'ft': '2-3'},
        {'day': '2026-12-11', 'time': '23:00', 'code': '3422887', 'home': 'Wydad Temara', 'away': 'Fus Rabat', 'league': 'Fas Premier Ligi', 'odds': [2.71, 2.49, 2.1, 1.18, 2.48, 2.02, 1.33, 3.64, 1.58, 2.93], 'ht': '2-3', 'ft': '3-3'},
        {'day': '2026-12-11', 'time': '23:00', 'code': '3368320', 'home': 'Bolton', 'away': 'Wrexham', 'league': 'İngiltere Championship', 'odds': [2.29, 3.04, 2.3, 1.69, 1.65, 1.5, 1.88, 2.89, 1.96, 2.9], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-11', 'time': '23:00', 'code': '3374876', 'home': 'Elche', 'away': 'Sevilla', 'league': 'İspanya La Liga', 'odds': [3.41, 3.1, 1.71, 1.63, 1.71, 1.59, 1.74, 3.99, 1.96, 2.26], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-11', 'time': '23:15', 'code': '3375390', 'home': 'A. de Viseu', 'away': 'Arouca', 'league': 'Portekiz Premier Lig', 'odds': [2.34, 2.91, 2.32, 1.58, 1.76, 1.57, 1.78, 2.98, 1.9, 2.95], 'ht': '0-1', 'ft': '1-1'},
        {'day': '2026-12-12', 'time': '07:00', 'code': '3373500', 'home': 'Auckland', 'away': 'Sydney', 'league': 'Avustralya A-Ligi', 'odds': [2.13, 3.09, 2.45, 1.72, 1.62, 1.49, 1.89, 2.73, 1.97, 3.06], 'ht': '0-0', 'ft': '0-1'},
        {'day': '2026-12-12', 'time': '08:00', 'code': '3372823', 'home': 'Cerezo Osaka', 'away': 'Machida Zelvia', 'league': 'Japonya J Ligi', 'odds': [3.19, 3.13, 1.76, 1.67, 1.65, 1.55, 1.8, 3.77, 1.98, 2.32], 'ht': '1-0', 'ft': '1-2'},
        {'day': '2026-12-12', 'time': '08:00', 'code': '3372943', 'home': 'Shimizu', 'away': 'Vissel Kobe', 'league': 'Japonya J Ligi', 'odds': [3.13, 2.95, 1.84, 1.52, 1.85, 1.66, 1.66, 3.81, 1.88, 2.46], 'ht': '0-2', 'ft': '3-2'},
        {'day': '2026-12-12', 'time': '09:00', 'code': '3373511', 'home': 'C. C. Mariners', 'away': 'Brisbane Roar', 'league': 'Avustralya A-Ligi', 'odds': [3.02, 3.23, 1.78, 1.96, 1.45, 1.39, 2.08, 3.47, 2.11, 2.27], 'ht': '0-1', 'ft': '0-1'},
        {'day': '2026-12-12', 'time': '10:00', 'code': '3373134', 'home': 'Gamba Osaka', 'away': 'Tokyo Verdy', 'league': 'Japonya J Ligi', 'odds': [1.51, 3.31, 4.21, 1.62, 1.72, 1.68, 1.65, 2.04, 2.01, 4.72], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-12', 'time': '11:40', 'code': '3373110', 'home': 'Melbourne V.', 'away': 'Newcastle Utd Jets', 'league': 'Avustralya A-Ligi', 'odds': [1.73, 3.46, 2.99, 2.32, 1.29, 1.29, 2.37, 2.18, 2.26, 3.35], 'ht': '1-0', 'ft': '2-1'},
        {'day': '2026-12-12', 'time': '13:30', 'code': '3374318', 'home': 'Sivasspor', 'away': 'F. Karagümrük', 'league': 'Türkiye 1. Lig', 'odds': [2.73, 2.92, 1.86, 1.61, 1.59, 1.47, 1.76, 3.28, 1.9, 2.4], 'ht': '0-2', 'ft': '1-2'},
        {'day': '2026-12-12', 'time': '13:30', 'code': '3375050', 'home': 'A. Keçiörengücü', 'away': 'Mardin 1969', 'league': 'Türkiye 1. Lig', 'odds': [1.76, 3.11, 2.8, 1.84, 1.41, 1.35, 1.96, 2.24, 2.02, 3.27], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-12', 'time': '13:30', 'code': '3373348', 'home': 'Erzurumspor FK', 'away': 'Kasımpaşa', 'league': 'Türkiye Süper Ligi', 'odds': [2.18, 2.9, 2.52, 1.53, 1.83, 1.61, 1.72, 2.83, 1.87, 3.19], 'ht': '0-1', 'ft': '0-1'},
        {'day': '2026-12-12', 'time': '14:00', 'code': '3372685', 'home': 'CD Feirense', 'away': 'Uniao Leiria', 'league': 'Portekiz 2. Lig', 'odds': [2.88, 2.84, 1.83, 1.56, 1.65, 1.51, 1.72, 3.43, 1.88, 2.36], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-12', 'time': '15:00', 'code': '3372903', 'home': 'Hertha Berlin', 'away': 'Darmstadt 98', 'league': 'Almanya Bundesliga 2', 'odds': [1.17, 5.02, 6.9, 2.55, 1.23, 1.48, 1.9, 1.52, 2.62, 6.17], 'ht': '1-1', 'ft': '1-1'},
        {'day': '2026-12-12', 'time': '15:00', 'code': '3373078', 'home': 'Braunschweig', 'away': 'Karlsruhe', 'league': 'Almanya Bundesliga 2', 'odds': [1.78, 3.34, 2.95, 2.05, 1.41, 1.35, 2.15, 2.26, 2.14, 3.4], 'ht': '4-1', 'ft': '4-2'},
        {'day': '2026-12-12', 'time': '15:00', 'code': '3373337', 'home': 'Holstein Kiel', 'away': 'Hannover 96', 'league': 'Almanya Bundesliga 2', 'odds': [2.2, 3.15, 2.33, 1.97, 1.44, 1.35, 2.15, 2.69, 2.1, 2.83], 'ht': '4-0', 'ft': '4-0'},
        {'day': '2026-12-12', 'time': '15:30', 'code': '3372870', 'home': 'Preston', 'away': 'Middlesbrough', 'league': 'İngiltere Championship', 'odds': [5.31, 4.13, 1.29, 2.11, 1.37, 1.52, 1.84, 5.27, 2.34, 1.72], 'ht': '0-1', 'ft': '1-3'},
        {'day': '2026-12-12', 'time': '15:30', 'code': '3372929', 'home': 'QPR', 'away': 'Watford', 'league': 'İngiltere Championship', 'odds': [1.32, 3.91, 5.32, 1.88, 1.49, 1.62, 1.72, 1.77, 2.23, 5.41], 'ht': '2-1', 'ft': '3-2'},
        {'day': '2026-12-12', 'time': '15:30', 'code': '3372956', 'home': 'Stoke City', 'away': 'W. Bromwich', 'league': 'İngiltere Championship', 'odds': [2.63, 2.88, 2.11, 1.51, 1.85, 1.64, 1.7, 3.32, 1.86, 2.76], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-12', 'time': '16:00', 'code': '3373259', 'home': 'Red Star', 'away': 'Grenoble', 'league': 'Fransa Ligue 2', 'odds': [1.42, 3.5, 4.7, 1.67, 1.66, 1.7, 1.64, 1.92, 2.07, 5.08], 'ht': '0-0', 'ft': '1-0'},
        {'day': '2026-12-12', 'time': '16:00', 'code': '3373320', 'home': 'Pau', 'away': 'St Etienne', 'league': 'Fransa Ligue 2', 'odds': [4.0, 3.26, 1.55, 1.72, 1.61, 1.57, 1.77, 4.42, 2.06, 2.05], 'ht': '1-2', 'ft': '3-3'},
        {'day': '2026-12-12', 'time': '16:00', 'code': '3438627', 'home': 'Club Africain', 'away': 'Js Omrane', 'league': 'Tunus 1. Lig', 'odds': [1.11, 4.15, 9.78, 1.44, 1.81, 2.47, 1.18, 1.52, 2.07, 9.52], 'ht': '1-0', 'ft': '2-0'},
        {'day': '2026-12-12', 'time': '16:00', 'code': '3375340', 'home': 'Pendikspor', 'away': 'Muğlaspor', 'league': 'Türkiye 1. Lig', 'odds': [1.76, 2.92, 2.97, 1.59, 1.62, 1.5, 1.72, 2.29, 1.9, 3.52], 'ht': '1-2', 'ft': '1-2'},
        {'day': '2026-12-12', 'time': '16:00', 'code': '3372928', 'home': 'Alanyaspor', 'away': 'Samsunspor', 'league': 'Türkiye Süper Ligi', 'odds': [2.09, 2.99, 2.57, 1.71, 1.63, 1.48, 1.9, 2.66, 1.97, 3.14], 'ht': '0-2', 'ft': '1-2'},
        {'day': '2026-12-12', 'time': '16:00', 'code': '3375451', 'home': 'Leganes', 'away': 'AD Ceuta', 'league': 'İspanya 2. Lig', 'odds': [1.64, 3.23, 3.57, 1.77, 1.58, 1.52, 1.84, 2.15, 2.05, 4.04], 'ht': '1-1', 'ft': '3-3'},
        {'day': '2026-12-12', 'time': '16:00', 'code': '3374406', 'home': 'Levante', 'away': 'Alaves', 'league': 'İspanya La Liga', 'odds': [2.35, 2.92, 2.32, 1.66, 1.67, 1.5, 1.87, 2.92, 1.95, 2.88], 'ht': '2-0', 'ft': '3-3'},
        {'day': '2026-12-12', 'time': '17:00', 'code': '3372844', 'home': 'Penafiel', 'away': 'Leixoes', 'league': 'Portekiz 2. Lig', 'odds': [2.23, 2.82, 2.25, 1.59, 1.61, 1.46, 1.78, 2.78, 1.88, 2.8], 'ht': '1-1', 'ft': '1-1'},
        {'day': '2026-12-12', 'time': '17:00', 'code': '3372944', 'home': 'Cagliari', 'away': 'Venezia', 'league': 'İtalya Serie A', 'odds': [2.32, 2.86, 2.39, 1.59, 1.76, 1.55, 1.79, 2.92, 1.9, 2.99], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-12', 'time': '17:00', 'code': '3372962', 'home': 'AC Pisa', 'away': 'Ascoli', 'league': 'İtalya Serie B', 'odds': [1.63, 3.21, 3.64, 1.78, 1.56, 1.5, 1.87, 2.12, 2.07, 4.07], 'ht': '1-1', 'ft': '1-1'},
        {'day': '2026-12-12', 'time': '17:00', 'code': '3373275', 'home': 'Mantova 1911', 'away': 'Benevento', 'league': 'İtalya Serie B', 'odds': [1.89, 3.01, 2.95, 1.76, 1.59, 1.47, 1.93, 2.41, 2.02, 3.45], 'ht': '0-0', 'ft': '1-1'},
        {'day': '2026-12-12', 'time': '17:00', 'code': '3373596', 'home': 'Juve Stabia', 'away': 'Padova', 'league': 'İtalya Serie B', 'odds': [1.74, 3.03, 3.36, 1.62, 1.71, 1.59, 1.76, 2.3, 1.96, 3.91], 'ht': '1-1', 'ft': '2-1'},
        {'day': '2026-12-12', 'time': '17:30', 'code': '3372687', 'home': 'B. Dortmund', 'away': 'Augsburg', 'league': 'Almanya Bundesliga', 'odds': [1.3, 4.35, 4.87, 2.63, 1.22, 1.34, 2.2, 1.69, 2.5, 4.76], 'ht': '4-0', 'ft': '4-2'},
        {'day': '2026-12-12', 'time': '17:30', 'code': '3372838', 'home': 'Köln', 'away': 'Leipzig', 'league': 'Almanya Bundesliga', 'odds': [3.15, 3.64, 1.65, 2.68, 1.21, 1.22, 2.62, 3.42, 2.38, 2.05], 'ht': '3-1', 'ft': '4-1'},
        {'day': '2026-12-12', 'time': '17:30', 'code': '3373002', 'home': 'Stuttgart', 'away': 'Union Berlin', 'league': 'Almanya Bundesliga', 'odds': [1.17, 5.05, 6.5, 2.65, 1.22, 1.44, 1.98, 1.53, 2.63, 5.89], 'ht': '1-0', 'ft': '2-1'},
        {'day': '2026-12-12', 'time': '17:30', 'code': '3373603', 'home': 'Paderborn', 'away': 'Elversberg', 'league': 'Almanya Bundesliga', 'odds': [2.03, 3.28, 2.48, 2.25, 1.32, 1.28, 2.39, 2.48, 2.2, 2.9], 'ht': '0-2', 'ft': '1-4'},
        {'day': '2026-12-12', 'time': '18:00', 'code': '3373218', 'home': 'Sporting Hasselt', 'away': 'RSC Anderlecht U23', 'league': 'Belçika 2. Lig, İlk Etap', 'odds': [1.44, 3.76, 3.49, 2.62, 1.16, 1.2, 2.4, 1.82, 2.36, 3.66], 'ht': '1-0', 'ft': '3-1'},
        {'day': '2026-12-12', 'time': '18:00', 'code': '3373397', 'home': 'RFC Seraing', 'away': 'Beerschot', 'league': 'Belçika 2. Lig, İlk Etap', 'odds': [3.96, 3.49, 1.41, 1.87, 1.41, 1.44, 1.81, 4.28, 2.11, 1.85], 'ht': '0-2', 'ft': '1-2'},
        {'day': '2026-12-12', 'time': '18:00', 'code': '3373099', 'home': 'Kortrijk', 'away': 'Lommel SK', 'league': 'Belçika Pro Lig', 'odds': [1.93, 3.21, 2.7, 2.04, 1.41, 1.34, 2.2, 2.4, 2.14, 3.16], 'ht': '0-1', 'ft': '1-1'},
        {'day': '2026-12-12', 'time': '18:00', 'code': '3373062', 'home': 'Wolverhampton', 'away': 'Millwall', 'league': 'İngiltere Championship', 'odds': [1.29, 4.02, 5.65, 1.97, 1.44, 1.59, 1.74, 1.71, 2.3, 5.58], 'ht': '0-0', 'ft': '1-1'},
        {'day': '2026-12-12', 'time': '18:00', 'code': '3373075', 'home': 'Charlton', 'away': 'Swansea City', 'league': 'İngiltere Championship', 'odds': [2.85, 3.04, 1.92, 1.65, 1.67, 1.53, 1.82, 3.45, 1.96, 2.5], 'ht': '1-0', 'ft': '1-1'},
        {'day': '2026-12-12', 'time': '18:00', 'code': '3373141', 'home': 'Blackburn R.', 'away': 'Derby County', 'league': 'İngiltere Championship', 'odds': [1.87, 3.02, 2.99, 1.68, 1.65, 1.52, 1.84, 2.43, 1.97, 3.55], 'ht': '0-0', 'ft': '0-1'},
        {'day': '2026-12-12', 'time': '18:00', 'code': '3373305', 'home': 'Cardiff City', 'away': 'Southampton', 'league': 'İngiltere Championship', 'odds': [2.55, 3.51, 1.9, 2.74, 1.19, 1.19, 2.78, 2.91, 2.36, 2.32], 'ht': '0-0', 'ft': '4-1'},
        {'day': '2026-12-12', 'time': '18:00', 'code': '3373468', 'home': 'Portsmouth', 'away': 'Birmingham', 'league': 'İngiltere Championship', 'odds': [2.6, 2.92, 2.11, 1.54, 1.81, 1.61, 1.72, 3.28, 1.88, 2.76], 'ht': '0-0', 'ft': '0-1'},
        {'day': '2026-12-12', 'time': '18:00', 'code': '3373480', 'home': 'Sheffield Utd', 'away': 'Burnley', 'league': 'İngiltere Championship', 'odds': [1.59, 3.37, 3.6, 1.82, 1.53, 1.5, 1.86, 2.11, 2.08, 4.07], 'ht': '3-0', 'ft': '3-0'},
        {'day': '2026-12-12', 'time': '18:00', 'code': '3373543', 'home': 'West Ham', 'away': 'Bristol City', 'league': 'İngiltere Championship', 'odds': [1.23, 4.46, 6.0, 2.14, 1.36, 1.57, 1.78, 1.64, 2.39, 5.79], 'ht': '0-0', 'ft': '2-0'},
        {'day': '2026-12-12', 'time': '18:00', 'code': '3372963', 'home': 'Liverpool', 'away': 'Leeds Utd', 'league': 'İngiltere Premier Lig', 'odds': [1.59, 3.34, 3.65, 1.87, 1.5, 1.47, 1.92, 2.08, 2.11, 4.06], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-12', 'time': '18:00', 'code': '3372976', 'home': 'Ipswich Town', 'away': 'Newcastle Utd', 'league': 'İngiltere Premier Lig', 'odds': [3.05, 3.19, 1.78, 1.99, 1.43, 1.37, 2.12, 3.46, 2.14, 2.26], 'ht': '0-3', 'ft': '0-3'},
        {'day': '2026-12-12', 'time': '18:00', 'code': '3373033', 'home': 'Fulham', 'away': 'Brentford', 'league': 'İngiltere Premier Lig', 'odds': [2.62, 3.06, 2.02, 1.84, 1.52, 1.41, 2.03, 3.13, 2.05, 2.54], 'ht': '0-2', 'ft': '0-2'},
        {'day': '2026-12-12', 'time': '18:00', 'code': '3372912', 'home': 'Kilmarnock', 'away': 'Dundee', 'league': 'İskoçya Premiership', 'odds': [1.7, 3.25, 3.27, 2.02, 1.42, 1.37, 2.11, 2.16, 2.15, 3.64], 'ht': '0-1', 'ft': '3-1'},
        {'day': '2026-12-12', 'time': '18:00', 'code': '3372990', 'home': 'Falkirk', 'away': 'Aberdeen', 'league': 'İskoçya Premiership', 'odds': [2.11, 3.09, 2.49, 1.83, 1.53, 1.42, 2.01, 2.64, 2.03, 3.03], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-12', 'time': '18:00', 'code': '3373153', 'home': 'Dundee Utd', 'away': 'St. Mirren', 'league': 'İskoçya Premiership', 'odds': [1.43, 3.93, 4.0, 2.44, 1.27, 1.33, 2.24, 1.85, 2.37, 4.18], 'ht': '0-1', 'ft': '0-2'},
        {'day': '2026-12-12', 'time': '18:15', 'code': '3374844', 'home': 'Cadiz', 'away': 'CE Sabadell', 'league': 'İspanya 2. Lig', 'odds': [2.5, 2.69, 2.32, 1.39, 2.08, 1.75, 1.59, 3.23, 1.78, 3.04], 'ht': '2-0', 'ft': '2-2'},
        {'day': '2026-12-12', 'time': '18:15', 'code': '3375794', 'home': 'Villarreal', 'away': 'Vallecano', 'league': 'İspanya La Liga', 'odds': [1.44, 3.73, 4.21, 2.14, 1.36, 1.41, 2.02, 1.87, 2.27, 4.41], 'ht': '1-0', 'ft': '2-0'},
        {'day': '2026-12-12', 'time': '18:30', 'code': '3373383', 'home': 'Utrecht', 'away': 'F. Sittard', 'league': 'Hollanda Eredivisie', 'odds': [1.47, 3.58, 4.11, 2.14, 1.36, 1.4, 2.07, 1.9, 2.26, 4.29], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-12', 'time': '18:30', 'code': '3373237', 'home': 'Estoril Praia', 'away': 'Santa Clara', 'league': 'Portekiz Premier Lig', 'odds': [2.55, 2.88, 2.17, 1.55, 1.8, 1.59, 1.74, 3.19, 1.89, 2.8], 'ht': '1-0', 'ft': '2-0'},
        {'day': '2026-12-12', 'time': '19:00', 'code': '3422891', 'home': 'U. Sp. Amal Tiznit', 'away': 'CR Khemis Zemamra', 'league': 'Fas Premier Ligi', 'odds': [2.68, 2.57, 2.06, 1.25, 2.22, 1.86, 1.41, 3.52, 1.65, 2.81], 'ht': '0-1', 'ft': '1-1'},
        {'day': '2026-12-12', 'time': '19:00', 'code': '3375483', 'home': 'Bodrum FK', 'away': 'Iğdır FK', 'league': 'Türkiye 1. Lig', 'odds': [1.98, 2.91, 2.5, 1.51, 1.71, 1.55, 1.66, 2.61, 1.83, 3.16], 'ht': '1-0', 'ft': '1-2'},
        {'day': '2026-12-12', 'time': '19:15', 'code': '3373823', 'home': 'PSG', 'away': 'Paris', 'league': 'Fransa Ligue 1', 'odds': [1.23, 4.6, 5.9, 2.33, 1.29, 1.49, 1.89, 1.62, 2.47, 5.62], 'ht': '2-0', 'ft': '2-0'},
        {'day': '2026-12-12', 'time': '19:15', 'code': '3373848', 'home': 'AC Cesena', 'away': 'US Palermo', 'league': 'İtalya Serie B', 'odds': [3.08, 3.24, 1.76, 1.84, 1.52, 1.45, 1.96, 3.58, 2.07, 2.28], 'ht': '0-0', 'ft': '0-1'},
        {'day': '2026-12-12', 'time': '20:00', 'code': '3373905', 'home': 'Lecce', 'away': 'Sassuolo', 'league': 'İtalya Serie A', 'odds': [2.28, 2.98, 2.34, 1.77, 1.58, 1.44, 1.97, 2.82, 2.01, 2.88], 'ht': '0-1', 'ft': '0-1'},
        {'day': '2026-12-12', 'time': '20:15', 'code': '3373776', 'home': 'RAAL La Louviere', 'away': 'Antwerp', 'league': 'Belçika Pro Lig', 'odds': [2.06, 3.01, 2.62, 1.67, 1.65, 1.51, 1.86, 2.64, 1.96, 3.21], 'ht': '1-0', 'ft': '2-2'},
        {'day': '2026-12-12', 'time': '20:30', 'code': '3372872', 'home': "M'gladbach", 'away': 'E. Frankfurt', 'league': 'Almanya Bundesliga', 'odds': [2.46, 3.42, 1.99, 2.65, 1.22, 1.2, 2.74, 2.83, 2.33, 2.39], 'ht': '1-1', 'ft': '2-2'},
        {'day': '2026-12-12', 'time': '20:30', 'code': '3374123', 'home': 'Man. City', 'away': 'Chelsea', 'league': 'İngiltere Premier Lig', 'odds': [1.38, 4.02, 4.38, 2.48, 1.25, 1.34, 2.21, 1.78, 2.42, 4.43], 'ht': '0-1', 'ft': '3-3'},
        {'day': '2026-12-12', 'time': '20:30', 'code': '3376004', 'home': 'Real Oviedo', 'away': 'R. Sociedad B', 'league': 'İspanya 2. Lig', 'odds': [1.69, 3.15, 3.44, 1.7, 1.63, 1.54, 1.81, 2.22, 2.01, 3.96], 'ht': '1-0', 'ft': '2-1'},
        {'day': '2026-12-12', 'time': '20:45', 'code': '3373765', 'home': 'Heerenveen', 'away': 'Go Ahead Eagles', 'league': 'Hollanda Eredivisie', 'odds': [1.49, 3.82, 3.73, 2.65, 1.22, 1.26, 2.46, 1.89, 2.42, 3.88], 'ht': '0-0', 'ft': '3-0'},
        {'day': '2026-12-12', 'time': '21:00', 'code': '3422889', 'home': 'Hassan Jdidi', 'away': 'Hassania A.', 'league': 'Fas Premier Ligi', 'odds': [2.44, 2.68, 2.14, 1.37, 1.94, 1.67, 1.53, 3.15, 1.73, 2.83], 'ht': '0-0', 'ft': '2-0'},
        {'day': '2026-12-12', 'time': '21:00', 'code': '3374048', 'home': 'Lusitania', 'away': 'Tondela', 'league': 'Portekiz 2. Lig', 'odds': [2.29, 2.76, 2.23, 1.51, 1.72, 1.52, 1.69, 2.88, 1.83, 2.82], 'ht': '2-0', 'ft': '4-0'},
        {'day': '2026-12-12', 'time': '21:00', 'code': '3374100', 'home': 'Maritimo', 'away': 'Rio Ave', 'league': 'Portekiz Premier Lig', 'odds': [1.9, 2.96, 2.96, 1.57, 1.78, 1.6, 1.73, 2.5, 1.9, 3.59], 'ht': '0-1', 'ft': '1-2'},
        {'day': '2026-12-12', 'time': '21:30', 'code': '3374185', 'home': 'Sampdoria', 'away': 'LR Vicenza V.', 'league': 'İtalya Serie B', 'odds': [1.62, 3.11, 3.79, 1.53, 1.83, 1.72, 1.61, 2.2, 1.92, 4.42], 'ht': '1-0', 'ft': '2-1'},
        {'day': '2026-12-12', 'time': '22:00', 'code': '3373627', 'home': 'Francs Borains', 'away': 'Patro M.', 'league': 'Belçika 2. Lig, İlk Etap', 'odds': [2.38, 2.98, 2.04, 1.75, 1.47, 1.38, 1.92, 2.88, 1.96, 2.55], 'ht': '0-0', 'ft': '0-1'},
        {'day': '2026-12-12', 'time': '22:00', 'code': '3374164', 'home': 'Metz', 'away': 'Reims', 'league': 'Fransa Ligue 2', 'odds': [2.21, 3.1, 2.35, 1.9, 1.48, 1.39, 2.08, 2.73, 2.06, 2.86], 'ht': '1-1', 'ft': '1-2'},
        {'day': '2026-12-12', 'time': '22:30', 'code': '3373182', 'home': 'D. Dresden', 'away': 'E. Cottbus', 'league': 'Almanya Bundesliga 2', 'odds': [1.53, 3.64, 3.64, 2.38, 1.28, 1.3, 2.31, 1.96, 2.32, 3.87], 'ht': '2-0', 'ft': '3-0'},
        {'day': '2026-12-12', 'time': '22:45', 'code': '3373982', 'home': 'SK Beveren', 'away': 'Cercle Brugge', 'league': 'Belçika Pro Lig', 'odds': [2.04, 3.14, 2.55, 1.91, 1.47, 1.39, 2.08, 2.56, 2.08, 3.05], 'ht': '1-0', 'ft': '3-0'},
        {'day': '2026-12-12', 'time': '22:45', 'code': '3374238', 'home': 'Zulte Waregem', 'away': 'Standard Liege', 'league': 'Belçika Pro Lig', 'odds': [2.25, 3.13, 2.29, 1.86, 1.51, 1.41, 2.04, 2.79, 2.04, 2.83], 'ht': '3-1', 'ft': '4-2'},
        {'day': '2026-12-12', 'time': '22:45', 'code': '3373764', 'home': 'Angers', 'away': 'Strasbourg', 'league': 'Fransa Ligue 1', 'odds': [3.41, 3.32, 1.65, 1.95, 1.46, 1.41, 2.02, 3.82, 2.14, 2.13], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-12', 'time': '22:45', 'code': '3373769', 'home': 'Le Havre', 'away': 'Le Mans', 'league': 'Fransa Ligue 1', 'odds': [2.41, 2.99, 2.21, 1.78, 1.57, 1.44, 1.97, 2.94, 2.01, 2.75], 'ht': '1-0', 'ft': '2-0'},
        {'day': '2026-12-12', 'time': '22:45', 'code': '3373855', 'home': 'Brest', 'away': 'Troyes', 'league': 'Fransa Ligue 1', 'odds': [1.55, 3.32, 3.94, 1.75, 1.59, 1.56, 1.78, 2.05, 2.07, 4.37], 'ht': '0-0', 'ft': '0-1'},
        {'day': '2026-12-12', 'time': '22:45', 'code': '3373923', 'home': 'Nice', 'away': 'RC Lens', 'league': 'Fransa Ligue 1', 'odds': [2.02, 3.21, 2.52, 2.02, 1.41, 1.35, 2.19, 2.52, 2.12, 3.0], 'ht': '0-1', 'ft': '1-2'},
        {'day': '2026-12-12', 'time': '22:45', 'code': '3374286', 'home': 'Como 1907', 'away': 'Bologna', 'league': 'İtalya Serie A', 'odds': [1.38, 3.56, 5.11, 1.78, 1.57, 1.64, 1.69, 1.83, 2.16, 5.27], 'ht': '0-1', 'ft': '2-1'},
        {'day': '2026-12-12', 'time': '23:00', 'code': '3422893', 'home': 'CODM Meknes', 'away': 'R. Casablanca', 'league': 'Fas Premier Ligi', 'odds': [3.15, 2.51, 1.88, 1.25, 2.22, 1.86, 1.41, 3.93, 1.66, 2.55], 'ht': '1-1', 'ft': '3-2'},
        {'day': '2026-12-12', 'time': '23:00', 'code': '3374158', 'home': 'Zwolle', 'away': 'Excelsior', 'league': 'Hollanda Eredivisie', 'odds': [2.08, 3.07, 2.54, 1.9, 1.48, 1.39, 2.08, 2.58, 2.07, 3.03], 'ht': '0-2', 'ft': '0-2'},
        {'day': '2026-12-12', 'time': '23:00', 'code': '3374799', 'home': 'Las Palmas', 'away': 'Celta Vigo B', 'league': 'İspanya 2. Lig', 'odds': [1.41, 3.72, 4.46, 2.02, 1.41, 1.47, 1.91, 1.85, 2.24, 4.65], 'ht': '0-0', 'ft': '1-1'},
        {'day': '2026-12-12', 'time': '23:00', 'code': '3375799', 'home': 'Real Betis', 'away': 'Santander', 'league': 'İspanya La Liga', 'odds': [1.2, 5.15, 5.84, 3.29, 1.11, 1.29, 2.37, 1.53, 2.78, 5.27], 'ht': '0-1', 'ft': '1-1'},
        {'day': '2026-12-12', 'time': '23:30', 'code': '3374075', 'home': 'Gil Vicente', 'away': 'Sporting CP', 'league': 'Portekiz Premier Lig', 'odds': [4.32, 3.51, 1.46, 1.81, 1.54, 1.56, 1.78, 4.66, 2.13, 1.94], 'ht': '0-0', 'ft': '0-4'},
        {'day': '2026-12-13', 'time': '07:00', 'code': '3375932', 'home': 'Yokohama M.', 'away': 'V Varen', 'league': 'Japonya J Ligi', 'odds': [1.53, 3.44, 3.88, 1.84, 1.52, 1.51, 1.86, 2.02, 2.11, 4.28], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-13', 'time': '08:00', 'code': '3374428', 'home': 'S. Hiroshima', 'away': 'Kashima', 'league': 'Japonya J Ligi', 'odds': [1.81, 3.2, 2.98, 1.87, 1.5, 1.41, 2.02, 2.35, 2.07, 3.41], 'ht': '0-1', 'ft': '3-1'},
        {'day': '2026-12-13', 'time': '08:00', 'code': '3374569', 'home': 'Fagiano', 'away': 'Kashiwa', 'league': 'Japonya J Ligi', 'odds': [3.6, 3.26, 1.62, 1.72, 1.6, 1.55, 1.8, 4.11, 2.03, 2.15], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-13', 'time': '08:00', 'code': '3375055', 'home': 'Kyoto Sanga', 'away': 'JEF Utd', 'league': 'Japonya J Ligi', 'odds': [1.84, 3.08, 3.03, 1.64, 1.7, 1.56, 1.78, 2.42, 1.95, 3.64], 'ht': '0-2', 'ft': '1-3'},
        {'day': '2026-12-13', 'time': '09:00', 'code': '3374380', 'home': 'Fukuoka', 'away': 'Tokyo', 'league': 'Japonya J Ligi', 'odds': [6.21, 3.87, 1.28, 1.6, 1.72, 1.93, 1.47, 6.41, 2.1, 1.76], 'ht': '0-0', 'ft': '1-3'},
        {'day': '2026-12-13', 'time': '09:00', 'code': '3375529', 'home': 'Nagoya', 'away': 'M. Hollyhock', 'league': 'Japonya J Ligi', 'odds': [1.54, 3.31, 3.99, 1.68, 1.65, 1.61, 1.72, 2.07, 2.02, 4.47], 'ht': '1-0', 'ft': '1-1'},
        {'day': '2026-12-13', 'time': '09:00', 'code': '3375767', 'home': 'Urawa Red', 'away': 'Kawasaki Frontale', 'league': 'Japonya J Ligi', 'odds': [2.09, 3.19, 2.44, 2.08, 1.38, 1.32, 2.26, 2.56, 2.14, 2.9], 'ht': '0-1', 'ft': '0-3'},
        {'day': '2026-12-13', 'time': '11:00', 'code': '3374510', 'home': 'W. S. Wanderers', 'away': 'Wellington P.', 'league': 'Avustralya A-Ligi', 'odds': [1.71, 3.36, 3.16, 2.13, 1.37, 1.34, 2.2, 2.16, 2.2, 3.53], 'ht': '1-2', 'ft': '1-6'},
        {'day': '2026-12-13', 'time': '13:30', 'code': '3374866', 'home': 'Bandırmaspor', 'away': 'Kayserispor', 'league': 'Türkiye 1. Lig', 'odds': [3.7, 3.23, 1.5, 1.77, 1.47, 1.45, 1.79, 4.06, 2.04, 1.96], 'ht': '2-1', 'ft': '2-4'},
        {'day': '2026-12-13', 'time': '13:30', 'code': '3374964', 'home': 'Boluspor', 'away': 'İstanbulspor', 'league': 'Türkiye 1. Lig', 'odds': [2.45, 2.97, 1.99, 1.62, 1.58, 1.46, 1.78, 3.04, 1.9, 2.56], 'ht': '1-0', 'ft': '1-2'},
        {'day': '2026-12-13', 'time': '13:30', 'code': '3375898', 'home': 'Kocaelispor', 'away': 'Gençlerbirliği', 'league': 'Türkiye Süper Ligi', 'odds': [1.56, 3.28, 3.94, 1.63, 1.71, 1.65, 1.68, 2.1, 1.99, 4.48], 'ht': '2-1', 'ft': '2-1'},
        {'day': '2026-12-13', 'time': '14:00', 'code': '3374413', 'home': 'Sporting Lisbon B', 'away': 'Academica', 'league': 'Portekiz 2. Lig', 'odds': [1.71, 2.92, 3.13, 1.59, 1.62, 1.5, 1.72, 2.23, 1.9, 3.65], 'ht': '2-1', 'ft': '2-3'},
        {'day': '2026-12-13', 'time': '14:00', 'code': '3375132', 'home': 'S. Farense', 'away': 'Amarante', 'league': 'Portekiz 2. Lig', 'odds': [1.53, 3.01, 3.82, 1.47, 1.76, 1.67, 1.53, 2.07, 1.87, 4.4], 'ht': '0-1', 'ft': '0-2'},
        {'day': '2026-12-13', 'time': '14:30', 'code': '3374831', 'home': 'Lazio', 'away': 'AS Roma', 'league': 'İtalya Serie A', 'odds': [3.1, 3.13, 1.78, 2.07, 1.39, 1.34, 2.21, 3.45, 2.18, 2.22], 'ht': '1-1', 'ft': '2-1'},
        {'day': '2026-12-13', 'time': '15:30', 'code': '3372671', 'home': 'Osnabrück', 'away': 'St. Pauli', 'league': 'Almanya Bundesliga 2', 'odds': [3.04, 3.1, 1.82, 1.79, 1.55, 1.46, 1.95, 3.54, 2.04, 2.33], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-13', 'time': '15:30', 'code': '3373345', 'home': 'G. Furth', 'away': 'Wolfsburg', 'league': 'Almanya Bundesliga 2', 'odds': [3.11, 3.54, 1.67, 2.32, 1.3, 1.29, 2.33, 3.47, 2.26, 2.13], 'ht': '0-1', 'ft': '0-2'},
        {'day': '2026-12-13', 'time': '15:30', 'code': '3373560', 'home': 'Bochum', 'away': 'Heidenheim', 'league': 'Almanya Bundesliga 2', 'odds': [1.95, 3.3, 2.59, 2.22, 1.33, 1.29, 2.35, 2.41, 2.2, 3.02], 'ht': '2-1', 'ft': '4-2'},
        {'day': '2026-12-13', 'time': '15:30', 'code': '3375371', 'home': 'Anderlecht', 'away': 'Charleroi', 'league': 'Belçika Pro Lig', 'odds': [1.59, 3.41, 3.59, 1.89, 1.48, 1.47, 1.93, 2.08, 2.11, 4.02], 'ht': '0-0', 'ft': '3-0'},
        {'day': '2026-12-13', 'time': '16:00', 'code': '3438650', 'home': 'Stade Tunisien', 'away': 'Esperance T.', 'league': 'Tunus 1. Lig', 'odds': [3.43, 2.54, 1.78, 1.2, 2.42, 2.04, 1.32, 4.36, 1.62, 2.5], 'ht': '1-0', 'ft': '1-1'},
        {'day': '2026-12-13', 'time': '16:00', 'code': '3438649', 'home': 'Club Sportif Sfaxien', 'away': 'CS Hammam', 'league': 'Tunus 1. Lig', 'odds': [1.22, 3.42, 7.4, 1.32, 2.03, 2.37, 1.21, 1.69, 1.9, 7.78], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-13', 'time': '16:00', 'code': '3374852', 'home': 'Ümraniyespor', 'away': 'Batman Petrol', 'league': 'Türkiye 1. Lig', 'odds': [2.02, 2.9, 2.45, 1.62, 1.58, 1.45, 1.79, 2.57, 1.9, 3.01], 'ht': '0-0', 'ft': '2-0'},
        {'day': '2026-12-13', 'time': '16:00', 'code': '3375412', 'home': 'Rizespor', 'away': 'Başakşehir', 'league': 'Türkiye Süper Ligi', 'odds': [1.94, 3.35, 2.58, 2.36, 1.29, 1.25, 2.48, 2.38, 2.25, 2.98], 'ht': '1-0', 'ft': '2-0'},
        {'day': '2026-12-13', 'time': '16:00', 'code': '3375633', 'home': 'Göztepe', 'away': 'Konyaspor', 'league': 'Türkiye Süper Ligi', 'odds': [1.71, 3.14, 3.36, 1.69, 1.64, 1.54, 1.81, 2.25, 2.0, 3.9], 'ht': '1-0', 'ft': '3-1'},
        {'day': '2026-12-13', 'time': '16:00', 'code': '3375527', 'home': 'Eibar', 'away': 'S. Gijon', 'league': 'İspanya 2. Lig', 'odds': [1.67, 3.1, 3.56, 1.59, 1.74, 1.63, 1.7, 2.23, 1.96, 4.14], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-13', 'time': '16:00', 'code': '3375012', 'home': 'Atl Madrid', 'away': 'Valencia', 'league': 'İspanya La Liga', 'odds': [1.16, 4.78, 7.9, 1.91, 1.47, 1.84, 1.52, 1.55, 2.38, 7.33], 'ht': '2-2', 'ft': '2-2'},
        {'day': '2026-12-13', 'time': '16:30', 'code': '3375253', 'home': 'Groningen', 'away': 'Feyenoord', 'league': 'Hollanda Eredivisie', 'odds': [2.95, 3.51, 1.73, 2.47, 1.25, 1.25, 2.5, 3.29, 2.3, 2.16], 'ht': '3-2', 'ft': '6-5'},
        {'day': '2026-12-13', 'time': '16:30', 'code': '3375284', 'home': 'Willem II', 'away': 'ADO Den Haag', 'league': 'Hollanda Eredivisie', 'odds': [2.44, 3.16, 2.11, 1.98, 1.44, 1.35, 2.15, 2.93, 2.1, 2.61], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-13', 'time': '17:00', 'code': '3375595', 'home': 'Lorient', 'away': 'Lille', 'league': 'Fransa Ligue 1', 'odds': [2.66, 2.73, 2.18, 1.38, 2.1, 1.78, 1.56, 3.43, 1.77, 2.91], 'ht': '0-0', 'ft': '2-0'},
        {'day': '2026-12-13', 'time': '17:00', 'code': '3375637', 'home': 'Avs Futebol Sad', 'away': 'Portimonense', 'league': 'Portekiz 2. Lig', 'odds': [2.89, 2.88, 1.8, 1.56, 1.65, 1.51, 1.71, 3.46, 1.88, 2.35], 'ht': '0-0', 'ft': '1-0'},
        {'day': '2026-12-13', 'time': '17:00', 'code': '3375185', 'home': 'Lincoln City', 'away': 'Norwich City', 'league': 'İngiltere Championship', 'odds': [3.08, 3.3, 1.74, 1.78, 1.57, 1.49, 1.88, 3.65, 2.02, 2.31], 'ht': '2-1', 'ft': '2-2'},
        {'day': '2026-12-13', 'time': '17:00', 'code': '3375096', 'home': 'Arsenal', 'away': 'Bournemouth', 'league': 'İngiltere Premier Lig', 'odds': [1.39, 3.64, 4.81, 1.79, 1.56, 1.62, 1.71, 1.86, 2.14, 5.08], 'ht': '1-1', 'ft': '4-1'},
        {'day': '2026-12-13', 'time': '17:00', 'code': '3375713', 'home': 'Sunderland', 'away': 'Nottingham F.', 'league': 'İngiltere Premier Lig', 'odds': [2.77, 2.71, 2.12, 1.39, 2.08, 1.77, 1.57, 3.52, 1.78, 2.82], 'ht': '1-1', 'ft': '2-2'},
        {'day': '2026-12-13', 'time': '17:00', 'code': '3375822', 'home': 'Brighton', 'away': 'Everton', 'league': 'İngiltere Premier Lig', 'odds': [1.44, 3.58, 4.37, 1.87, 1.5, 1.53, 1.82, 1.91, 2.16, 4.66], 'ht': '1-0', 'ft': '2-1'},
        {'day': '2026-12-13', 'time': '17:00', 'code': '3375718', 'home': 'Inter', 'away': 'Torino', 'league': 'İtalya Serie A', 'odds': [1.07, 6.13, 9.73, 2.64, 1.22, 1.63, 1.7, 1.39, 2.81, 7.91], 'ht': '1-2', 'ft': '3-3'},
        {'day': '2026-12-13', 'time': '17:00', 'code': '3374662', 'home': 'Sudtirol', 'away': 'Hellas Verona', 'league': 'İtalya Serie B', 'odds': [3.24, 3.0, 1.79, 1.59, 1.75, 1.6, 1.73, 3.84, 1.93, 2.36], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-13', 'time': '17:00', 'code': '3375517', 'home': 'V. Entella', 'away': 'SS Arezzo', 'league': 'İtalya Serie B', 'odds': [1.71, 2.94, 3.64, 1.46, 1.95, 1.77, 1.58, 2.32, 1.86, 4.31], 'ht': '0-0', 'ft': '0-1'},
        {'day': '2026-12-13', 'time': '17:00', 'code': '3375553', 'home': 'Cremonese', 'away': 'Carrarese C. 1908', 'league': 'İtalya Serie B', 'odds': [1.78, 2.93, 3.36, 1.63, 1.7, 1.56, 1.79, 2.3, 1.97, 3.87], 'ht': '1-0', 'ft': '2-2'},
        {'day': '2026-12-13', 'time': '17:30', 'code': '3372892', 'home': 'Mainz', 'away': 'Freiburg', 'league': 'Almanya Bundesliga', 'odds': [2.11, 3.11, 2.46, 1.86, 1.51, 1.41, 2.04, 2.65, 2.05, 2.99], 'ht': '1-2', 'ft': '1-4'},
        {'day': '2026-12-13', 'time': '18:00', 'code': '3374977', 'home': 'FCV Dender EH', 'away': 'Lierse K.', 'league': 'Belçika 2. Lig, İlk Etap', 'odds': [1.29, 3.81, 4.83, 1.98, 1.35, 1.46, 1.78, 1.68, 2.22, 4.89], 'ht': '1-0', 'ft': '3-0'},
        {'day': '2026-12-13', 'time': '18:00', 'code': '3374448', 'home': 'Hearts', 'away': 'Motherwell', 'league': 'İskoçya Premiership', 'odds': [1.35, 4.06, 4.73, 2.19, 1.35, 1.45, 1.96, 1.77, 2.33, 4.82], 'ht': '2-0', 'ft': '3-0'},
        {'day': '2026-12-13', 'time': '18:15', 'code': '3375926', 'home': 'Granada', 'away': 'Girona', 'league': 'İspanya 2. Lig', 'odds': [2.45, 2.96, 2.2, 1.56, 1.78, 1.59, 1.74, 3.12, 1.89, 2.86], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-13', 'time': '18:15', 'code': '3374940', 'home': 'Dep. La Coruna', 'away': 'Ath Bilbao', 'league': 'İspanya La Liga', 'odds': [2.86, 2.97, 1.94, 1.63, 1.71, 1.54, 1.8, 3.46, 1.94, 2.52], 'ht': '1-0', 'ft': '1-1'},
        {'day': '2026-12-13', 'time': '18:30', 'code': '3374819', 'home': 'Casa Pia', 'away': 'N. Madeira', 'league': 'Portekiz Premier Lig', 'odds': [1.98, 2.87, 2.86, 1.48, 1.89, 1.67, 1.66, 2.63, 1.85, 3.56], 'ht': '0-1', 'ft': '0-1'},
        {'day': '2026-12-13', 'time': '18:30', 'code': '3375356', 'home': 'Moreirense', 'away': 'Famalicao', 'league': 'Portekiz Premier Lig', 'odds': [2.95, 2.87, 1.95, 1.43, 1.98, 1.74, 1.59, 3.7, 1.82, 2.62], 'ht': '2-1', 'ft': '2-2'},
        {'day': '2026-12-13', 'time': '18:45', 'code': '3374369', 'home': 'AZ Alkmaar', 'away': 'NEC Nijmegen', 'league': 'Hollanda Eredivisie', 'odds': [1.42, 4.04, 4.01, 2.77, 1.19, 1.26, 2.46, 1.81, 2.48, 4.09], 'ht': '0-1', 'ft': '0-1'},
        {'day': '2026-12-13', 'time': '19:00', 'code': '3422892', 'home': 'I. Tanger', 'away': 'RSB Berkane', 'league': 'Fas Premier Ligi', 'odds': [3.94, 2.71, 1.59, 1.29, 2.09, 1.89, 1.39, 4.66, 1.73, 2.19], 'ht': '0-0', 'ft': '1-3'},
        {'day': '2026-12-13', 'time': '19:00', 'code': '3375751', 'home': 'Sarıyer', 'away': 'Bursaspor', 'league': 'Türkiye 1. Lig', 'odds': [5.81, 3.88, 1.23, 1.78, 1.46, 1.65, 1.56, 5.79, 2.17, 1.63], 'ht': '0-2', 'ft': '0-2'},
        {'day': '2026-12-13', 'time': '19:00', 'code': '3375644', 'home': 'Fenerbahçe', 'away': 'Trabzonspor', 'league': 'Türkiye Süper Ligi', 'odds': [1.53, 3.71, 3.58, 2.4, 1.28, 1.3, 2.31, 1.96, 2.32, 3.85], 'ht': '1-1', 'ft': '3-1'},
        {'day': '2026-12-13', 'time': '19:15', 'code': '3375235', 'home': 'Rennes', 'away': 'Monaco', 'league': 'Fransa Ligue 1', 'odds': [2.15, 3.14, 2.39, 2.03, 1.41, 1.33, 2.22, 2.63, 2.13, 2.86], 'ht': '2-1', 'ft': '4-2'},
        {'day': '2026-12-13', 'time': '19:15', 'code': '3375276', 'home': 'AS Avellino 1912', 'away': 'Empoli', 'league': 'İtalya Serie B', 'odds': [1.59, 3.16, 3.93, 1.65, 1.68, 1.61, 1.72, 2.1, 2.01, 4.4], 'ht': '1-1', 'ft': '4-3'},
        {'day': '2026-12-13', 'time': '19:30', 'code': '3373234', 'home': 'Hoffenheim', 'away': 'Bayern Münih', 'league': 'Almanya Bundesliga', 'odds': [3.85, 4.07, 1.44, 3.22, 1.12, 1.18, 2.8, 3.88, 2.58, 1.8], 'ht': '1-1', 'ft': '3-1'},
        {'day': '2026-12-13', 'time': '19:30', 'code': '3375117', 'home': 'Coventry', 'away': 'Aston Villa', 'league': 'İngiltere Premier Lig', 'odds': [3.16, 3.27, 1.73, 2.02, 1.41, 1.37, 2.12, 3.56, 2.15, 2.2], 'ht': '0-2', 'ft': '0-6'},
        {'day': '2026-12-13', 'time': '20:00', 'code': '3375072', 'home': 'Parma', 'away': 'Fiorentina', 'league': 'İtalya Serie A', 'odds': [4.95, 3.68, 1.37, 1.85, 1.51, 1.59, 1.75, 5.11, 2.19, 1.82], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-13', 'time': '20:30', 'code': '3375739', 'home': 'Mechelen', 'away': 'U. S. Gilloise', 'league': 'Belçika Pro Lig', 'odds': [6.09, 4.3, 1.24, 2.02, 1.42, 1.62, 1.72, 5.92, 2.34, 1.65], 'ht': '0-2', 'ft': '0-4'},
        {'day': '2026-12-13', 'time': '20:30', 'code': '3374752', 'home': 'Cordoba', 'away': 'Castellon', 'league': 'İspanya 2. Lig', 'odds': [2.36, 3.27, 2.12, 2.14, 1.36, 1.3, 2.3, 2.83, 2.16, 2.6], 'ht': '1-1', 'ft': '1-4'},
        {'day': '2026-12-13', 'time': '20:30', 'code': '3375307', 'home': 'Mallorca', 'away': 'Burgos', 'league': 'İspanya 2. Lig', 'odds': [1.44, 3.32, 4.86, 1.53, 1.82, 1.83, 1.53, 1.96, 1.99, 5.33], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-13', 'time': '20:30', 'code': '3375552', 'home': 'R. Sociedad', 'away': 'Getafe', 'league': 'İspanya La Liga', 'odds': [1.35, 3.76, 5.16, 1.78, 1.57, 1.67, 1.65, 1.82, 2.15, 5.38], 'ht': '1-0', 'ft': '2-0'},
        {'day': '2026-12-13', 'time': '21:00', 'code': '3422905', 'home': 'Wydad', 'away': 'Mas Maghrib A Fes', 'league': 'Fas Premier Ligi', 'odds': [2.11, 2.5, 2.68, 1.23, 2.3, 1.89, 1.39, 2.86, 1.63, 3.51], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-13', 'time': '21:00', 'code': '3375263', 'home': 'V. Guimaraes', 'away': 'Alverca', 'league': 'Portekiz Premier Lig', 'odds': [1.79, 3.06, 3.17, 1.62, 1.72, 1.58, 1.76, 2.37, 1.95, 3.77], 'ht': '2-0', 'ft': '2-1'},
        {'day': '2026-12-13', 'time': '21:15', 'code': '3375667', 'home': 'KSC Lokeren Temse', 'away': 'C. Brugge U23', 'league': 'Belçika 2. Lig, İlk Etap', 'odds': [1.35, 3.84, 4.09, 2.44, 1.19, 1.27, 2.18, 1.72, 2.36, 4.14], 'ht': '0-0', 'ft': '1-0'},
        {'day': '2026-12-13', 'time': '21:15', 'code': '3375488', 'home': 'KAA Gent', 'away': 'St. Truidense', 'league': 'Belçika Pro Lig', 'odds': [2.0, 3.09, 2.66, 1.87, 1.5, 1.41, 2.05, 2.5, 2.06, 3.16], 'ht': '0-1', 'ft': '2-2'},
        {'day': '2026-12-13', 'time': '21:30', 'code': '3373219', 'home': 'Werder Bremen', 'away': 'B. Leverkusen', 'league': 'Almanya Bundesliga', 'odds': [3.29, 3.7, 1.59, 2.69, 1.21, 1.23, 2.59, 3.53, 2.39, 2.0], 'ht': '0-1', 'ft': '0-3'},
        {'day': '2026-12-13', 'time': '21:30', 'code': '3374702', 'home': 'Modena', 'away': 'Catanzaro', 'league': 'İtalya Serie B', 'odds': [1.33, 3.94, 5.16, 2.01, 1.42, 1.53, 1.82, 1.75, 2.28, 5.2], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-13', 'time': '22:00', 'code': '3375206', 'home': 'Ajax', 'away': 'SC Cambuur', 'league': 'Hollanda Eredivisie', 'odds': [1.17, 5.32, 6.45, 3.37, 1.11, 1.3, 2.32, 1.49, 2.85, 5.62], 'ht': '1-0', 'ft': '2-1'},
        {'day': '2026-12-13', 'time': '22:00', 'code': '3375157', 'home': 'Crystal Palace', 'away': 'Man. Utd', 'league': 'İngiltere Premier Lig', 'odds': [2.9, 3.32, 1.8, 2.13, 1.36, 1.33, 2.24, 3.31, 2.18, 2.27], 'ht': '1-0', 'ft': '2-1'},
        {'day': '2026-12-13', 'time': '22:45', 'code': '3375781', 'home': 'Lyon', 'away': 'Marsilya', 'league': 'Fransa Ligue 1', 'odds': [1.94, 3.16, 2.72, 1.87, 1.5, 1.41, 2.02, 2.46, 2.06, 3.23], 'ht': '1-2', 'ft': '1-2'},
        {'day': '2026-12-13', 'time': '22:45', 'code': '3374926', 'home': 'Napoli', 'away': 'AC Milan', 'league': 'İtalya Serie A', 'odds': [2.01, 3.0, 2.7, 1.77, 1.58, 1.45, 1.96, 2.54, 2.02, 3.23], 'ht': '0-0', 'ft': '1-1'},
        {'day': '2026-12-13', 'time': '23:00', 'code': '3422904', 'home': 'UTS U. Touarga', 'away': 'AS Far Rabat', 'league': 'Fas Premier Ligi', 'odds': [3.79, 2.8, 1.59, 1.36, 1.94, 1.78, 1.46, 4.44, 1.78, 2.16], 'ht': '0-0', 'ft': '0-1'},
        {'day': '2026-12-13', 'time': '23:00', 'code': '3374348', 'home': 'Real Valladolid', 'away': 'Tenerife', 'league': 'İspanya 2. Lig', 'odds': [1.73, 2.98, 3.46, 1.51, 1.86, 1.7, 1.63, 2.33, 1.89, 4.12], 'ht': '2-0', 'ft': '2-1'},
        {'day': '2026-12-14', 'time': '14:00', 'code': '3372974', 'home': 'Obolon Kiev', 'away': 'Epicentr Dunaivtsi', 'league': 'Ukrayna Premier Ligi', 'odds': [2.63, 2.56, 2.09, 1.35, 1.97, 1.68, 1.53, 3.3, 1.73, 2.73], 'ht': '2-0', 'ft': '3-1'},
        {'day': '2026-12-14', 'time': '15:00', 'code': '3377948', 'home': 'Persik Kediri', 'away': 'Persijap Jepara', 'league': 'Endonezya 1. Lig', 'odds': [1.17, 4.16, 6.59, 1.9, 1.38, 1.63, 1.57, 1.53, 2.29, 6.24], 'ht': '3-0', 'ft': '4-1'},
        {'day': '2026-12-14', 'time': '17:00', 'code': '3326319', 'home': 'Ben Aknoun', 'away': 'MC Alger', 'league': 'Cezayir 1. Lig', 'odds': [3.83, 2.34, 1.79, 1.14, 2.71, 2.2, 1.26, 4.78, 1.57, 2.49], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-14', 'time': '17:00', 'code': '3377944', 'home': 'Kerala Blasters', 'away': 'Punjab', 'league': 'Hindistan Süper Ligi', 'odds': [2.2, 2.77, 2.31, 1.62, 1.59, 1.43, 1.83, 2.72, 1.9, 2.82], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-14', 'time': '18:00', 'code': '3377933', 'home': 'ZED', 'away': 'Petrojet', 'league': 'Mısır Premier Lig', 'odds': [1.83, 2.62, 3.15, 1.38, 1.9, 1.66, 1.55, 2.39, 1.78, 3.75], 'ht': '1-1', 'ft': '5-2'},
        {'day': '2026-12-14', 'time': '18:00', 'code': '3377934', 'home': 'Smouha SC', 'away': 'Zamalek', 'league': 'Mısır Premier Lig', 'odds': [2.76, 2.47, 2.08, 1.24, 2.25, 1.84, 1.41, 3.54, 1.65, 2.79], 'ht': '0-0', 'ft': '1-0'},
        {'day': '2026-12-14', 'time': '19:00', 'code': '3372909', 'home': 'Karpaty Lviv', 'away': 'Kryvbas K. R.', 'league': 'Ukrayna Premier Ligi', 'odds': [1.34, 3.52, 4.6, 1.66, 1.55, 1.62, 1.59, 1.8, 2.03, 4.96], 'ht': '0-1', 'ft': '2-2'},
        {'day': '2026-12-14', 'time': '20:00', 'code': '3373072', 'home': 'L. Zagreb', 'away': 'D. Zagreb', 'league': 'Hırvatistan 1. HNL', 'odds': [7.48, 5.08, 1.09, 2.38, 1.21, 1.52, 1.7, 6.59, 2.56, 1.41], 'ht': '0-1', 'ft': '0-4'},
        {'day': '2026-12-14', 'time': '20:00', 'code': '3374768', 'home': 'Vanspor FK', 'away': 'Esenler Erokspor', 'league': 'Türkiye 1. Lig', 'odds': [2.63, 2.9, 1.91, 1.62, 1.59, 1.46, 1.78, 3.18, 1.9, 2.45], 'ht': '0-1', 'ft': '0-2'},
        {'day': '2026-12-14', 'time': '20:00', 'code': '3378001', 'home': 'Gaziantep FK', 'away': 'Beşiktaş', 'league': 'Türkiye Süper Ligi', 'odds': [5.15, 4.18, 1.3, 2.26, 1.31, 1.44, 1.96, 5.08, 2.39, 1.71], 'ht': '0-0', 'ft': '1-3'},
        {'day': '2026-12-14', 'time': '20:00', 'code': '3373686', 'home': 'AE Kifisia', 'away': 'Ofi Crete', 'league': 'Yunanistan Süper Lig', 'odds': [1.93, 2.84, 2.65, 1.52, 1.7, 1.53, 1.68, 2.51, 1.84, 3.26], 'ht': '2-0', 'ft': '2-2'},
        {'day': '2026-12-14', 'time': '20:30', 'code': '3373608', 'home': 'Otelul Galati', 'away': 'Petrolul Ploiesti', 'league': 'Romanya 1. Lig', 'odds': [1.85, 2.91, 2.76, 1.62, 1.59, 1.47, 1.78, 2.38, 1.9, 3.3], 'ht': '0-0', 'ft': '1-0'},
        {'day': '2026-12-14', 'time': '20:30', 'code': '3377956', 'home': 'Atalanta', 'away': 'Genoa', 'league': 'İtalya Serie A', 'odds': [1.57, 3.4, 3.71, 1.93, 1.47, 1.45, 1.96, 2.04, 2.14, 4.08], 'ht': '1-0', 'ft': '3-0'},
        {'day': '2026-12-14', 'time': '21:00', 'code': '3377935', 'home': 'Pyramids', 'away': 'N. Bank Egypt', 'league': 'Mısır Premier Lig', 'odds': [1.29, 3.22, 6.12, 1.64, 1.57, 1.68, 1.53, 1.65, 2.12, 5.87], 'ht': '1-0', 'ft': '2-0'},
        {'day': '2026-12-14', 'time': '21:00', 'code': '3372717', 'home': 'Piast Gliwice', 'away': 'Zaglebie Lubin', 'league': 'Polonya Ekstraklasa', 'odds': [1.8, 2.99, 2.79, 1.7, 1.52, 1.42, 1.84, 2.32, 1.95, 3.3], 'ht': '0-0', 'ft': '3-1'},
        {'day': '2026-12-14', 'time': '21:00', 'code': '3377962', 'home': 'Benfica B', 'away': 'Vizela', 'league': 'Portekiz 2. Lig', 'odds': [1.76, 2.93, 2.98, 1.63, 1.58, 1.47, 1.77, 2.27, 1.92, 3.49], 'ht': '2-1', 'ft': '3-2'},
        {'day': '2026-12-14', 'time': '21:00', 'code': '3373114', 'home': 'Teplice', 'away': 'Sparta Prag', 'league': 'Çekya 1. Lig', 'odds': [3.57, 3.34, 1.49, 1.89, 1.4, 1.4, 1.88, 3.93, 2.08, 1.95], 'ht': '1-0', 'ft': '3-1'},
        {'day': '2026-12-14', 'time': '21:30', 'code': '3377943', 'home': 'Ferencvaros', 'away': 'Puskas A.', 'league': 'Macaristan 1. Ligi', 'odds': [1.22, 4.22, 5.23, 2.3, 1.23, 1.38, 1.9, 1.59, 2.39, 5.05], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-14', 'time': '21:45', 'code': '3377963', 'home': 'Felgueiras 1932', 'away': 'Torreense', 'league': 'Portekiz 2. Lig', 'odds': [2.38, 2.81, 2.13, 1.51, 1.71, 1.53, 1.69, 2.98, 1.84, 2.73], 'ht': '1-1', 'ft': '1-1'},
        {'day': '2026-12-14', 'time': '22:00', 'code': '3452200', 'home': 'Volendam', 'away': 'Eindhoven', 'league': 'Hollanda 1. Lig', 'odds': [1.41, 3.64, 3.76, 2.62, 1.16, 1.2, 2.4, 1.77, 2.39, 3.82], 'ht': '1-0', 'ft': '4-0'},
        {'day': '2026-12-14', 'time': '22:00', 'code': '3452211', 'home': 'Emmen', 'away': 'Helmond', 'league': 'Hollanda 1. Lig', 'odds': [1.5, 3.55, 3.34, 2.54, 1.17, 1.2, 2.41, 1.87, 2.32, 3.53], 'ht': '0-1', 'ft': '2-3'},
        {'day': '2026-12-14', 'time': '22:30', 'code': '3374689', 'home': 'C. Dep. Eldense', 'away': 'Andorra', 'league': 'İspanya 2. Lig', 'odds': [2.08, 2.98, 2.59, 1.64, 1.7, 1.53, 1.82, 2.68, 1.94, 3.21], 'ht': '1-1', 'ft': '1-2'},
        {'day': '2026-12-14', 'time': '22:45', 'code': '3377998', 'home': 'Sochaux', 'away': 'Montpellier', 'league': 'Fransa Ligue 2', 'odds': [3.23, 2.98, 1.8, 1.59, 1.75, 1.59, 1.74, 3.82, 1.93, 2.37], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-14', 'time': '22:45', 'code': '3377957', 'home': 'Juventus', 'away': 'AC Monza', 'league': 'İtalya Serie A', 'odds': [1.23, 4.32, 6.49, 1.88, 1.49, 1.73, 1.6, 1.65, 2.29, 6.33], 'ht': '1-0', 'ft': '1-2'},
        {'day': '2026-12-14', 'time': '23:00', 'code': '3377997', 'home': 'Hull City', 'away': 'Tottenham', 'league': 'İngiltere Premier Lig', 'odds': [3.99, 3.33, 1.54, 1.74, 1.59, 1.57, 1.78, 4.42, 2.07, 2.04], 'ht': '2-0', 'ft': '2-0'},
        {'day': '2026-12-14', 'time': '23:00', 'code': '3374313', 'home': 'Espanyol', 'away': 'Celta Vigo', 'league': 'İspanya La Liga', 'odds': [2.25, 2.82, 2.5, 1.53, 1.84, 1.6, 1.73, 2.88, 1.87, 3.13], 'ht': '1-0', 'ft': '1-1'},
        {'day': '2026-12-14', 'time': '23:15', 'code': '3377961', 'home': 'Benfica', 'away': 'Braga', 'league': 'Portekiz Premier Lig', 'odds': [1.28, 4.18, 5.57, 2.08, 1.39, 1.54, 1.8, 1.69, 2.34, 5.48], 'ht': '1-0', 'ft': '3-2'},
        {'day': '2026-12-17', 'time': '20:00', 'code': '3471964', 'home': 'Kongsvinger', 'away': 'Hamkam', 'league': 'Norveç Eliteserien, Düş./Yük.', 'odds': [2.67, 3.29, 1.91, 2.18, 1.35, 1.3, 2.31, 3.1, 2.19, 2.38], 'ht': '0-1', 'ft': '1-1'},
        {'day': '2026-12-17', 'time': '22:00', 'code': '3454614', 'home': 'Wisla Plock', 'away': 'Lech Poznan', 'league': 'Polonya Ekstraklasa', 'odds': [3.2, 3.24, 1.59, 1.95, 1.36, 1.34, 2.0, 3.57, 2.09, 2.04], 'ht': '0-1', 'ft': '1-1'},
        {'day': '2026-12-17', 'time': '23:00', 'code': '3385083', 'home': 'CSKA Sofya', 'away': 'Thun', 'league': 'UEFA Konferans Ligi', 'odds': [1.51, 3.57, 3.88, 2.11, 1.37, 1.4, 2.07, 1.96, 2.24, 4.14], 'ht': '1-0', 'ft': '4-1'},
        {'day': '2026-12-17', 'time': '23:00', 'code': '3385084', 'home': 'Kızıl Yıldız', 'away': 'Trabzonspor', 'league': 'UEFA Konferans Ligi', 'odds': [2.0, 3.14, 2.62, 2.02, 1.41, 1.34, 2.2, 2.47, 2.13, 3.07], 'ht': '0-1', 'ft': '2-1'},
        {'day': '2026-12-17', 'time': '23:00', 'code': '3385085', 'home': 'Zalgiris Kaunas', 'away': 'Freiburg', 'league': 'UEFA Konferans Ligi', 'odds': [8.96, 5.26, 1.11, 2.12, 1.37, 1.79, 1.55, 7.81, 2.54, 1.47], 'ht': '0-2', 'ft': '0-3'},
        {'day': '2026-12-17', 'time': '23:00', 'code': '3385086', 'home': 'Banja Luka', 'away': 'Riga', 'league': 'UEFA Konferans Ligi', 'odds': [1.82, 3.19, 2.97, 2.0, 1.42, 1.36, 2.14, 2.29, 2.14, 3.39], 'ht': '0-1', 'ft': '0-6'},
        {'day': '2026-12-17', 'time': '23:00', 'code': '3385087', 'home': 'Jablonec', 'away': 'Iberia 1999', 'league': 'UEFA Konferans Ligi', 'odds': [1.21, 4.52, 6.43, 2.07, 1.4, 1.63, 1.71, 1.61, 2.38, 6.14], 'ht': '0-0', 'ft': '1-0'},
        {'day': '2026-12-17', 'time': '23:00', 'code': '3385089', 'home': 'Braga', 'away': 'KF Egnatia R.', 'league': 'UEFA Konferans Ligi', 'odds': [1.05, 6.07, 11.0, 2.3, 1.3, 1.84, 1.52, 1.39, 2.71, 8.96], 'ht': '2-2', 'ft': '4-2'},
        {'day': '2026-12-17', 'time': '23:00', 'code': '3385090', 'home': 'Pafos', 'away': 'Hearts', 'league': 'UEFA Konferans Ligi', 'odds': [1.9, 3.29, 2.68, 2.02, 1.41, 1.35, 2.15, 2.41, 2.12, 3.17], 'ht': '0-1', 'ft': '0-2'},
        {'day': '2026-12-17', 'time': '23:00', 'code': '3385092', 'home': 'Ajax', 'away': 'Getafe', 'league': 'UEFA Konferans Ligi', 'odds': [1.41, 3.75, 4.39, 2.0, 1.42, 1.48, 1.9, 1.87, 2.22, 4.63], 'ht': '1-0', 'ft': '1-2'},
        {'day': '2026-12-17', 'time': '23:00', 'code': '3385093', 'home': 'Panathinaikos', 'away': 'Brighton', 'league': 'UEFA Konferans Ligi', 'odds': [3.53, 3.24, 1.64, 1.78, 1.56, 1.5, 1.87, 3.99, 2.06, 2.15], 'ht': '0-1', 'ft': '1-1'},
        {'day': '2026-12-17', 'time': '23:00', 'code': '3385095', 'home': 'Midtjylland', 'away': 'Hajduk Split', 'league': 'UEFA Konferans Ligi', 'odds': [1.41, 3.74, 4.42, 1.92, 1.47, 1.53, 1.83, 1.88, 2.19, 4.72], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-17', 'time': '23:00', 'code': '3385096', 'home': 'KAA Gent', 'away': 'Brann', 'league': 'UEFA Konferans Ligi', 'odds': [1.44, 3.82, 4.1, 2.23, 1.33, 1.38, 2.09, 1.87, 2.3, 4.3], 'ht': '1-0', 'ft': '2-0'},
        {'day': '2026-12-17', 'time': '23:00', 'code': '3385098', 'home': 'Inter Escaldes', 'away': 'AGF Aarhus', 'league': 'UEFA Konferans Ligi', 'odds': [4.83, 3.91, 1.35, 2.12, 1.37, 1.47, 1.93, 4.89, 2.31, 1.78], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-17', 'time': '23:00', 'code': '3385099', 'home': 'Lugano', 'away': 'St. Truidense', 'league': 'UEFA Konferans Ligi', 'odds': [1.84, 3.3, 2.8, 2.2, 1.34, 1.29, 2.32, 2.3, 2.2, 3.21], 'ht': '2-0', 'ft': '2-0'},
        {'day': '2026-12-17', 'time': '23:00', 'code': '3385100', 'home': 'Un. Craiova', 'away': 'Kopenhag', 'league': 'UEFA Konferans Ligi', 'odds': [2.2, 2.95, 2.44, 1.55, 1.8, 1.6, 1.73, 2.86, 1.88, 3.12], 'ht': '0-1', 'ft': '0-3'},
        {'day': '2026-12-18', 'time': '11:30', 'code': '3386947', 'home': 'PSS Sleman', 'away': 'Persijap Jepara', 'league': 'Endonezya 1. Lig', 'odds': [1.47, 3.26, 3.83, 1.76, 1.47, 1.47, 1.76, 1.92, 2.04, 4.19], 'ht': '1-0', 'ft': '2-1'},
        {'day': '2026-12-18', 'time': '11:30', 'code': '3386948', 'home': 'Persik Kediri', 'away': 'Malut Utd', 'league': 'Endonezya 1. Lig', 'odds': [2.0, 3.08, 2.37, 1.99, 1.34, 1.25, 2.21, 2.43, 2.1, 2.78], 'ht': '2-0', 'ft': '2-1'},
        {'day': '2026-12-18', 'time': '11:40', 'code': '3386899', 'home': 'Sydney', 'away': 'Perth Glory', 'league': 'Avustralya A-Ligi', 'odds': [1.48, 3.5, 4.12, 1.84, 1.53, 1.53, 1.82, 1.97, 2.12, 4.48], 'ht': '0-0', 'ft': '2-1'},
        {'day': '2026-12-18', 'time': '15:00', 'code': '3386949', 'home': 'Persita Tangerang', 'away': 'Persebaya', 'league': 'Endonezya 1. Lig', 'odds': [1.8, 2.94, 2.84, 1.61, 1.59, 1.47, 1.76, 2.33, 1.9, 3.39], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-18', 'time': '16:00', 'code': '3387001', 'home': 'Imigresen', 'away': 'Brunei Dpmm', 'league': 'Malezya Süper Ligi', 'odds': [2.27, 3.37, 1.96, 2.0, 1.34, 1.23, 2.28, 2.73, 2.14, 2.42], 'ht': '2-0', 'ft': '3-1'},
        {'day': '2026-12-18', 'time': '17:15', 'code': '3326323', 'home': 'Olympique Akbou', 'away': 'ES Setif', 'league': 'Cezayir 1. Lig', 'odds': [1.79, 2.38, 3.72, 1.16, 2.61, 2.14, 1.29, 2.48, 1.59, 4.64], 'ht': '1-0', 'ft': '2-1'},
        {'day': '2026-12-18', 'time': '18:00', 'code': '3392705', 'home': 'Farul Cons.', 'away': 'A. Pitesti', 'league': 'Romanya 1. Lig', 'odds': [1.76, 2.92, 2.98, 1.52, 1.7, 1.56, 1.65, 2.32, 1.85, 3.59], 'ht': '1-0', 'ft': '3-1'},
        {'day': '2026-12-18', 'time': '19:00', 'code': '3326381', 'home': 'JS Saoura', 'away': 'Temouchent', 'league': 'Cezayir 1. Lig', 'odds': [1.31, 2.99, 6.57, 1.34, 2.01, 2.11, 1.29, 1.75, 1.89, 6.76], 'ht': '2-0', 'ft': '4-1'},
        {'day': '2026-12-18', 'time': '19:00', 'code': '3326488', 'home': 'CS Constantine', 'away': 'MC Oran', 'league': 'Cezayir 1. Lig', 'odds': [1.67, 2.71, 3.58, 1.26, 2.21, 1.96, 1.36, 2.34, 1.68, 4.45], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-18', 'time': '20:00', 'code': '3392564', 'home': 'NK Istra 61', 'away': 'Osijek', 'league': 'Hırvatistan 1. HNL', 'odds': [1.72, 3.04, 2.95, 1.77, 1.47, 1.39, 1.89, 2.2, 2.0, 3.4], 'ht': '0-1', 'ft': '1-3'},
        {'day': '2026-12-18', 'time': '20:00', 'code': '3392715', 'home': 'Bursaspor', 'away': 'Ümraniyespor', 'league': 'Türkiye 1. Lig', 'odds': [1.12, 4.57, 7.11, 1.94, 1.36, 1.69, 1.53, 1.49, 2.32, 6.68], 'ht': '1-0', 'ft': '2-0'},
        {'day': '2026-12-18', 'time': '20:00', 'code': '3387114', 'home': 'Kasımpaşa', 'away': 'Fenerbahçe', 'league': 'Türkiye Süper Ligi', 'odds': [5.27, 4.22, 1.29, 2.21, 1.34, 1.47, 1.91, 5.21, 2.38, 1.7], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-18', 'time': '20:00', 'code': '3387115', 'home': 'Amed Sportif', 'away': 'Göztepe', 'league': 'Türkiye Süper Ligi', 'odds': [1.93, 3.17, 2.73, 1.78, 1.56, 1.47, 1.93, 2.5, 2.02, 3.3], 'ht': '3-0', 'ft': '3-0'},
        {'day': '2026-12-18', 'time': '20:30', 'code': '3386921', 'home': 'Nürnberg', 'away': 'Osnabrück', 'league': 'Almanya Bundesliga 2', 'odds': [1.59, 3.46, 3.55, 2.06, 1.4, 1.39, 2.08, 2.05, 2.19, 3.9], 'ht': '1-0', 'ft': '2-2'},
        {'day': '2026-12-18', 'time': '20:30', 'code': '3386922', 'home': 'E. Cottbus', 'away': 'Holstein Kiel', 'league': 'Almanya Bundesliga 2', 'odds': [2.99, 3.41, 1.74, 2.22, 1.33, 1.31, 2.29, 3.38, 2.22, 2.2], 'ht': '0-0', 'ft': '1-0'},
        {'day': '2026-12-18', 'time': '20:30', 'code': '3386993', 'home': 'Frosinone', 'away': 'Lazio', 'league': 'İtalya Serie A', 'odds': [2.51, 3.46, 1.94, 2.76, 1.19, 1.18, 2.81, 2.86, 2.37, 2.33], 'ht': '0-2', 'ft': '2-6'},
        {'day': '2026-12-18', 'time': '21:00', 'code': '3387112', 'home': 'Cluj', 'away': 'CS Corvinul 1921 H.', 'league': 'Romanya 1. Lig', 'odds': [2.33, 2.87, 2.13, 1.69, 1.53, 1.4, 1.87, 2.85, 1.94, 2.63], 'ht': '1-0', 'ft': '1-1'},
        {'day': '2026-12-18', 'time': '22:00', 'code': '3386907', 'home': 'Patro M.', 'away': 'Excelsior V.', 'league': 'Belçika 2. Lig, İlk Etap', 'odds': [1.53, 3.18, 3.56, 1.8, 1.45, 1.42, 1.84, 1.98, 2.04, 3.93], 'ht': '1-1', 'ft': '1-1'},
        {'day': '2026-12-18', 'time': '22:00', 'code': '3386908', 'home': 'RSC Anderlecht U23', 'away': 'RFC Seraing', 'league': 'Belçika 2. Lig, İlk Etap', 'odds': [1.99, 3.03, 2.41, 2.04, 1.32, 1.26, 2.2, 2.41, 2.1, 2.81], 'ht': '3-0', 'ft': '3-1'},
        {'day': '2026-12-18', 'time': '22:00', 'code': '3386936', 'home': 'NAC Breda', 'away': 'Roda', 'league': 'Hollanda 1. Lig', 'odds': [1.31, 3.85, 4.44, 2.06, 1.31, 1.41, 1.86, 1.72, 2.23, 4.59], 'ht': '1-0', 'ft': '2-0'},
        {'day': '2026-12-18', 'time': '22:00', 'code': '3386937', 'home': 'Maastricht', 'away': 'TOP Oss', 'league': 'Hollanda 1. Lig', 'odds': [1.74, 3.07, 2.87, 1.72, 1.5, 1.42, 1.84, 2.26, 1.96, 3.38], 'ht': '1-2', 'ft': '1-6'},
        {'day': '2026-12-18', 'time': '22:00', 'code': '3386939', 'home': 'Waalwijk', 'away': 'Jong Ajax', 'league': 'Hollanda 1. Lig', 'odds': [1.29, 4.21, 4.24, 2.92, 1.11, 1.2, 2.41, 1.64, 2.51, 4.17], 'ht': '3-0', 'ft': '6-1'},
        {'day': '2026-12-18', 'time': '22:00', 'code': '3386940', 'home': 'Dordrecht', 'away': 'Den Bosch', 'league': 'Hollanda 1. Lig', 'odds': [2.14, 3.16, 2.14, 2.2, 1.26, 1.23, 2.32, 2.56, 2.14, 2.56], 'ht': '0-2', 'ft': '2-2'},
        {'day': '2026-12-18', 'time': '22:00', 'code': '3386941', 'home': 'Volendam', 'away': 'Emmen', 'league': 'Hollanda 1. Lig', 'odds': [1.69, 3.41, 2.74, 2.64, 1.15, 1.16, 2.62, 2.07, 2.31, 3.02], 'ht': '1-0', 'ft': '1-1'},
        {'day': '2026-12-18', 'time': '22:00', 'code': '3386942', 'home': 'Helmond', 'away': 'Jong AZ Alkmaar', 'league': 'Hollanda 1. Lig', 'odds': [2.06, 3.28, 2.19, 2.53, 1.17, 1.16, 2.6, 2.43, 2.26, 2.55], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-18', 'time': '22:00', 'code': '3386943', 'home': 'Graafschap', 'away': 'Heracles', 'league': 'Hollanda 1. Lig', 'odds': [3.45, 3.7, 1.46, 2.62, 1.16, 1.2, 2.42, 3.62, 2.35, 1.83], 'ht': '0-1', 'ft': '0-3'},
        {'day': '2026-12-18', 'time': '22:00', 'code': '3396993', 'home': 'Jong PSV', 'away': 'Eindhoven', 'league': 'Hollanda 1. Lig', 'odds': [1.7, 3.38, 2.77, 2.44, 1.19, 1.19, 2.44, 2.09, 2.25, 3.08], 'ht': '0-1', 'ft': '1-2'},
        {'day': '2026-12-18', 'time': '22:00', 'code': '3386935', 'home': 'Telstar', 'away': 'Willem II', 'league': 'Hollanda Eredivisie', 'odds': [1.53, 3.51, 3.8, 1.98, 1.43, 1.44, 1.97, 2.0, 2.17, 4.15], 'ht': '2-0', 'ft': '2-0'},
        {'day': '2026-12-18', 'time': '22:30', 'code': '3386933', 'home': 'Bayern Münih', 'away': 'Werder Bremen', 'league': 'Almanya Bundesliga', 'odds': [1.16, 5.49, 6.41, 3.39, 1.11, 1.3, 2.31, 1.49, 2.85, 5.63], 'ht': '1-0', 'ft': '2-0'},
        {'day': '2026-12-18', 'time': '22:30', 'code': '3386992', 'home': 'Hellas Verona', 'away': 'Cremonese', 'league': 'İtalya Serie B', 'odds': [1.7, 3.04, 3.54, 1.68, 1.65, 1.55, 1.8, 2.2, 2.01, 4.01], 'ht': '0-1', 'ft': '2-2'},
        {'day': '2026-12-18', 'time': '22:45', 'code': '3386909', 'home': 'Antwerp', 'away': 'O. H. Leuven', 'league': 'Belçika Pro Lig', 'odds': [2.14, 3.18, 2.38, 1.93, 1.47, 1.38, 2.1, 2.68, 2.08, 2.9], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-18', 'time': '22:45', 'code': '3386994', 'home': 'Lecce', 'away': 'Inter', 'league': 'İtalya Serie A', 'odds': [7.78, 5.49, 1.12, 2.63, 1.22, 1.52, 1.84, 6.72, 2.7, 1.47], 'ht': '0-3', 'ft': '1-5'},
        {'day': '2026-12-18', 'time': '23:00', 'code': '3387099', 'home': 'W. Bromwich', 'away': 'Sheffield Utd', 'league': 'İngiltere Championship', 'odds': [1.69, 3.02, 3.61, 1.54, 1.81, 1.67, 1.65, 2.26, 1.92, 4.21], 'ht': '1-0', 'ft': '2-0'},
        {'day': '2026-12-18', 'time': '23:15', 'code': '3392035', 'home': 'Academica', 'away': 'Avs Futebol Sad', 'league': 'Portekiz 2. Lig', 'odds': [1.58, 3.14, 3.39, 1.68, 1.53, 1.48, 1.75, 2.08, 1.97, 3.87], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-19', 'time': '07:00', 'code': '3391578', 'home': 'Wellington P.', 'away': 'Auckland', 'league': 'Avustralya A-Ligi', 'odds': [1.88, 3.09, 2.9, 1.72, 1.62, 1.5, 1.87, 2.44, 1.99, 3.47], 'ht': '1-2', 'ft': '1-3'},
        {'day': '2026-12-19', 'time': '07:00', 'code': '3391970', 'home': 'Kyoto Sanga', 'away': 'Fagiano', 'league': 'Japonya J Ligi', 'odds': [2.1, 2.92, 2.62, 1.51, 1.86, 1.65, 1.68, 2.77, 1.85, 3.32], 'ht': '1-0', 'ft': '5-1'},
        {'day': '2026-12-19', 'time': '07:00', 'code': '3391973', 'home': 'JEF Utd', 'away': 'Cerezo Osaka', 'league': 'Japonya J Ligi', 'odds': [2.2, 3.01, 2.4, 1.72, 1.61, 1.47, 1.92, 2.78, 1.98, 2.98], 'ht': '0-0', 'ft': '1-0'},
        {'day': '2026-12-19', 'time': '08:00', 'code': '3391968', 'home': 'M. Hollyhock', 'away': 'Tokyo', 'league': 'Japonya J Ligi', 'odds': [6.59, 4.06, 1.24, 1.65, 1.68, 1.93, 1.47, 6.65, 2.15, 1.71], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-19', 'time': '08:00', 'code': '3391974', 'home': 'Nagoya', 'away': 'S. Hiroshima', 'league': 'Japonya J Ligi', 'odds': [3.1, 3.34, 1.72, 2.04, 1.41, 1.36, 2.14, 3.52, 2.15, 2.2], 'ht': '0-4', 'ft': '0-4'},
        {'day': '2026-12-19', 'time': '08:30', 'code': '3391965', 'home': 'Fukuoka', 'away': 'Shimizu', 'league': 'Japonya J Ligi', 'odds': [2.26, 2.7, 2.58, 1.31, 2.27, 1.89, 1.49, 3.07, 1.72, 3.43], 'ht': '0-0', 'ft': '1-1'},
        {'day': '2026-12-19', 'time': '08:30', 'code': '3391969', 'home': 'V Varen', 'away': 'Urawa Red', 'league': 'Japonya J Ligi', 'odds': [3.78, 3.34, 1.57, 1.86, 1.5, 1.48, 1.9, 4.16, 2.12, 2.05], 'ht': '0-1', 'ft': '1-1'},
        {'day': '2026-12-19', 'time': '09:00', 'code': '3391576', 'home': 'Brisbane Roar', 'away': 'W. S. Wanderers', 'league': 'Avustralya A-Ligi', 'odds': [2.56, 3.25, 2.0, 1.96, 1.44, 1.37, 2.12, 3.06, 2.09, 2.51], 'ht': '0-0', 'ft': '0-3'},
        {'day': '2026-12-19', 'time': '09:00', 'code': '3391966', 'home': 'Vissel Kobe', 'away': 'Yokohama M.', 'league': 'Japonya J Ligi', 'odds': [1.75, 3.25, 3.1, 1.85, 1.51, 1.45, 1.96, 2.27, 2.07, 3.6], 'ht': '1-1', 'ft': '2-1'},
        {'day': '2026-12-19', 'time': '09:00', 'code': '3391971', 'home': 'Kashima', 'away': 'Tokyo Verdy', 'league': 'Japonya J Ligi', 'odds': [1.39, 3.55, 4.97, 1.63, 1.71, 1.77, 1.58, 1.9, 2.06, 5.36], 'ht': '2-0', 'ft': '2-1'},
        {'day': '2026-12-19', 'time': '10:00', 'code': '3391967', 'home': 'Kawasaki Frontale', 'away': 'Kashiwa', 'league': 'Japonya J Ligi', 'odds': [2.71, 3.29, 1.9, 2.31, 1.3, 1.27, 2.43, 3.09, 2.24, 2.32], 'ht': '0-0', 'ft': '4-0'},
        {'day': '2026-12-19', 'time': '10:00', 'code': '3391972', 'home': 'Gamba Osaka', 'away': 'Machida Zelvia', 'league': 'Japonya J Ligi', 'odds': [2.98, 3.05, 1.86, 1.66, 1.66, 1.53, 1.82, 3.56, 1.96, 2.43], 'ht': '0-0', 'ft': '1-0'},
        {'day': '2026-12-19', 'time': '11:30', 'code': '3392007', 'home': 'Penang FA', 'away': 'N. Sembilan', 'league': 'Malezya Süper Ligi', 'odds': [1.84, 3.22, 2.54, 1.79, 1.45, 1.39, 1.9, 2.38, 1.98, 3.1], 'ht': '0-1', 'ft': '0-3'},
        {'day': '2026-12-19', 'time': '11:40', 'code': '3391577', 'home': 'Melbourne City', 'away': 'Melbourne V.', 'league': 'Avustralya A-Ligi', 'odds': [2.28, 2.99, 2.33, 1.62, 1.71, 1.54, 1.81, 2.91, 1.92, 2.96], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-19', 'time': '13:30', 'code': '3392711', 'home': 'Batman Petrol', 'away': 'Antalyaspor', 'league': 'Türkiye 1. Lig', 'odds': [1.76, 3.03, 2.86, 1.78, 1.46, 1.38, 1.91, 2.24, 2.0, 3.32], 'ht': '1-1', 'ft': '3-2'},
        {'day': '2026-12-19', 'time': '13:30', 'code': '3392722', 'home': 'Konyaspor', 'away': 'Eyüpspor', 'league': 'Türkiye Süper Ligi', 'odds': [1.16, 4.64, 8.17, 1.81, 1.54, 1.94, 1.46, 1.56, 2.32, 7.62], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-19', 'time': '14:30', 'code': '3392566', 'home': 'NK Rudes', 'away': 'HNK Gorica', 'league': 'Hırvatistan 1. HNL', 'odds': [2.11, 2.84, 2.38, 1.57, 1.64, 1.48, 1.74, 2.68, 1.86, 2.96], 'ht': '0-1', 'ft': '1-2'},
        {'day': '2026-12-19', 'time': '14:30', 'code': '3387113', 'home': 'Sepsi Os Sf', 'away': 'Csikszereda M. C.', 'league': 'Romanya 1. Lig', 'odds': [1.59, 3.0, 3.52, 1.59, 1.62, 1.54, 1.66, 2.09, 1.92, 4.02], 'ht': '1-0', 'ft': '4-1'},
        {'day': '2026-12-19', 'time': '15:00', 'code': '3391686', 'home': 'Wolfsburg', 'away': 'A. Bielefeld', 'league': 'Almanya Bundesliga 2', 'odds': [1.72, 3.27, 3.18, 2.0, 1.42, 1.38, 2.1, 2.2, 2.14, 3.58], 'ht': '1-1', 'ft': '1-1'},
        {'day': '2026-12-19', 'time': '15:00', 'code': '3391689', 'home': 'Karlsruhe', 'away': 'D. Dresden', 'league': 'Almanya Bundesliga 2', 'odds': [2.31, 3.24, 2.19, 2.11, 1.37, 1.31, 2.28, 2.78, 2.15, 2.66], 'ht': '1-2', 'ft': '3-4'},
        {'day': '2026-12-19', 'time': '15:00', 'code': '3391691', 'home': 'St. Pauli', 'away': 'Hertha Berlin', 'league': 'Almanya Bundesliga 2', 'odds': [2.5, 3.21, 2.05, 2.05, 1.4, 1.33, 2.22, 2.97, 2.14, 2.53], 'ht': '0-2', 'ft': '1-4'},
        {'day': '2026-12-19', 'time': '15:15', 'code': '3392006', 'home': 'Kuala Lumpur', 'away': 'Terengganu', 'league': 'Malezya Süper Ligi', 'odds': [2.21, 3.16, 2.09, 1.79, 1.45, 1.37, 1.92, 2.76, 1.97, 2.64], 'ht': '0-1', 'ft': '1-2'},
        {'day': '2026-12-19', 'time': '15:30', 'code': '3391780', 'home': 'Nyiregyhaza', 'away': 'Vasas', 'league': 'Macaristan 1. Ligi', 'odds': [2.06, 3.03, 2.32, 1.89, 1.4, 1.32, 2.04, 2.54, 2.02, 2.78], 'ht': '0-0', 'ft': '0-2'},
        {'day': '2026-12-19', 'time': '15:30', 'code': '3392568', 'home': 'Bristol City', 'away': 'Cardiff City', 'league': 'İngiltere Championship', 'odds': [2.34, 3.27, 2.14, 2.15, 1.36, 1.3, 2.31, 2.81, 2.16, 2.61], 'ht': '1-1', 'ft': '1-4'},
        {'day': '2026-12-19', 'time': '15:30', 'code': '3392572', 'home': 'Millwall', 'away': 'Charlton', 'league': 'İngiltere Championship', 'odds': [1.61, 3.27, 3.64, 1.77, 1.57, 1.53, 1.84, 2.13, 2.06, 4.11], 'ht': '1-1', 'ft': '1-1'},
        {'day': '2026-12-19', 'time': '15:30', 'code': '3392573', 'home': 'Birmingham', 'away': 'West Ham', 'league': 'İngiltere Championship', 'odds': [2.48, 3.15, 2.08, 1.84, 1.52, 1.42, 2.02, 3.03, 2.03, 2.63], 'ht': '0-1', 'ft': '0-2'},
        {'day': '2026-12-19', 'time': '15:30', 'code': '3392575', 'home': 'Watford', 'away': 'Bolton', 'league': 'İngiltere Championship', 'odds': [2.05, 3.12, 2.55, 1.8, 1.55, 1.44, 1.97, 2.61, 2.02, 3.1], 'ht': '3-1', 'ft': '3-2'},
        {'day': '2026-12-19', 'time': '15:30', 'code': '3392578', 'home': 'Swansea City', 'away': 'Preston', 'league': 'İngiltere Championship', 'odds': [1.35, 3.9, 4.9, 1.9, 1.47, 1.58, 1.76, 1.81, 2.21, 5.1], 'ht': '1-0', 'ft': '1-1'},
        {'day': '2026-12-19', 'time': '15:30', 'code': '3392605', 'home': 'Brentford', 'away': 'Newcastle Utd', 'league': 'İngiltere Premier Lig', 'odds': [1.72, 3.32, 3.15, 2.06, 1.4, 1.35, 2.15, 2.19, 2.17, 3.54], 'ht': '1-1', 'ft': '1-4'},
        {'day': '2026-12-19', 'time': '16:00', 'code': '3326421', 'home': 'USM Khenchela', 'away': 'MB Rouisset', 'league': 'Cezayir 1. Lig', 'odds': [1.67, 2.57, 3.83, 1.23, 2.28, 1.98, 1.35, 2.31, 1.67, 4.65], 'ht': '0-0', 'ft': '1-0'},
        {'day': '2026-12-19', 'time': '16:00', 'code': '3326468', 'home': 'Js El Biar', 'away': 'US Biskra', 'league': 'Cezayir 1. Lig', 'odds': [1.51, 2.72, 4.63, 1.22, 2.36, 2.17, 1.27, 2.12, 1.69, 5.49], 'ht': '0-0', 'ft': '0-1'},
        {'day': '2026-12-19', 'time': '16:00', 'code': '3468308', 'home': 'ES Metlaoui', 'away': 'CA Bizertin', 'league': 'Tunus 1. Lig', 'odds': [2.62, 2.38, 2.25, 1.14, 2.68, 2.11, 1.29, 3.58, 1.54, 3.13], 'ht': '0-0', 'ft': '0-1'},
        {'day': '2026-12-19', 'time': '16:00', 'code': '3392714', 'home': 'Esenler Erokspor', 'away': 'Bandırmaspor', 'league': 'Türkiye 1. Lig', 'odds': [1.25, 3.78, 5.39, 1.82, 1.43, 1.59, 1.62, 1.65, 2.17, 5.42], 'ht': '4-1', 'ft': '8-1'},
        {'day': '2026-12-19', 'time': '16:00', 'code': '3392720', 'home': 'Başakşehir', 'away': 'Erzurumspor FK', 'league': 'Türkiye Süper Ligi', 'odds': [1.38, 3.76, 4.76, 1.98, 1.44, 1.52, 1.84, 1.82, 2.24, 4.9], 'ht': '1-1', 'ft': '1-1'},
        {'day': '2026-12-19', 'time': '16:00', 'code': '3392161', 'home': 'CE Sabadell', 'away': 'Las Palmas', 'league': 'İspanya 2. Lig', 'odds': [1.72, 3.01, 3.51, 1.51, 1.86, 1.71, 1.63, 2.31, 1.9, 4.17], 'ht': '0-0', 'ft': '2-1'},
        {'day': '2026-12-19', 'time': '16:00', 'code': '3392281', 'home': 'Sevilla', 'away': 'Santander', 'league': 'İspanya La Liga', 'odds': [1.32, 4.23, 4.84, 2.4, 1.28, 1.39, 2.08, 1.72, 2.43, 4.82], 'ht': '2-0', 'ft': '4-0'},
        {'day': '2026-12-19', 'time': '16:30', 'code': '3392152', 'home': 'Marumo Gallants', 'away': 'Kaizer Chiefs', 'league': 'Güney Afrika Premier Lig', 'odds': [4.7, 2.87, 1.46, 1.32, 2.03, 1.95, 1.36, 5.31, 1.79, 1.99], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-19', 'time': '16:30', 'code': '3392150', 'home': 'Sekhukhune Utd', 'away': 'Gold. Arrow', 'league': 'Güney Afrika Premier Lig', 'odds': [1.63, 2.7, 3.8, 1.32, 2.03, 1.83, 1.43, 2.2, 1.75, 4.48], 'ht': '0-1', 'ft': '0-2'},
        {'day': '2026-12-19', 'time': '17:00', 'code': '3392567', 'home': 'VSN Varazdin', 'away': 'L. Zagreb', 'league': 'Hırvatistan 1. HNL', 'odds': [1.6, 3.0, 3.46, 1.56, 1.65, 1.56, 1.65, 2.13, 1.9, 3.99], 'ht': '0-0', 'ft': '2-2'},
        {'day': '2026-12-19', 'time': '17:00', 'code': '3392036', 'home': 'Amarante', 'away': 'Chaves', 'league': 'Portekiz 2. Lig', 'odds': [1.91, 2.75, 2.78, 1.4, 1.89, 1.66, 1.55, 2.55, 1.76, 3.47], 'ht': '0-1', 'ft': '0-2'},
        {'day': '2026-12-19', 'time': '17:00', 'code': '3392704', 'home': 'Petrolul Ploiesti', 'away': 'Voluntari', 'league': 'Romanya 1. Lig', 'odds': [1.56, 3.1, 3.53, 1.67, 1.54, 1.49, 1.73, 2.04, 1.97, 3.98], 'ht': '1-1', 'ft': '4-1'},
        {'day': '2026-12-19', 'time': '17:00', 'code': '3391917', 'home': 'Sassuolo', 'away': 'Parma', 'league': 'İtalya Serie A', 'odds': [1.62, 3.22, 3.64, 1.74, 1.59, 1.53, 1.82, 2.14, 2.04, 4.12], 'ht': '0-1', 'ft': '4-1'},
        {'day': '2026-12-19', 'time': '17:00', 'code': '3391907', 'home': 'Padova', 'away': 'AC Cesena', 'league': 'İtalya Serie B', 'odds': [2.6, 2.94, 2.1, 1.66, 1.66, 1.51, 1.86, 3.17, 1.96, 2.68], 'ht': '2-0', 'ft': '2-0'},
        {'day': '2026-12-19', 'time': '17:00', 'code': '3391909', 'home': 'LR Vicenza V.', 'away': 'Sudtirol', 'league': 'İtalya Serie B', 'odds': [2.2, 2.9, 2.5, 1.53, 1.84, 1.62, 1.72, 2.86, 1.87, 3.17], 'ht': '0-0', 'ft': '0-1'},
        {'day': '2026-12-19', 'time': '17:00', 'code': '3391914', 'home': 'Carrarese C. 1908', 'away': 'AS Avellino 1912', 'league': 'İtalya Serie B', 'odds': [2.0, 2.86, 2.86, 1.54, 1.81, 1.6, 1.73, 2.6, 1.89, 3.48], 'ht': '1-0', 'ft': '1-1'},
        {'day': '2026-12-19', 'time': '17:00', 'code': '3391908', 'home': 'Benevento', 'away': 'AC Pisa', 'league': 'İtalya Serie B', 'odds': [2.02, 2.97, 2.73, 1.67, 1.65, 1.51, 1.86, 2.58, 1.96, 3.29], 'ht': '2-1', 'ft': '4-1'},
        {'day': '2026-12-19', 'time': '17:00', 'code': '3391911', 'home': 'Juve Stabia', 'away': 'Mantova 1911', 'league': 'İtalya Serie B', 'odds': [2.67, 3.09, 1.99, 1.83, 1.53, 1.42, 2.0, 3.19, 2.04, 2.52], 'ht': '1-0', 'ft': '1-2'},
        {'day': '2026-12-19', 'time': '17:30', 'code': '3391692', 'home': 'Augsburg', 'away': 'Paderborn', 'league': 'Almanya Bundesliga', 'odds': [1.41, 4.04, 4.03, 2.77, 1.19, 1.26, 2.46, 1.81, 2.48, 4.1], 'ht': '0-1', 'ft': '3-2'},
        {'day': '2026-12-19', 'time': '17:30', 'code': '3391695', 'home': 'B. Leverkusen', 'away': 'E. Frankfurt', 'league': 'Almanya Bundesliga', 'odds': [1.28, 4.79, 4.76, 3.61, 1.08, 1.2, 2.74, 1.62, 2.75, 4.49], 'ht': '1-0', 'ft': '4-1'},
        {'day': '2026-12-19', 'time': '17:30', 'code': '3391696', 'home': 'Mainz', 'away': 'Köln', 'league': 'Almanya Bundesliga', 'odds': [1.69, 3.42, 3.15, 2.13, 1.36, 1.35, 2.19, 2.16, 2.2, 3.54], 'ht': '2-1', 'ft': '2-2'},
        {'day': '2026-12-19', 'time': '17:30', 'code': '3391699', 'home': 'Elversberg', 'away': 'Hamburg', 'league': 'Almanya Bundesliga', 'odds': [1.58, 3.52, 3.52, 2.17, 1.35, 1.35, 2.16, 2.03, 2.23, 3.84], 'ht': '0-0', 'ft': '1-1'},
        {'day': '2026-12-19', 'time': '18:00', 'code': '3391588', 'home': 'FCV Dender EH', 'away': 'Eupen', 'league': 'Belçika 2. Lig, İlk Etap', 'odds': [1.87, 3.03, 2.62, 1.8, 1.44, 1.36, 1.95, 2.36, 2.0, 3.1], 'ht': '0-0', 'ft': '3-1'},
        {'day': '2026-12-19', 'time': '18:00', 'code': '3391592', 'home': 'KAA Gent II', 'away': 'RFC Liege', 'league': 'Belçika 2. Lig, İlk Etap', 'odds': [2.13, 3.11, 2.19, 2.01, 1.34, 1.28, 2.15, 2.58, 2.08, 2.64], 'ht': '3-0', 'ft': '3-0'},
        {'day': '2026-12-19', 'time': '18:00', 'code': '3391598', 'home': 'SK Beveren', 'away': 'Mechelen', 'league': 'Belçika Pro Lig', 'odds': [1.71, 3.37, 3.15, 1.96, 1.45, 1.41, 2.04, 2.21, 2.12, 3.61], 'ht': '0-1', 'ft': '1-1'},
        {'day': '2026-12-19', 'time': '18:00', 'code': '3391777', 'home': 'Debrecen', 'away': 'Paksi', 'league': 'Macaristan 1. Ligi', 'odds': [1.44, 3.58, 3.65, 2.29, 1.23, 1.27, 2.16, 1.84, 2.26, 3.84], 'ht': '2-2', 'ft': '2-3'},
        {'day': '2026-12-19', 'time': '18:00', 'code': '3391757', 'home': 'Volos', 'away': 'APO Levadeiakos', 'league': 'Yunanistan Süper Lig', 'odds': [2.49, 2.72, 2.09, 1.41, 1.87, 1.63, 1.58, 3.17, 1.76, 2.74], 'ht': '2-2', 'ft': '2-2'},
        {'day': '2026-12-19', 'time': '18:00', 'code': '3392569', 'home': 'Middlesbrough', 'away': 'Portsmouth', 'league': 'İngiltere Championship', 'odds': [1.25, 4.18, 6.22, 1.84, 1.52, 1.73, 1.6, 1.68, 2.26, 6.15], 'ht': '0-0', 'ft': '1-0'},
        {'day': '2026-12-19', 'time': '18:00', 'code': '3392570', 'home': 'Derby County', 'away': 'Lincoln City', 'league': 'İngiltere Championship', 'odds': [2.0, 2.95, 2.76, 1.53, 1.83, 1.64, 1.7, 2.65, 1.87, 3.46], 'ht': '0-0', 'ft': '1-1'},
        {'day': '2026-12-19', 'time': '18:00', 'code': '3392571', 'home': 'Norwich City', 'away': 'Wolverhampton', 'league': 'İngiltere Championship', 'odds': [2.68, 3.08, 1.98, 1.84, 1.53, 1.42, 2.01, 3.2, 2.04, 2.5], 'ht': '1-1', 'ft': '3-1'},
        {'day': '2026-12-19', 'time': '18:00', 'code': '3392574', 'home': 'Burnley', 'away': 'Stoke City', 'league': 'İngiltere Championship', 'odds': [2.23, 3.01, 2.38, 1.67, 1.65, 1.5, 1.87, 2.83, 1.96, 2.98], 'ht': '0-2', 'ft': '3-3'},
        {'day': '2026-12-19', 'time': '18:00', 'code': '3392576', 'home': 'Wrexham', 'away': 'QPR', 'league': 'İngiltere Championship', 'odds': [1.99, 2.88, 2.84, 1.47, 1.91, 1.68, 1.65, 2.66, 1.84, 3.55], 'ht': '0-0', 'ft': '2-1'},
        {'day': '2026-12-19', 'time': '18:00', 'code': '3392577', 'home': 'Southampton', 'away': 'Blackburn R.', 'league': 'İngiltere Championship', 'odds': [1.44, 3.74, 4.2, 2.07, 1.4, 1.44, 1.96, 1.89, 2.24, 4.45], 'ht': '1-1', 'ft': '3-2'},
        {'day': '2026-12-19', 'time': '18:00', 'code': '3392604', 'home': 'Man. City', 'away': 'Hull City', 'league': 'İngiltere Premier Lig', 'odds': [1.09, 5.92, 8.83, 2.62, 1.22, 1.59, 1.75, 1.42, 2.75, 7.41], 'ht': '1-0', 'ft': '2-1'},
        {'day': '2026-12-19', 'time': '18:00', 'code': '3392607', 'home': 'Bournemouth', 'away': 'Coventry', 'league': 'İngiltere Premier Lig', 'odds': [1.21, 4.58, 6.41, 2.19, 1.35, 1.57, 1.78, 1.59, 2.44, 6.03], 'ht': '1-0', 'ft': '1-1'},
        {'day': '2026-12-19', 'time': '18:00', 'code': '3392609', 'home': 'Leeds Utd', 'away': 'Fulham', 'league': 'İngiltere Premier Lig', 'odds': [1.59, 3.22, 3.87, 1.59, 1.75, 1.68, 1.65, 2.14, 1.96, 4.45], 'ht': '0-0', 'ft': '3-0'},
        {'day': '2026-12-19', 'time': '18:00', 'code': '3392122', 'home': 'Motherwell', 'away': 'Dundee', 'league': 'İskoçya Premiership', 'odds': [1.61, 3.3, 3.59, 1.85, 1.52, 1.47, 1.91, 2.11, 2.09, 4.01], 'ht': '1-0', 'ft': '2-0'},
        {'day': '2026-12-19', 'time': '18:00', 'code': '3392123', 'home': 'Hibernian', 'away': 'St. Johnstone', 'league': 'İskoçya Premiership', 'odds': [1.57, 3.39, 3.72, 1.95, 1.46, 1.44, 1.97, 2.04, 2.15, 4.07], 'ht': '2-0', 'ft': '2-2'},
        {'day': '2026-12-19', 'time': '18:00', 'code': '3392124', 'home': 'St. Mirren', 'away': 'Falkirk', 'league': 'İskoçya Premiership', 'odds': [1.96, 3.1, 2.72, 1.84, 1.52, 1.41, 2.02, 2.48, 2.05, 3.23], 'ht': '2-0', 'ft': '2-2'},
        {'day': '2026-12-19', 'time': '18:00', 'code': '3392125', 'home': 'Dundee Utd', 'away': 'Kilmarnock', 'league': 'İskoçya Premiership', 'odds': [1.66, 3.62, 3.08, 2.51, 1.24, 1.25, 2.49, 2.1, 2.32, 3.4], 'ht': '0-0', 'ft': '1-0'},
        {'day': '2026-12-19', 'time': '18:15', 'code': '3392164', 'home': 'AD Ceuta', 'away': 'Eibar', 'league': 'İspanya 2. Lig', 'odds': [2.98, 3.09, 1.84, 1.76, 1.58, 1.47, 1.91, 3.51, 2.02, 2.38], 'ht': '0-1', 'ft': '0-2'},
        {'day': '2026-12-19', 'time': '18:15', 'code': '3392283', 'home': 'Valencia', 'away': 'Espanyol', 'league': 'İspanya La Liga', 'odds': [1.9, 2.91, 3.02, 1.51, 1.85, 1.65, 1.67, 2.52, 1.88, 3.69], 'ht': '0-2', 'ft': '0-2'},
        {'day': '2026-12-19', 'time': '18:30', 'code': '3391766', 'home': 'VVV Venlo', 'away': 'Jong Utrecht', 'league': 'Hollanda 1. Lig', 'odds': [1.43, 3.73, 3.53, 2.82, 1.12, 1.17, 2.56, 1.78, 2.43, 3.63], 'ht': '1-0', 'ft': '2-3'},
        {'day': '2026-12-19', 'time': '18:30', 'code': '3391759', 'home': 'Excelsior', 'away': 'AZ Alkmaar', 'league': 'Hollanda Eredivisie', 'odds': [3.52, 3.5, 1.59, 2.14, 1.36, 1.36, 2.14, 3.85, 2.22, 2.04], 'ht': '1-1', 'ft': '1-3'},
        {'day': '2026-12-19', 'time': '19:00', 'code': '3392708', 'home': 'F. Karagümrük', 'away': 'Bodrum FK', 'league': 'Türkiye 1. Lig', 'odds': [1.61, 2.94, 3.49, 1.56, 1.65, 1.55, 1.65, 2.12, 1.9, 4.0], 'ht': '1-0', 'ft': '1-2'},
        {'day': '2026-12-19', 'time': '19:00', 'code': '3392719', 'home': 'Galatasaray', 'away': 'Alanyaspor', 'league': 'Türkiye Süper Ligi', 'odds': [1.05, 6.59, 10.95, 2.73, 1.2, 1.67, 1.66, 1.35, 2.9, 8.58], 'ht': '1-0', 'ft': '1-1'},
        {'day': '2026-12-19', 'time': '19:15', 'code': '3391913', 'home': 'Empoli', 'away': 'Sampdoria', 'league': 'İtalya Serie B', 'odds': [2.93, 2.81, 1.98, 1.53, 1.84, 1.62, 1.72, 3.56, 1.88, 2.57], 'ht': '1-0', 'ft': '2-0'},
        {'day': '2026-12-19', 'time': '20:00', 'code': '3392563', 'home': 'Rijeka', 'away': 'NK Slaven', 'league': 'Hırvatistan 1. HNL', 'odds': [1.26, 3.8, 5.17, 1.78, 1.46, 1.59, 1.61, 1.69, 2.14, 5.31], 'ht': '2-0', 'ft': '2-1'},
        {'day': '2026-12-19', 'time': '20:00', 'code': '3392703', 'home': 'Botosani', 'away': 'FCSB', 'league': 'Romanya 1. Lig', 'odds': [3.52, 3.28, 1.52, 1.95, 1.36, 1.36, 1.96, 3.82, 2.11, 1.95], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-19', 'time': '20:00', 'code': '3392310', 'home': 'Grasshoppers', 'away': 'Luzern', 'league': 'İsviçre Süper Lig', 'odds': [3.42, 3.81, 1.54, 2.75, 1.19, 1.23, 2.59, 3.64, 2.42, 1.95], 'ht': '1-2', 'ft': '3-2'},
        {'day': '2026-12-19', 'time': '20:00', 'code': '3392311', 'home': 'Lausanne', 'away': 'St. Gallen', 'league': 'İsviçre Süper Lig', 'odds': [2.64, 3.29, 1.93, 2.0, 1.42, 1.36, 2.14, 3.15, 2.11, 2.44], 'ht': '1-1', 'ft': '2-2'},
        {'day': '2026-12-19', 'time': '20:00', 'code': '3391919', 'home': 'AC Milan', 'away': 'Como 1907', 'league': 'İtalya Serie A', 'odds': [2.22, 3.08, 2.34, 1.84, 1.53, 1.41, 2.02, 2.76, 2.03, 2.88], 'ht': '1-0', 'ft': '1-1'},
        {'day': '2026-12-19', 'time': '20:15', 'code': '3391597', 'home': 'Cercle Brugge', 'away': 'Zulte Waregem', 'league': 'Belçika Pro Lig', 'odds': [2.0, 3.13, 2.63, 1.84, 1.53, 1.42, 2.0, 2.53, 2.04, 3.16], 'ht': '1-1', 'ft': '3-3'},
        {'day': '2026-12-19', 'time': '20:30', 'code': '3391693', 'home': 'Leipzig', 'away': 'B. Dortmund', 'league': 'Almanya Bundesliga', 'odds': [1.96, 3.52, 2.45, 2.8, 1.18, 1.17, 2.84, 2.36, 2.37, 2.81], 'ht': '1-0', 'ft': '2-0'},
        {'day': '2026-12-19', 'time': '20:30', 'code': '3391779', 'home': 'Ujpest', 'away': 'Ferencvaros', 'league': 'Macaristan 1. Ligi', 'odds': [4.36, 3.77, 1.33, 2.2, 1.26, 1.35, 1.99, 4.42, 2.29, 1.71], 'ht': '0-1', 'ft': '1-1'},
        {'day': '2026-12-19', 'time': '20:30', 'code': '3391751', 'home': 'Asteras T.', 'away': 'PAOK', 'league': 'Yunanistan Süper Lig', 'odds': [4.84, 3.4, 1.34, 1.64, 1.57, 1.64, 1.57, 5.1, 2.04, 1.78], 'ht': '0-1', 'ft': '1-2'},
        {'day': '2026-12-19', 'time': '20:30', 'code': '3392606', 'home': 'Liverpool', 'away': 'Tottenham', 'league': 'İngiltere Premier Lig', 'odds': [1.61, 3.38, 3.52, 2.0, 1.42, 1.41, 2.04, 2.08, 2.16, 3.88], 'ht': '1-0', 'ft': '2-1'},
        {'day': '2026-12-19', 'time': '20:30', 'code': '3392158', 'home': 'Burgos', 'away': 'Girona', 'league': 'İspanya 2. Lig', 'odds': [2.5, 2.92, 2.18, 1.53, 1.84, 1.63, 1.71, 3.19, 1.86, 2.85], 'ht': '0-1', 'ft': '3-1'},
        {'day': '2026-12-19', 'time': '20:30', 'code': '3392162', 'home': 'R. Sociedad B', 'away': 'Cordoba', 'league': 'İspanya 2. Lig', 'odds': [2.53, 3.33, 1.98, 2.27, 1.31, 1.28, 2.4, 2.96, 2.21, 2.44], 'ht': '1-2', 'ft': '2-2'},
        {'day': '2026-12-19', 'time': '20:30', 'code': '3392285', 'home': 'Osasuna', 'away': 'Villarreal', 'league': 'İspanya La Liga', 'odds': [2.63, 3.1, 2.01, 1.85, 1.51, 1.41, 2.03, 3.15, 2.05, 2.53], 'ht': '1-3', 'ft': '1-3'},
        {'day': '2026-12-19', 'time': '20:45', 'code': '3391764', 'home': 'F. Sittard', 'away': 'S. Rotterdam', 'league': 'Hollanda Eredivisie', 'odds': [2.25, 3.16, 2.28, 2.04, 1.41, 1.33, 2.22, 2.72, 2.13, 2.75], 'ht': '1-0', 'ft': '1-2'},
        {'day': '2026-12-19', 'time': '21:00', 'code': '3392029', 'home': 'Alverca', 'away': 'Gil Vicente', 'league': 'Portekiz Premier Lig', 'odds': [2.26, 2.85, 2.46, 1.49, 1.88, 1.65, 1.69, 2.92, 1.84, 3.15], 'ht': '0-0', 'ft': '0-1'},
        {'day': '2026-12-19', 'time': '21:00', 'code': '3391753', 'home': 'AE Kifisia', 'away': 'Atromitos', 'league': 'Yunanistan Süper Lig', 'odds': [1.86, 2.85, 2.79, 1.5, 1.72, 1.56, 1.65, 2.44, 1.84, 3.4], 'ht': '0-1', 'ft': '2-1'},
        {'day': '2026-12-19', 'time': '21:30', 'code': '3391912', 'home': 'Ascoli', 'away': 'Modena', 'league': 'İtalya Serie B', 'odds': [2.74, 3.01, 1.99, 1.84, 1.52, 1.41, 2.03, 3.21, 2.05, 2.49], 'ht': '0-2', 'ft': '0-2'},
        {'day': '2026-12-19', 'time': '22:00', 'code': '3391591', 'home': 'C. Brugge U23', 'away': 'Francs Borains', 'league': 'Belçika 2. Lig, İlk Etap', 'odds': [2.45, 3.08, 1.94, 1.89, 1.39, 1.32, 2.03, 2.92, 2.03, 2.42], 'ht': '0-0', 'ft': '0-2'},
        {'day': '2026-12-19', 'time': '22:00', 'code': '3386938', 'home': 'Almere City', 'away': 'Vitesse', 'league': 'Hollanda 1. Lig', 'odds': [1.39, 3.71, 3.86, 2.26, 1.24, 1.3, 2.09, 1.79, 2.27, 4.03], 'ht': '0-0', 'ft': '0-1'},
        {'day': '2026-12-19', 'time': '22:30', 'code': '3391690', 'home': 'Bochum', 'away': 'Magdeburg', 'league': 'Almanya Bundesliga 2', 'odds': [2.1, 3.21, 2.42, 1.96, 1.45, 1.37, 2.12, 2.62, 2.08, 2.93], 'ht': '0-0', 'ft': '2-3'},
        {'day': '2026-12-19', 'time': '22:45', 'code': '3391595', 'home': 'Charleroi', 'away': 'KRC Genk', 'league': 'Belçika Pro Lig', 'odds': [2.03, 3.16, 2.54, 1.92, 1.47, 1.38, 2.09, 2.56, 2.08, 3.05], 'ht': '1-1', 'ft': '2-3'},
        {'day': '2026-12-19', 'time': '22:45', 'code': '3391596', 'home': 'Lommel SK', 'away': 'RAAL La Louviere', 'league': 'Belçika Pro Lig', 'odds': [2.07, 3.09, 2.54, 1.74, 1.59, 1.47, 1.92, 2.64, 1.99, 3.12], 'ht': '1-1', 'ft': '3-3'},
        {'day': '2026-12-19', 'time': '22:45', 'code': '3391916', 'home': 'AS Roma', 'away': 'Juventus', 'league': 'İtalya Serie A', 'odds': [1.65, 3.23, 3.51, 1.88, 1.5, 1.45, 1.96, 2.13, 2.11, 3.9], 'ht': '0-2', 'ft': '0-3'},
        {'day': '2026-12-19', 'time': '23:00', 'code': '3391765', 'home': 'Utrecht', 'away': 'Heerenveen', 'league': 'Hollanda Eredivisie', 'odds': [2.62, 3.36, 1.92, 2.33, 1.29, 1.26, 2.44, 3.02, 2.24, 2.37], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-19', 'time': '23:00', 'code': '3392165', 'home': 'Almeria', 'away': 'Real Valladolid', 'league': 'İspanya 2. Lig', 'odds': [1.62, 3.35, 3.49, 1.92, 1.47, 1.44, 1.97, 2.11, 2.13, 3.9], 'ht': '0-3', 'ft': '1-3'},
        {'day': '2026-12-19', 'time': '23:30', 'code': '3392025', 'home': 'Arouca', 'away': 'Casa Pia', 'league': 'Portekiz Premier Lig', 'odds': [1.62, 3.12, 3.81, 1.62, 1.71, 1.62, 1.71, 2.15, 1.98, 4.32], 'ht': '1-1', 'ft': '1-1'},
        {'day': '2026-12-20', 'time': '11:00', 'code': '3391579', 'home': 'Adelaide Utd', 'away': 'Newcastle Utd Jets', 'league': 'Avustralya A-Ligi', 'odds': [2.02, 3.46, 2.39, 2.63, 1.22, 1.2, 2.71, 2.44, 2.32, 2.78], 'ht': '0-0', 'ft': '1-1'},
        {'day': '2026-12-20', 'time': '11:30', 'code': '3391795', 'home': 'Bhayangkara', 'away': 'Pusamania Borneo', 'league': 'Endonezya 1. Lig', 'odds': [2.01, 2.86, 2.5, 1.66, 1.54, 1.41, 1.84, 2.52, 1.93, 3.02], 'ht': '0-0', 'ft': '1-0'},
        {'day': '2026-12-20', 'time': '11:30', 'code': '3391796', 'home': 'Arema', 'away': 'Persib Bandung', 'league': 'Endonezya 1. Lig', 'odds': [3.81, 3.4, 1.45, 1.85, 1.41, 1.43, 1.82, 4.14, 2.08, 1.9], 'ht': '2-2', 'ft': '3-6'},
        {'day': '2026-12-20', 'time': '11:45', 'code': '3392003', 'home': 'Kuching FA', 'away': 'Selangor FA', 'league': 'Malezya Süper Ligi', 'odds': [2.04, 3.06, 2.32, 1.99, 1.35, 1.28, 2.14, 2.49, 2.07, 2.76], 'ht': '0-0', 'ft': '0-2'},
        {'day': '2026-12-20', 'time': '12:00', 'code': '3392154', 'home': 'AmaZulu', 'away': 'Kruger Utd', 'league': 'Güney Afrika Premier Lig', 'odds': [1.49, 2.86, 4.37, 1.33, 2.02, 1.9, 1.38, 2.05, 1.78, 5.03], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-20', 'time': '13:30', 'code': '3392707', 'home': 'İstanbulspor', 'away': 'Sivasspor', 'league': 'Türkiye 1. Lig', 'odds': [2.07, 2.9, 2.39, 1.72, 1.5, 1.39, 1.9, 2.57, 1.95, 2.9], 'ht': '0-0', 'ft': '3-0'},
        {'day': '2026-12-20', 'time': '13:30', 'code': '3392717', 'home': 'Gençlerbirliği', 'away': 'Çorum FK', 'league': 'Türkiye Süper Ligi', 'odds': [2.44, 3.02, 2.17, 1.67, 1.65, 1.51, 1.86, 3.04, 1.96, 2.77], 'ht': '1-1', 'ft': '2-1'},
        {'day': '2026-12-20', 'time': '14:00', 'code': '3392034', 'home': 'Vizela', 'away': 'Penafiel', 'league': 'Portekiz 2. Lig', 'odds': [2.2, 2.76, 2.32, 1.44, 1.81, 1.59, 1.61, 2.85, 1.78, 2.98], 'ht': '1-1', 'ft': '3-2'},
        {'day': '2026-12-20', 'time': '14:15', 'code': '3391758', 'home': 'NEC Nijmegen', 'away': 'ADO Den Haag', 'league': 'Hollanda Eredivisie', 'odds': [1.28, 4.4, 5.15, 2.67, 1.21, 1.35, 2.2, 1.65, 2.54, 4.94], 'ht': '1-0', 'ft': '3-0'},
        {'day': '2026-12-20', 'time': '14:30', 'code': '3391782', 'home': 'Hyderabad', 'away': 'Churchill B. SC', 'league': 'Hindistan Süper Ligi', 'odds': [1.64, 3.12, 3.14, 1.83, 1.42, 1.38, 1.91, 2.1, 2.03, 3.56], 'ht': '0-1', 'ft': '1-2'},
        {'day': '2026-12-20', 'time': '14:30', 'code': '3391923', 'home': 'Fiorentina', 'away': 'Bologna', 'league': 'İtalya Serie A', 'odds': [1.99, 2.91, 2.81, 1.64, 1.69, 1.53, 1.84, 2.56, 1.95, 3.38], 'ht': '1-0', 'ft': '1-3'},
        {'day': '2026-12-20', 'time': '15:00', 'code': '3391778', 'home': 'B. Honved', 'away': 'ETO Gyor', 'league': 'Macaristan 1. Ligi', 'odds': [2.51, 3.04, 1.91, 1.99, 1.35, 1.29, 2.14, 2.92, 2.08, 2.36], 'ht': '0-1', 'ft': '0-2'},
        {'day': '2026-12-20', 'time': '15:00', 'code': '3392126', 'home': 'Aberdeen', 'away': 'Celtic', 'league': 'İskoçya Premiership', 'odds': [5.21, 4.31, 1.29, 2.44, 1.26, 1.4, 2.06, 5.05, 2.47, 1.67], 'ht': '0-2', 'ft': '0-3'},
        {'day': '2026-12-20', 'time': '15:30', 'code': '3391685', 'home': 'Darmstadt 98', 'away': 'G. Furth', 'league': 'Almanya Bundesliga 2', 'odds': [2.08, 3.13, 2.5, 1.79, 1.56, 1.45, 1.96, 2.65, 2.02, 3.07], 'ht': '2-0', 'ft': '2-0'},
        {'day': '2026-12-20', 'time': '15:30', 'code': '3391687', 'home': 'Hannover 96', 'away': 'Kaiserslautern', 'league': 'Almanya Bundesliga 2', 'odds': [1.92, 3.23, 2.7, 2.1, 1.38, 1.32, 2.25, 2.38, 2.16, 3.14], 'ht': '2-1', 'ft': '3-1'},
        {'day': '2026-12-20', 'time': '15:30', 'code': '3391688', 'home': 'Heidenheim', 'away': 'Braunschweig', 'league': 'Almanya Bundesliga 2', 'odds': [1.6, 3.54, 3.38, 2.34, 1.29, 1.29, 2.32, 2.03, 2.29, 3.67], 'ht': '1-1', 'ft': '3-2'},
        {'day': '2026-12-20', 'time': '15:30', 'code': '3391594', 'home': 'Standard Liege', 'away': 'Anderlecht', 'league': 'Belçika Pro Lig', 'odds': [2.83, 3.17, 1.88, 1.95, 1.46, 1.38, 2.1, 3.29, 2.1, 2.38], 'ht': '0-1', 'ft': '0-2'},
        {'day': '2026-12-20', 'time': '16:00', 'code': '3468332', 'home': 'Etoile Sahel', 'away': 'Stade Tunisien', 'league': 'Tunus 1. Lig', 'odds': [1.94, 2.49, 3.03, 1.19, 2.46, 2.02, 1.33, 2.71, 1.59, 3.96], 'ht': '0-1', 'ft': '1-1'},
        {'day': '2026-12-20', 'time': '16:00', 'code': '3468334', 'home': 'CS Hammam', 'away': 'US Monastir', 'league': 'Tunus 1. Lig', 'odds': [3.31, 2.43, 1.87, 1.16, 2.61, 2.12, 1.29, 4.3, 1.57, 2.64], 'ht': '0-1', 'ft': '2-1'},
        {'day': '2026-12-20', 'time': '16:00', 'code': '3468340', 'home': 'Js Omrane', 'away': 'Hammam Sousse', 'league': 'Tunus 1. Lig', 'odds': [1.82, 2.5, 3.38, 1.19, 2.44, 2.03, 1.32, 2.54, 1.61, 4.3], 'ht': '1-1', 'ft': '2-1'},
        {'day': '2026-12-20', 'time': '16:00', 'code': '3468342', 'home': 'A Sakiet Edayer', 'away': 'US Ben Guerdane', 'league': 'Tunus 1. Lig', 'odds': [1.84, 2.49, 3.31, 1.18, 2.48, 2.05, 1.31, 2.57, 1.6, 4.25], 'ht': '0-0', 'ft': '0-1'},
        {'day': '2026-12-20', 'time': '16:00', 'code': '3392709', 'home': 'Iğdır FK', 'away': 'Vanspor FK', 'league': 'Türkiye 1. Lig', 'odds': [1.36, 3.38, 4.54, 1.65, 1.55, 1.6, 1.6, 1.82, 2.03, 4.85], 'ht': '1-0', 'ft': '2-0'},
        {'day': '2026-12-20', 'time': '16:00', 'code': '3392718', 'home': 'Samsunspor', 'away': 'Gaziantep FK', 'league': 'Türkiye Süper Ligi', 'odds': [1.78, 3.22, 3.06, 1.86, 1.51, 1.43, 1.98, 2.29, 2.08, 3.55], 'ht': '1-0', 'ft': '1-1'},
        {'day': '2026-12-20', 'time': '16:00', 'code': '3392157', 'home': 'Albacete', 'away': 'Mallorca', 'league': 'İspanya 2. Lig', 'odds': [2.17, 2.92, 2.5, 1.52, 1.84, 1.63, 1.7, 2.85, 1.86, 3.2], 'ht': '0-1', 'ft': '1-1'},
        {'day': '2026-12-20', 'time': '16:00', 'code': '3392289', 'home': 'Vallecano', 'away': 'Malaga', 'league': 'İspanya La Liga', 'odds': [1.39, 3.76, 4.69, 1.96, 1.45, 1.53, 1.84, 1.83, 2.23, 4.87], 'ht': '1-1', 'ft': '3-2'},
        {'day': '2026-12-20', 'time': '16:00', 'code': '3392313', 'home': 'Vaduz', 'away': 'Lugano', 'league': 'İsviçre Süper Lig', 'odds': [3.21, 3.7, 1.61, 2.77, 1.19, 1.21, 2.66, 3.46, 2.41, 2.02], 'ht': '1-0', 'ft': '2-2'},
        {'day': '2026-12-20', 'time': '16:30', 'code': '3392153', 'home': 'Richards Bay', 'away': 'Siwelele', 'league': 'Güney Afrika Premier Lig', 'odds': [2.77, 2.8, 2.85, 1.3, 2.08, 1.71, 1.51, 3.0, 1.7, 3.07], 'ht': '1-0', 'ft': '2-0'},
        {'day': '2026-12-20', 'time': '16:30', 'code': '3392155', 'home': 'TS Galaxy', 'away': 'Milford', 'league': 'Güney Afrika Premier Lig', 'odds': [2.2, 2.41, 2.66, 1.24, 2.25, 1.83, 1.43, 2.89, 1.65, 3.4], 'ht': '0-1', 'ft': '0-1'},
        {'day': '2026-12-20', 'time': '16:30', 'code': '3391761', 'home': 'Feyenoord', 'away': 'Twente', 'league': 'Hollanda Eredivisie', 'odds': [1.88, 3.47, 2.62, 2.54, 1.24, 1.23, 2.6, 2.31, 2.3, 3.0], 'ht': '1-0', 'ft': '1-4'},
        {'day': '2026-12-20', 'time': '16:30', 'code': '3391762', 'home': 'SC Cambuur', 'away': 'Groningen', 'league': 'Hollanda Eredivisie', 'odds': [2.26, 3.35, 2.17, 2.48, 1.25, 1.23, 2.6, 2.67, 2.27, 2.58], 'ht': '0-0', 'ft': '1-2'},
        {'day': '2026-12-20', 'time': '17:00', 'code': '3391781', 'home': 'Odisha', 'away': 'Kerala Blasters', 'league': 'Hindistan Süper Ligi', 'odds': [2.95, 3.08, 1.72, 1.76, 1.47, 1.41, 1.87, 3.43, 1.99, 2.2], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-20', 'time': '17:00', 'code': '3392565', 'home': 'D. Zagreb', 'away': 'Hajduk Split', 'league': 'Hırvatistan 1. HNL', 'odds': [1.28, 3.77, 4.97, 1.93, 1.37, 1.49, 1.73, 1.68, 2.2, 5.02], 'ht': '1-0', 'ft': '2-1'},
        {'day': '2026-12-20', 'time': '17:00', 'code': '3392038', 'home': 'Leixoes', 'away': 'S. Farense', 'league': 'Portekiz 2. Lig', 'odds': [1.87, 2.85, 2.78, 1.5, 1.72, 1.56, 1.65, 2.45, 1.84, 3.4], 'ht': '0-0', 'ft': '1-0'},
        {'day': '2026-12-20', 'time': '17:00', 'code': '3392601', 'home': 'Sunderland', 'away': 'Crystal Palace', 'league': 'İngiltere Premier Lig', 'odds': [2.06, 2.9, 2.7, 1.58, 1.76, 1.57, 1.77, 2.66, 1.9, 3.32], 'ht': '0-2', 'ft': '2-2'},
        {'day': '2026-12-20', 'time': '17:00', 'code': '3392602', 'home': 'Brighton', 'away': 'Ipswich Town', 'league': 'İngiltere Premier Lig', 'odds': [1.14, 5.06, 7.78, 2.18, 1.35, 1.68, 1.65, 1.52, 2.51, 7.0], 'ht': '1-0', 'ft': '4-0'},
        {'day': '2026-12-20', 'time': '17:00', 'code': '3392603', 'home': 'Nottingham F.', 'away': 'Everton', 'league': 'İngiltere Premier Lig', 'odds': [1.89, 2.92, 3.04, 1.54, 1.81, 1.63, 1.71, 2.49, 1.9, 3.68], 'ht': '1-0', 'ft': '2-1'},
        {'day': '2026-12-20', 'time': '17:00', 'code': '3391920', 'home': 'Torino', 'away': 'Cagliari', 'league': 'İtalya Serie A', 'odds': [1.78, 2.85, 3.46, 1.52, 1.85, 1.66, 1.67, 2.34, 1.9, 4.03], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-20', 'time': '17:00', 'code': '3391922', 'home': 'Venezia', 'away': 'AC Monza', 'league': 'İtalya Serie A', 'odds': [2.0, 2.98, 2.74, 1.73, 1.6, 1.47, 1.93, 2.54, 2.0, 3.27], 'ht': '1-1', 'ft': '1-2'},
        {'day': '2026-12-20', 'time': '17:00', 'code': '3391910', 'home': 'Catanzaro', 'away': 'SS Arezzo', 'league': 'İtalya Serie B', 'odds': [1.58, 3.15, 3.98, 1.61, 1.72, 1.65, 1.68, 2.11, 1.99, 4.48], 'ht': '0-1', 'ft': '1-1'},
        {'day': '2026-12-20', 'time': '17:15', 'code': '3391776', 'home': 'Kisvarda', 'away': 'MTK Budapeşte', 'league': 'Macaristan 1. Ligi', 'odds': [2.34, 2.97, 2.07, 1.78, 1.46, 1.36, 1.96, 2.83, 1.98, 2.56], 'ht': '0-1', 'ft': '2-2'},
        {'day': '2026-12-20', 'time': '17:30', 'code': '3391694', 'home': 'Freiburg', 'away': 'Stuttgart', 'league': 'Almanya Bundesliga', 'odds': [1.72, 3.4, 3.07, 2.28, 1.31, 1.29, 2.34, 2.16, 2.25, 3.41], 'ht': '1-0', 'ft': '2-1'},
        {'day': '2026-12-20', 'time': '17:30', 'code': '3392121', 'home': 'Rangers', 'away': 'Hearts', 'league': 'İskoçya Premiership', 'odds': [1.34, 4.06, 4.82, 2.14, 1.36, 1.47, 1.91, 1.77, 2.32, 4.91], 'ht': '2-0', 'ft': '4-1'},
        {'day': '2026-12-20', 'time': '18:00', 'code': '3391589', 'home': 'Sporting Hasselt', 'away': 'KSC Lokeren Temse', 'league': 'Belçika 2. Lig, İlk Etap', 'odds': [2.2, 3.22, 2.08, 2.4, 1.2, 1.18, 2.5, 2.57, 2.21, 2.46], 'ht': '0-0', 'ft': '2-0'},
        {'day': '2026-12-20', 'time': '18:00', 'code': '3391600', 'home': 'St. Truidense', 'away': 'Kortrijk', 'league': 'Belçika Pro Lig', 'odds': [1.23, 4.65, 5.79, 2.42, 1.27, 1.46, 1.95, 1.61, 2.5, 5.51], 'ht': '2-0', 'ft': '5-1'},
        {'day': '2026-12-20', 'time': '18:00', 'code': '3392706', 'home': 'UTA Arad', 'away': 'U. Cluj', 'league': 'Romanya 1. Lig', 'odds': [2.26, 2.83, 2.2, 1.63, 1.58, 1.44, 1.81, 2.8, 1.9, 2.74], 'ht': '0-2', 'ft': '2-3'},
        {'day': '2026-12-20', 'time': '18:15', 'code': '3392163', 'home': 'Tenerife', 'away': 'Real Oviedo', 'league': 'İspanya 2. Lig', 'odds': [1.92, 2.81, 3.07, 1.41, 2.02, 1.76, 1.59, 2.59, 1.81, 3.82], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-20', 'time': '18:15', 'code': '3392286', 'home': 'Celta Vigo', 'away': 'Atl Madrid', 'league': 'İspanya La Liga', 'odds': [3.59, 3.12, 1.65, 1.62, 1.72, 1.61, 1.72, 4.15, 1.97, 2.21], 'ht': '0-1', 'ft': '0-2'},
        {'day': '2026-12-20', 'time': '18:30', 'code': '3392027', 'home': 'N. Madeira', 'away': 'Moreirense', 'league': 'Portekiz Premier Lig', 'odds': [2.2, 2.81, 2.56, 1.46, 1.95, 1.68, 1.65, 2.88, 1.83, 3.27], 'ht': '0-1', 'ft': '1-1'},
        {'day': '2026-12-20', 'time': '18:30', 'code': '3392308', 'home': 'Thun', 'away': 'Sion', 'league': 'İsviçre Süper Lig', 'odds': [3.01, 3.71, 1.66, 2.74, 1.2, 1.21, 2.66, 3.32, 2.38, 2.08], 'ht': '0-0', 'ft': '0-1'},
        {'day': '2026-12-20', 'time': '18:30', 'code': '3392312', 'home': 'Servette', 'away': 'Young Boys', 'league': 'İsviçre Süper Lig', 'odds': [3.32, 3.51, 1.63, 2.2, 1.34, 1.34, 2.21, 3.67, 2.23, 2.08], 'ht': '0-1', 'ft': '1-2'},
        {'day': '2026-12-20', 'time': '18:45', 'code': '3391763', 'home': 'Go Ahead Eagles', 'away': 'Ajax', 'league': 'Hollanda Eredivisie', 'odds': [4.13, 4.01, 1.41, 2.71, 1.2, 1.27, 2.41, 4.18, 2.47, 1.79], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-20', 'time': '19:00', 'code': '3392716', 'home': 'Muğlaspor', 'away': 'A. Keçiörengücü', 'league': 'Türkiye 1. Lig', 'odds': [2.75, 2.97, 1.83, 1.78, 1.46, 1.37, 1.93, 3.22, 1.99, 2.3], 'ht': '0-1', 'ft': '1-3'},
        {'day': '2026-12-20', 'time': '19:00', 'code': '3392721', 'home': 'Beşiktaş', 'away': 'Rizespor', 'league': 'Türkiye Süper Ligi', 'odds': [1.21, 4.84, 5.95, 2.76, 1.19, 1.38, 2.11, 1.57, 2.63, 5.47], 'ht': '1-0', 'ft': '3-0'},
        {'day': '2026-12-20', 'time': '19:15', 'code': '3391915', 'home': 'US Palermo', 'away': 'V. Entella', 'league': 'İtalya Serie B', 'odds': [1.3, 3.94, 5.63, 1.85, 1.51, 1.65, 1.67, 1.73, 2.23, 5.66], 'ht': '3-0', 'ft': '5-0'},
        {'day': '2026-12-20', 'time': '19:30', 'code': '3391697', 'home': 'Union Berlin', 'away': 'Hoffenheim', 'league': 'Almanya Bundesliga', 'odds': [3.46, 3.7, 1.56, 2.4, 1.28, 1.29, 2.33, 3.74, 2.32, 2.0], 'ht': '0-3', 'ft': '1-5'},
        {'day': '2026-12-20', 'time': '19:30', 'code': '3391775', 'home': 'Puskas A.', 'away': 'Zalaegerszeg', 'league': 'Macaristan 1. Ligi', 'odds': [1.75, 3.08, 2.85, 1.81, 1.44, 1.37, 1.92, 2.23, 2.01, 3.31], 'ht': '0-0', 'ft': '0-1'},
        {'day': '2026-12-20', 'time': '19:30', 'code': '3391755', 'home': 'Ofi Crete', 'away': 'PAE PS Kalamata', 'league': 'Yunanistan Süper Lig', 'odds': [1.5, 3.15, 3.77, 1.67, 1.53, 1.51, 1.72, 1.97, 1.99, 4.18], 'ht': '0-0', 'ft': '1-0'},
        {'day': '2026-12-20', 'time': '19:30', 'code': '3392608', 'home': 'Arsenal', 'away': 'Man. Utd', 'league': 'İngiltere Premier Lig', 'odds': [1.18, 4.89, 6.51, 2.41, 1.27, 1.51, 1.86, 1.56, 2.54, 6.0], 'ht': '2-1', 'ft': '3-2'},
        {'day': '2026-12-20', 'time': '20:00', 'code': '3391921', 'home': 'Genoa', 'away': 'Udinese', 'league': 'İtalya Serie A', 'odds': [2.0, 2.73, 2.98, 1.41, 2.03, 1.74, 1.59, 2.66, 1.81, 3.7], 'ht': '0-0', 'ft': '0-2'},
        {'day': '2026-12-20', 'time': '20:30', 'code': '3391599', 'home': 'U. S. Gilloise', 'away': 'Club Brugge', 'league': 'Belçika Pro Lig', 'odds': [1.94, 3.34, 2.59, 2.16, 1.35, 1.31, 2.29, 2.42, 2.18, 3.04], 'ht': '2-1', 'ft': '2-2'},
        {'day': '2026-12-20', 'time': '20:30', 'code': '3391756', 'home': 'Aris', 'away': 'Aek', 'league': 'Yunanistan Süper Lig', 'odds': [3.39, 3.0, 1.61, 1.65, 1.55, 1.48, 1.75, 3.84, 1.96, 2.1], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-20', 'time': '20:30', 'code': '3392160', 'home': 'S. Gijon', 'away': 'Leganes', 'league': 'İspanya 2. Lig', 'odds': [1.75, 2.93, 3.47, 1.52, 1.84, 1.67, 1.65, 2.32, 1.9, 4.08], 'ht': '2-0', 'ft': '3-0'},
        {'day': '2026-12-20', 'time': '20:30', 'code': '3392167', 'home': 'Andorra', 'away': 'Cadiz', 'league': 'İspanya 2. Lig', 'odds': [1.42, 3.52, 4.65, 1.74, 1.59, 1.64, 1.7, 1.9, 2.1, 4.97], 'ht': '0-0', 'ft': '1-0'},
        {'day': '2026-12-20', 'time': '20:30', 'code': '3392280', 'home': 'Getafe', 'away': 'Levante', 'league': 'İspanya La Liga', 'odds': [2.12, 2.8, 2.68, 1.46, 1.94, 1.68, 1.65, 2.79, 1.83, 3.39], 'ht': '0-0', 'ft': '1-0'},
        {'day': '2026-12-20', 'time': '20:30', 'code': '3392287', 'home': 'Alaves', 'away': 'Elche', 'league': 'İspanya La Liga', 'odds': [1.55, 3.26, 3.98, 1.67, 1.65, 1.61, 1.72, 2.08, 2.02, 4.45], 'ht': '0-0', 'ft': '2-0'},
        {'day': '2026-12-20', 'time': '21:00', 'code': '3392032', 'home': 'Torreense', 'away': 'CD Feirense', 'league': 'Portekiz 2. Lig', 'odds': [1.49, 3.11, 3.92, 1.49, 1.72, 1.68, 1.53, 2.02, 1.89, 4.49], 'ht': '0-0', 'ft': '1-1'},
        {'day': '2026-12-20', 'time': '21:00', 'code': '3392021', 'home': 'Estrela', 'away': 'Maritimo', 'league': 'Portekiz Premier Lig', 'odds': [1.76, 3.05, 3.29, 1.6, 1.73, 1.59, 1.74, 2.32, 1.95, 3.88], 'ht': '0-1', 'ft': '1-1'},
        {'day': '2026-12-20', 'time': '21:00', 'code': '3392701', 'home': 'D. Bükreş', 'away': 'Rapid 1923', 'league': 'Romanya 1. Lig', 'odds': [1.78, 2.95, 2.89, 1.56, 1.65, 1.53, 1.69, 2.34, 1.88, 3.49], 'ht': '0-1', 'ft': '1-2'},
        {'day': '2026-12-20', 'time': '21:15', 'code': '3391590', 'home': 'Lierse K.', 'away': 'J. KRC Genk U23', 'league': 'Belçika 2. Lig, İlk Etap', 'odds': [1.97, 3.14, 2.36, 2.14, 1.28, 1.23, 2.27, 2.4, 2.14, 2.76], 'ht': '1-1', 'ft': '1-2'},
        {'day': '2026-12-20', 'time': '21:15', 'code': '3391593', 'home': 'Westerlo', 'away': 'KAA Gent', 'league': 'Belçika Pro Lig', 'odds': [2.63, 3.13, 1.99, 1.91, 1.47, 1.39, 2.08, 3.12, 2.08, 2.5], 'ht': '2-0', 'ft': '3-2'},
        {'day': '2026-12-20', 'time': '21:30', 'code': '3391698', 'home': 'Schalke 04', 'away': "M'gladbach", 'league': 'Almanya Bundesliga', 'odds': [1.9, 3.28, 2.72, 2.07, 1.4, 1.34, 2.2, 2.38, 2.14, 3.18], 'ht': '1-0', 'ft': '2-1'},
        {'day': '2026-12-20', 'time': '22:45', 'code': '3391918', 'home': 'Atalanta', 'away': 'Napoli', 'league': 'İtalya Serie A', 'odds': [2.26, 3.33, 2.18, 2.35, 1.29, 1.25, 2.49, 2.69, 2.24, 2.62], 'ht': '1-2', 'ft': '2-2'},
        {'day': '2026-12-20', 'time': '23:00', 'code': '3392166', 'home': 'Castellon', 'away': 'Granada', 'league': 'İspanya 2. Lig', 'odds': [1.23, 4.32, 6.39, 1.96, 1.45, 1.67, 1.65, 1.64, 2.32, 6.17], 'ht': '0-0', 'ft': '1-0'},
        {'day': '2026-12-20', 'time': '23:00', 'code': '3392282', 'home': 'Dep. La Coruna', 'away': 'Real Madrid', 'league': 'İspanya La Liga', 'odds': [8.96, 6.08, 1.08, 2.81, 1.18, 1.53, 1.81, 7.37, 2.84, 1.4], 'ht': '0-1', 'ft': '0-3'},
        {'day': '2026-12-20', 'time': '23:30', 'code': '3392026', 'home': 'Santa Clara', 'away': 'V. Guimaraes', 'league': 'Portekiz Premier Lig', 'odds': [2.06, 2.92, 2.69, 1.51, 1.85, 1.65, 1.69, 2.72, 1.86, 3.39], 'ht': '0-0', 'ft': '1-1'},
        {'day': '2026-12-21', 'time': '11:00', 'code': '3396983', 'home': 'Macarthur', 'away': 'C. C. Mariners', 'league': 'Avustralya A-Ligi', 'odds': [1.54, 3.46, 3.81, 1.99, 1.43, 1.43, 1.99, 2.0, 2.18, 4.13], 'ht': '2-1', 'ft': '2-3'},
        {'day': '2026-12-21', 'time': '11:30', 'code': '3396996', 'home': 'Farmel', 'away': 'PSM Makassar', 'league': 'Endonezya 1. Lig', 'odds': [2.41, 2.84, 2.08, 1.66, 1.54, 1.41, 1.85, 2.92, 1.93, 2.59], 'ht': '0-1', 'ft': '2-2'},
        {'day': '2026-12-21', 'time': '17:00', 'code': '3396995', 'home': 'Mumbai City', 'away': 'Inter Kashi', 'league': 'Hindistan Süper Ligi', 'odds': [1.19, 3.89, 6.46, 1.64, 1.57, 1.83, 1.43, 1.61, 2.12, 6.45], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-21', 'time': '17:00', 'code': '3392712', 'home': 'Mardin 1969', 'away': 'Pendikspor', 'league': 'Türkiye 1. Lig', 'odds': [1.73, 3.04, 2.94, 1.64, 1.57, 1.47, 1.75, 2.26, 1.92, 3.5], 'ht': '0-0', 'ft': '1-1'},
        {'day': '2026-12-21', 'time': '20:00', 'code': '3472012', 'home': 'Hamkam', 'away': 'Kongsvinger', 'league': 'Norveç Eliteserien, Düş./Yük.', 'odds': [1.56, 3.72, 3.42, 2.2, 1.34, 1.35, 2.15, 2.04, 2.23, 3.81], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-21', 'time': '20:00', 'code': '3392710', 'home': 'Manisa FK', 'away': 'Sarıyer', 'league': 'Türkiye 1. Lig', 'odds': [1.96, 2.92, 2.54, 1.59, 1.61, 1.48, 1.75, 2.53, 1.88, 3.12], 'ht': '3-0', 'ft': '6-2'},
        {'day': '2026-12-21', 'time': '20:00', 'code': '3397017', 'home': 'Trabzonspor', 'away': 'Kocaelispor', 'league': 'Türkiye Süper Ligi', 'odds': [1.27, 4.24, 5.65, 2.05, 1.4, 1.57, 1.78, 1.69, 2.33, 5.57], 'ht': '0-0', 'ft': '0-1'},
        {'day': '2026-12-21', 'time': '21:00', 'code': '3392702', 'home': 'Un. Craiova', 'away': 'Otelul Galati', 'league': 'Romanya 1. Lig', 'odds': [1.19, 3.96, 6.45, 1.71, 1.51, 1.77, 1.47, 1.59, 2.16, 6.35], 'ht': '1-0', 'ft': '6-0'},
        {'day': '2026-12-21', 'time': '22:30', 'code': '3392159', 'home': 'Celta Vigo B', 'away': 'C. Dep. Eldense', 'league': 'İspanya 2. Lig', 'odds': [2.32, 2.96, 2.32, 1.68, 1.65, 1.49, 1.89, 2.9, 1.96, 2.89], 'ht': '1-2', 'ft': '1-3'},
        {'day': '2026-12-21', 'time': '23:00', 'code': '3397016', 'home': 'Chelsea', 'away': 'Aston Villa', 'league': 'İngiltere Premier Lig', 'odds': [1.78, 3.32, 2.98, 2.12, 1.37, 1.33, 2.21, 2.24, 2.18, 3.39], 'ht': '0-2', 'ft': '0-2'},
        {'day': '2026-12-21', 'time': '23:00', 'code': '3392288', 'home': 'Ath Bilbao', 'away': 'Real Betis', 'league': 'İspanya La Liga', 'odds': [1.76, 3.27, 3.08, 1.88, 1.5, 1.43, 1.98, 2.27, 2.08, 3.58], 'ht': '0-1', 'ft': '2-1'},
        {'day': '2026-12-21', 'time': '23:45', 'code': '3392028', 'home': 'Famalicao', 'away': 'Porto', 'league': 'Portekiz Premier Lig', 'odds': [6.34, 4.12, 1.25, 1.76, 1.58, 1.78, 1.57, 6.11, 2.2, 1.72], 'ht': '1-3', 'ft': '3-4'},
        {'day': '2026-12-22', 'time': '11:30', 'code': '3400687', 'home': 'Psim Yogyakarta', 'away': 'Garuda Yaksa', 'league': 'Endonezya 1. Lig', 'odds': [1.7, 3.06, 3.0, 1.72, 1.5, 1.43, 1.83, 2.2, 1.97, 3.5], 'ht': '1-1', 'ft': '3-1'},
        {'day': '2026-12-22', 'time': '14:30', 'code': '3400683', 'home': 'Bengaluru', 'away': 'Punjab', 'league': 'Hindistan Süper Ligi', 'odds': [1.47, 3.26, 3.89, 1.77, 1.47, 1.47, 1.77, 1.91, 2.05, 4.22], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-22', 'time': '15:00', 'code': '3400689', 'home': 'Persebaya', 'away': 'Persik Kediri', 'league': 'Endonezya 1. Lig', 'odds': [1.76, 2.91, 2.99, 1.6, 1.59, 1.48, 1.75, 2.27, 1.91, 3.52], 'ht': '0-1', 'ft': '0-2'},
        {'day': '2026-12-22', 'time': '15:00', 'code': '3400691', 'home': 'Persijap Jepara', 'away': 'Persija Jakarta', 'league': 'Endonezya 1. Lig', 'odds': [10.75, 5.87, 1.05, 2.0, 1.34, 1.86, 1.41, 9.09, 2.59, 1.33], 'ht': '0-2', 'ft': '1-4'},
        {'day': '2026-12-22', 'time': '16:00', 'code': '3468363', 'home': 'Esperance T.', 'away': 'ES Zarzis', 'league': 'Tunus 1. Lig', 'odds': [1.07, 4.78, 9.78, 1.68, 1.53, 2.14, 1.29, 1.44, 2.26, 9.0], 'ht': '2-0', 'ft': '3-0'},
        {'day': '2026-12-22', 'time': '17:00', 'code': '3400684', 'home': 'Goa', 'away': 'Mohun Bagan', 'league': 'Hindistan Süper Ligi', 'odds': [2.74, 2.99, 1.83, 1.72, 1.5, 1.41, 1.87, 3.24, 1.96, 2.33], 'ht': '2-0', 'ft': '2-1'},
        {'day': '2026-12-22', 'time': '18:00', 'code': '3400677', 'home': 'Asyut Petroleum', 'away': 'Enppi Club', 'league': 'Mısır Premier Lig', 'odds': [3.48, 2.7, 1.7, 1.32, 2.04, 1.81, 1.44, 4.22, 1.73, 2.31], 'ht': '0-0', 'ft': '1-2'},
        {'day': '2026-12-22', 'time': '18:00', 'code': '3400678', 'home': 'ABO Qair Semads', 'away': 'Wadi Degla', 'league': 'Mısır Premier Lig', 'odds': [3.3, 2.51, 1.83, 1.29, 2.14, 1.81, 1.44, 4.0, 1.7, 2.44], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-22', 'time': '21:00', 'code': '3400673', 'home': 'Ghazl El Mahallah', 'away': 'Al Mokawloon', 'league': 'Mısır Premier Lig', 'odds': [2.99, 2.14, 2.24, 1.15, 2.63, 1.98, 1.35, 3.72, 1.58, 2.91], 'ht': '0-0', 'ft': '1-1'},
        {'day': '2026-12-22', 'time': '21:00', 'code': '3400674', 'home': 'N. Bank Egypt', 'away': 'Alqana', 'league': 'Mısır Premier Lig', 'odds': [1.53, 3.03, 3.75, 1.46, 1.78, 1.7, 1.52, 2.09, 1.84, 4.37], 'ht': '1-0', 'ft': '2-2'},
        {'day': '2026-12-22', 'time': '21:00', 'code': '3392037', 'home': 'Porto B', 'away': 'Sporting Lisbon B', 'league': 'Portekiz 2. Lig', 'odds': [3.24, 3.13, 1.61, 1.75, 1.48, 1.43, 1.82, 3.7, 2.0, 2.1], 'ht': '0-0', 'ft': '1-2'},
        {'day': '2026-12-22', 'time': '21:45', 'code': '3392023', 'home': 'Braga', 'away': 'A. de Viseu', 'league': 'Portekiz Premier Lig', 'odds': [1.23, 4.2, 6.43, 1.88, 1.49, 1.72, 1.61, 1.65, 2.29, 6.25], 'ht': '1-0', 'ft': '3-2'},
        {'day': '2026-12-22', 'time': '22:00', 'code': '3326334', 'home': 'CR Belouizdad', 'away': 'JS Kabylie', 'league': 'Cezayir 1. Lig', 'odds': [1.49, 2.87, 4.36, 1.24, 2.24, 2.1, 1.29, 2.13, 1.71, 5.27], 'ht': '0-0', 'ft': '1-1'},
        {'day': '2026-12-22', 'time': '23:45', 'code': '3392022', 'home': 'Sporting CP', 'away': 'Estoril Praia', 'league': 'Portekiz Premier Lig', 'odds': [1.05, 6.82, 11.55, 2.76, 1.19, 1.69, 1.65, 1.34, 2.94, 8.92], 'ht': '0-1', 'ft': '3-1'},
        {'day': '2026-12-23', 'time': '11:30', 'code': '3400685', 'home': 'Madura Utd', 'away': 'Persita Tangerang', 'league': 'Endonezya 1. Lig', 'odds': [2.38, 2.89, 2.08, 1.71, 1.51, 1.4, 1.89, 2.89, 1.95, 2.58], 'ht': '0-1', 'ft': '1-1'},
        {'day': '2026-12-23', 'time': '15:00', 'code': '3400688', 'home': 'Persib Bandung', 'away': 'Bhayangkara', 'league': 'Endonezya 1. Lig', 'odds': [1.27, 3.83, 5.0, 1.98, 1.35, 1.45, 1.78, 1.65, 2.26, 4.98], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-23', 'time': '16:00', 'code': '3400701', 'home': 'Terengganu', 'away': 'Kuching FA', 'league': 'Malezya Süper Ligi', 'odds': [3.51, 3.23, 1.53, 1.77, 1.47, 1.44, 1.8, 3.93, 2.02, 2.01], 'ht': '0-1', 'ft': '3-2'},
        {'day': '2026-12-23', 'time': '16:00', 'code': '3468365', 'home': 'AS Marsa', 'away': 'Club Africain', 'league': 'Tunus 1. Lig', 'odds': [2.96, 2.3, 2.11, 1.13, 2.74, 2.13, 1.29, 3.9, 1.54, 2.92], 'ht': '0-0', 'ft': '0-1'},
        {'day': '2026-12-23', 'time': '18:00', 'code': '3400676', 'home': 'Al Masry', 'away': 'El Gouna', 'league': 'Mısır Premier Lig', 'odds': [1.33, 3.2, 5.41, 1.35, 1.96, 2.03, 1.33, 1.84, 1.85, 5.98], 'ht': '2-0', 'ft': '5-2'},
        {'day': '2026-12-23', 'time': '19:00', 'code': '3478518', 'home': 'RSB Berkane', 'away': 'Wydad Temara', 'league': 'Fas Premier Ligi', 'odds': [1.21, 3.49, 7.5, 1.45, 1.79, 2.09, 1.3, 1.62, 2.02, 7.41], 'ht': '1-1', 'ft': '1-1'},
        {'day': '2026-12-23', 'time': '21:00', 'code': '3478535', 'home': 'Mas Maghrib A Fes', 'away': 'Moghreb', 'league': 'Fas Premier Ligi', 'odds': [1.2, 3.49, 7.86, 1.35, 1.96, 2.33, 1.22, 1.65, 1.94, 8.02], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-23', 'time': '21:00', 'code': '3400675', 'home': 'Smouha SC', 'away': 'Pyramids', 'league': 'Mısır Premier Lig', 'odds': [5.19, 3.17, 1.35, 1.33, 2.01, 2.06, 1.31, 5.87, 1.82, 1.9], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-23', 'time': '21:00', 'code': '3400679', 'home': 'Zamalek', 'away': 'Talaea Gaish', 'league': 'Mısır Premier Lig', 'odds': [1.74, 2.59, 3.48, 1.3, 2.08, 1.81, 1.44, 2.34, 1.72, 4.18], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-23', 'time': '21:00', 'code': '3392031', 'home': 'Portimonense', 'away': 'Lusitania', 'league': 'Portekiz 2. Lig', 'odds': [1.97, 2.77, 2.63, 1.46, 1.78, 1.58, 1.63, 2.57, 1.8, 3.28], 'ht': '0-0', 'ft': '1-0'},
        {'day': '2026-12-23', 'time': '21:00', 'code': '3452279', 'home': 'Olympiakos', 'away': 'Aek', 'league': 'Yunanistan Süper Lig', 'odds': [1.59, 3.09, 3.39, 1.68, 1.53, 1.47, 1.76, 2.08, 1.97, 3.85], 'ht': '1-0', 'ft': '1-1'},
        {'day': '2026-12-23', 'time': '23:00', 'code': '3478552', 'home': 'AS Far Rabat', 'away': 'U. Sp. Amal Tiznit', 'league': 'Fas Premier Ligi', 'odds': [1.08, 4.34, 10.7, 1.56, 1.65, 2.32, 1.23, 1.45, 2.2, 9.73], 'ht': '1-0', 'ft': '2-0'},
        {'day': '2026-12-23', 'time': '23:15', 'code': '3392030', 'home': 'Tondela', 'away': 'Benfica B', 'league': 'Portekiz 2. Lig', 'odds': [1.71, 3.09, 2.97, 1.66, 1.54, 1.47, 1.77, 2.24, 1.94, 3.52], 'ht': '1-1', 'ft': '2-2'},
        {'day': '2026-12-24', 'time': '11:30', 'code': '3400690', 'home': 'Pusamania Borneo', 'away': 'Arema', 'league': 'Endonezya 1. Lig', 'odds': [1.28, 3.77, 5.04, 1.99, 1.35, 1.47, 1.77, 1.66, 2.24, 5.02], 'ht': '0-0', 'ft': '4-0'},
        {'day': '2026-12-24', 'time': '16:00', 'code': '3468370', 'home': 'Olympique B.', 'away': 'Club Sportif Sfaxien', 'league': 'Tunus 1. Lig', 'odds': [3.94, 2.66, 1.62, 1.21, 2.39, 2.11, 1.29, 4.9, 1.65, 2.3], 'ht': '1-1', 'ft': '2-3'},
        {'day': '2026-12-24', 'time': '18:00', 'code': '3402738', 'home': 'AL Ittihad', 'away': 'ZED', 'league': 'Mısır Premier Lig', 'odds': [2.87, 2.36, 2.11, 1.24, 2.26, 1.83, 1.43, 3.58, 1.65, 2.76], 'ht': '0-0', 'ft': '2-0'},
        {'day': '2026-12-24', 'time': '21:00', 'code': '3478519', 'home': 'R. Casablanca', 'away': 'Wydad', 'league': 'Fas Premier Ligi', 'odds': [1.72, 2.77, 3.3, 1.38, 1.91, 1.72, 1.5, 2.32, 1.77, 3.99], 'ht': '2-2', 'ft': '3-2'},
        {'day': '2026-12-24', 'time': '21:00', 'code': '3402736', 'home': 'Petrojet', 'away': 'Modern Sport Club', 'league': 'Mısır Premier Lig', 'odds': [2.6, 2.56, 2.12, 1.3, 2.08, 1.75, 1.47, 3.34, 1.69, 2.81], 'ht': '0-1', 'ft': '0-1'},
        {'day': '2026-12-24', 'time': '21:00', 'code': '3402737', 'home': 'Cer. Cleopatra', 'away': 'El Ahly (Mıs)', 'league': 'Mısır Premier Lig', 'odds': [4.18, 3.14, 1.45, 1.53, 1.68, 1.66, 1.55, 4.66, 1.93, 1.95], 'ht': '2-0', 'ft': '2-2'},
        {'day': '2026-12-25', 'time': '16:00', 'code': '3468356', 'home': 'CA Bizertin', 'away': 'A Sakiet Edayer', 'league': 'Tunus 1. Lig', 'odds': [2.2, 2.32, 2.77, 1.13, 2.75, 2.14, 1.29, 3.06, 1.53, 3.73], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-25', 'time': '16:00', 'code': '3468372', 'home': 'Stade Tunisien', 'away': 'Js Omrane', 'league': 'Tunus 1. Lig', 'odds': [1.26, 3.31, 6.53, 1.32, 2.05, 2.26, 1.24, 1.76, 1.86, 7.05], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-25', 'time': '19:00', 'code': '3478560', 'home': 'K. Marrakech', 'away': 'Fus Rabat', 'league': 'Fas Premier Ligi', 'odds': [2.3, 2.39, 2.53, 1.19, 2.44, 1.94, 1.36, 3.1, 1.59, 3.35], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-25', 'time': '20:00', 'code': '3458872', 'home': 'USM Alger', 'away': 'MC Alger', 'league': 'Cezayir 1. Lig', 'odds': [2.27, 2.44, 2.51, 1.29, 2.13, 1.75, 1.48, 2.94, 1.68, 3.2], 'ht': '1-0', 'ft': '2-0'},
        {'day': '2026-12-26', 'time': '11:30', 'code': '3407112', 'home': 'Bali Utd', 'away': 'Persebaya', 'league': 'Endonezya 1. Lig', 'odds': [1.41, 3.49, 3.98, 1.95, 1.36, 1.41, 1.87, 1.84, 2.14, 4.23], 'ht': '2-0', 'ft': '4-0'},
        {'day': '2026-12-26', 'time': '11:30', 'code': '3407114', 'home': 'Malut Utd', 'away': 'Dewa Utd', 'league': 'Endonezya 1. Lig', 'odds': [2.85, 3.1, 1.75, 1.96, 1.35, 1.31, 2.07, 3.23, 2.08, 2.19], 'ht': '0-1', 'ft': '0-5'},
        {'day': '2026-12-26', 'time': '11:40', 'code': '3407041', 'home': 'W. S. Wanderers', 'away': 'Newcastle Utd Jets', 'league': 'Avustralya A-Ligi', 'odds': [1.44, 4.06, 3.86, 2.93, 1.17, 1.23, 2.59, 1.82, 2.5, 3.95], 'ht': '2-1', 'ft': '4-2'},
        {'day': '2026-12-26', 'time': '15:00', 'code': '3407111', 'home': 'Persijap Jepara', 'away': 'PSM Makassar', 'league': 'Endonezya 1. Lig', 'odds': [3.21, 2.96, 1.67, 1.64, 1.57, 1.47, 1.75, 3.7, 1.94, 2.17], 'ht': '1-1', 'ft': '1-2'},
        {'day': '2026-12-26', 'time': '15:00', 'code': '3407115', 'home': 'Garuda Yaksa', 'away': 'Farmel', 'league': 'Endonezya 1. Lig', 'odds': [1.68, 3.1, 3.03, 1.77, 1.47, 1.41, 1.87, 2.17, 2.0, 3.49], 'ht': '0-0', 'ft': '0-1'},
        {'day': '2026-12-26', 'time': '15:30', 'code': '3407043', 'home': 'Club Brugge', 'away': 'Charleroi', 'league': 'Belçika Pro Lig', 'odds': [1.23, 4.69, 5.82, 2.71, 1.2, 1.37, 2.12, 1.59, 2.61, 5.38], 'ht': '1-0', 'ft': '2-2'},
        {'day': '2026-12-26', 'time': '15:30', 'code': '3407265', 'home': 'Bolton', 'away': 'Burnley', 'league': 'İngiltere Championship', 'odds': [1.97, 3.23, 2.59, 1.97, 1.44, 1.37, 2.13, 2.49, 2.1, 3.1], 'ht': '0-0', 'ft': '2-1'},
        {'day': '2026-12-26', 'time': '15:30', 'code': '3407268', 'home': 'Sheffield Utd', 'away': 'Middlesbrough', 'league': 'İngiltere Championship', 'odds': [2.81, 3.05, 1.93, 1.69, 1.65, 1.51, 1.85, 3.4, 1.97, 2.5], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-26', 'time': '15:30', 'code': '3407303', 'home': 'Aston Villa', 'away': 'Leeds Utd', 'league': 'İngiltere Premier Lig', 'odds': [1.93, 3.04, 2.83, 1.68, 1.65, 1.51, 1.85, 2.5, 1.97, 3.41], 'ht': '2-0', 'ft': '2-0'},
        {'day': '2026-12-26', 'time': '16:00', 'code': '3468353', 'home': 'Hammam Sousse', 'away': 'AS Marsa', 'league': 'Tunus 1. Lig', 'odds': [2.18, 2.46, 2.62, 1.2, 2.42, 1.96, 1.35, 2.98, 1.59, 3.5], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-26', 'time': '16:00', 'code': '3468361', 'home': 'US Ben Guerdane', 'away': 'Esperance T.', 'league': 'Tunus 1. Lig', 'odds': [4.26, 2.68, 1.57, 1.19, 2.44, 2.2, 1.26, 5.23, 1.65, 2.23], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-26', 'time': '18:00', 'code': '3407042', 'home': 'Kortrijk', 'away': 'Cercle Brugge', 'league': 'Belçika Pro Lig', 'odds': [2.16, 3.18, 2.36, 1.89, 1.49, 1.4, 2.06, 2.7, 2.06, 2.9], 'ht': '0-0', 'ft': '0-1'},
        {'day': '2026-12-26', 'time': '18:00', 'code': '3407266', 'home': 'Cardiff City', 'away': 'Millwall', 'league': 'İngiltere Championship', 'odds': [1.84, 3.39, 2.77, 2.38, 1.29, 1.26, 2.46, 2.27, 2.26, 3.15], 'ht': '0-1', 'ft': '0-1'},
        {'day': '2026-12-26', 'time': '18:00', 'code': '3407267', 'home': 'Blackburn R.', 'away': 'Birmingham', 'league': 'İngiltere Championship', 'odds': [2.97, 3.13, 1.84, 1.76, 1.58, 1.48, 1.9, 3.51, 2.02, 2.38], 'ht': '0-1', 'ft': '0-2'},
        {'day': '2026-12-26', 'time': '18:00', 'code': '3407270', 'home': 'QPR', 'away': 'Bristol City', 'league': 'İngiltere Championship', 'odds': [1.45, 3.58, 4.36, 1.86, 1.51, 1.54, 1.81, 1.91, 2.15, 4.66], 'ht': '0-0', 'ft': '1-1'},
        {'day': '2026-12-26', 'time': '18:00', 'code': '3407271', 'home': 'Lincoln City', 'away': 'W. Bromwich', 'league': 'İngiltere Championship', 'odds': [3.46, 2.98, 1.73, 1.48, 1.9, 1.72, 1.61, 4.14, 1.88, 2.35], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-26', 'time': '18:00', 'code': '3407272', 'home': 'Charlton', 'away': 'Southampton', 'league': 'İngiltere Championship', 'odds': [3.26, 3.27, 1.7, 1.88, 1.5, 1.44, 1.97, 3.72, 2.09, 2.2], 'ht': '1-1', 'ft': '2-1'},
        {'day': '2026-12-26', 'time': '18:00', 'code': '3407274', 'home': 'Preston', 'away': 'Derby County', 'league': 'İngiltere Championship', 'odds': [2.14, 2.95, 2.54, 1.6, 1.73, 1.55, 1.79, 2.75, 1.91, 3.17], 'ht': '0-0', 'ft': '1-1'},
        {'day': '2026-12-26', 'time': '18:00', 'code': '3407275', 'home': 'Portsmouth', 'away': 'Watford', 'league': 'İngiltere Championship', 'odds': [1.71, 3.04, 3.49, 1.53, 1.83, 1.69, 1.65, 2.3, 1.9, 4.14], 'ht': '3-1', 'ft': '4-4'},
        {'day': '2026-12-26', 'time': '18:00', 'code': '3407269', 'home': 'Stoke City', 'away': 'Wrexham', 'league': 'İngiltere Championship', 'odds': [1.96, 2.74, 3.07, 1.34, 2.2, 1.88, 1.5, 2.68, 1.75, 3.9], 'ht': '0-2', 'ft': '1-2'},
        {'day': '2026-12-26', 'time': '18:00', 'code': '3407273', 'home': 'West Ham', 'away': 'Norwich City', 'league': 'İngiltere Championship', 'odds': [1.52, 3.56, 3.83, 2.04, 1.41, 1.42, 2.01, 1.97, 2.2, 4.15], 'ht': '1-1', 'ft': '1-1'},
        {'day': '2026-12-26', 'time': '18:00', 'code': '3407276', 'home': 'Wolverhampton', 'away': 'Swansea City', 'league': 'İngiltere Championship', 'odds': [1.35, 3.85, 4.97, 1.93, 1.47, 1.56, 1.78, 1.79, 2.23, 5.12], 'ht': '1-0', 'ft': '2-2'},
        {'day': '2026-12-26', 'time': '18:00', 'code': '3407301', 'home': 'Ipswich Town', 'away': 'Brentford', 'league': 'İngiltere Premier Lig', 'odds': [4.06, 3.65, 1.47, 2.03, 1.41, 1.45, 1.96, 4.36, 2.21, 1.92], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-26', 'time': '18:00', 'code': '3407302', 'home': 'Everton', 'away': 'Sunderland', 'league': 'İngiltere Premier Lig', 'odds': [1.63, 3.05, 3.83, 1.51, 1.86, 1.73, 1.6, 2.21, 1.91, 4.45], 'ht': '0-1', 'ft': '0-2'},
        {'day': '2026-12-26', 'time': '18:00', 'code': '3407305', 'home': 'Fulham', 'away': 'Brighton', 'league': 'İngiltere Premier Lig', 'odds': [3.42, 3.2, 1.68, 1.78, 1.57, 1.5, 1.87, 3.9, 2.05, 2.2], 'ht': '0-1', 'ft': '0-4'},
        {'day': '2026-12-26', 'time': '18:00', 'code': '3407306', 'home': 'Tottenham', 'away': 'Bournemouth', 'league': 'İngiltere Premier Lig', 'odds': [1.98, 3.1, 2.67, 1.84, 1.53, 1.42, 2.01, 2.51, 2.04, 3.19], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-26', 'time': '18:00', 'code': '3407164', 'home': 'Falkirk', 'away': 'Dundee Utd', 'league': 'İskoçya Premiership', 'odds': [2.32, 3.22, 2.18, 2.13, 1.37, 1.3, 2.29, 2.79, 2.16, 2.64], 'ht': '0-1', 'ft': '0-1'},
        {'day': '2026-12-26', 'time': '18:00', 'code': '3407167', 'home': 'St. Johnstone', 'away': 'Aberdeen', 'league': 'İskoçya Premiership', 'odds': [2.09, 3.13, 2.47, 1.86, 1.51, 1.41, 2.03, 2.63, 2.05, 3.01], 'ht': '2-1', 'ft': '2-3'},
        {'day': '2026-12-26', 'time': '18:00', 'code': '3407168', 'home': 'Dundee', 'away': 'St. Mirren', 'league': 'İskoçya Premiership', 'odds': [2.25, 3.08, 2.32, 1.76, 1.59, 1.46, 1.94, 2.82, 2.0, 2.9], 'ht': '1-1', 'ft': '3-2'},
        {'day': '2026-12-26', 'time': '19:00', 'code': '3478556', 'home': 'UTS U. Touarga', 'away': 'CR Khemis Zemamra', 'league': 'Fas Premier Ligi', 'odds': [1.96, 2.57, 2.87, 1.26, 2.2, 1.85, 1.41, 2.68, 1.65, 3.7], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-26', 'time': '19:15', 'code': '3407148', 'home': 'AS Avellino 1912', 'away': 'Juve Stabia', 'league': 'İtalya Serie B', 'odds': [1.66, 3.13, 3.56, 1.77, 1.58, 1.5, 1.87, 2.16, 2.05, 3.99], 'ht': '3-0', 'ft': '6-0'},
        {'day': '2026-12-26', 'time': '20:00', 'code': '3458854', 'home': 'CR Belouizdad', 'away': 'Olympique Akbou', 'league': 'Cezayir 1. Lig', 'odds': [1.23, 3.4, 6.9, 1.36, 1.94, 2.2, 1.26, 1.7, 1.92, 7.2], 'ht': '0-0', 'ft': '2-1'},
        {'day': '2026-12-26', 'time': '20:15', 'code': '3407045', 'home': 'O. H. Leuven', 'away': 'Westerlo', 'league': 'Belçika Pro Lig', 'odds': [1.73, 3.37, 3.05, 2.11, 1.38, 1.35, 2.19, 2.2, 2.18, 3.46], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-26', 'time': '20:30', 'code': '3407307', 'home': 'Hull City', 'away': 'Liverpool', 'league': 'İngiltere Premier Lig', 'odds': [4.78, 3.98, 1.35, 2.11, 1.37, 1.47, 1.91, 4.88, 2.3, 1.78], 'ht': '0-1', 'ft': '1-1'},
        {'day': '2026-12-26', 'time': '20:45', 'code': '3407166', 'home': 'Kilmarnock', 'away': 'Rangers', 'league': 'İskoçya Premiership', 'odds': [7.43, 5.28, 1.14, 2.5, 1.24, 1.53, 1.82, 6.56, 2.63, 1.49], 'ht': '0-2', 'ft': '1-4'},
        {'day': '2026-12-26', 'time': '21:00', 'code': '3478533', 'home': 'Moghreb', 'away': 'AS Far Rabat', 'league': 'Fas Premier Ligi', 'odds': [7.32, 4.0, 1.16, 1.56, 1.65, 2.01, 1.34, 7.27, 2.09, 1.58], 'ht': '0-1', 'ft': '0-2'},
        {'day': '2026-12-26', 'time': '22:45', 'code': '3407044', 'home': 'RAAL La Louviere', 'away': 'SK Beveren', 'league': 'Belçika Pro Lig', 'odds': [2.43, 3.05, 2.16, 1.73, 1.6, 1.47, 1.92, 3.01, 1.98, 2.74], 'ht': '0-0', 'ft': '0-1'},
        {'day': '2026-12-26', 'time': '22:45', 'code': '3407046', 'home': 'Standard Liege', 'away': 'U. S. Gilloise', 'league': 'Belçika Pro Lig', 'odds': [5.15, 3.96, 1.33, 1.97, 1.44, 1.56, 1.78, 5.23, 2.26, 1.76], 'ht': '0-0', 'ft': '0-3'},
        {'day': '2026-12-26', 'time': '23:00', 'code': '3478528', 'home': 'CODM Meknes', 'away': 'Mas Maghrib A Fes', 'league': 'Fas Premier Ligi', 'odds': [2.71, 2.48, 2.1, 1.22, 2.36, 1.93, 1.37, 3.57, 1.61, 2.88], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-26', 'time': '23:00', 'code': '3407304', 'home': 'Newcastle Utd', 'away': 'Man. City', 'league': 'İngiltere Premier Lig', 'odds': [3.31, 3.51, 1.63, 2.22, 1.33, 1.33, 2.23, 3.65, 2.24, 2.08], 'ht': '1-2', 'ft': '1-2'},
        {'day': '2026-12-27', 'time': '10:00', 'code': '3409853', 'home': 'Melbourne City', 'away': 'Auckland', 'league': 'Avustralya A-Ligi', 'odds': [1.75, 3.14, 3.22, 1.74, 1.59, 1.51, 1.86, 2.28, 2.02, 3.74], 'ht': '1-0', 'ft': '3-0'},
        {'day': '2026-12-27', 'time': '11:30', 'code': '3409881', 'home': 'Bhayangkara', 'away': 'Persik Kediri', 'league': 'Endonezya 1. Lig', 'odds': [1.75, 3.06, 2.86, 1.72, 1.5, 1.42, 1.84, 2.26, 1.96, 3.37], 'ht': '1-0', 'ft': '2-0'},
        {'day': '2026-12-27', 'time': '12:00', 'code': '3409854', 'home': 'Adelaide Utd', 'away': 'C. C. Mariners', 'league': 'Avustralya A-Ligi', 'odds': [1.53, 3.75, 3.6, 2.45, 1.26, 1.29, 2.34, 1.95, 2.34, 3.85], 'ht': '1-0', 'ft': '3-0'},
        {'day': '2026-12-27', 'time': '14:00', 'code': '3409927', 'home': 'Chaves', 'away': 'Torreense', 'league': 'Portekiz 2. Lig', 'odds': [2.09, 2.8, 2.42, 1.51, 1.72, 1.53, 1.68, 2.69, 1.83, 3.04], 'ht': '0-1', 'ft': '0-2'},
        {'day': '2026-12-27', 'time': '14:30', 'code': '3409895', 'home': 'Modena', 'away': 'US Palermo', 'league': 'İtalya Serie B', 'odds': [1.97, 2.92, 2.85, 1.72, 1.61, 1.47, 1.93, 2.49, 2.0, 3.34], 'ht': '0-1', 'ft': '1-1'},
        {'day': '2026-12-27', 'time': '15:00', 'code': '3409880', 'home': 'Persib Bandung', 'away': 'Psim Yogyakarta', 'league': 'Endonezya 1. Lig', 'odds': [1.19, 4.18, 5.93, 2.01, 1.34, 1.53, 1.68, 1.56, 2.32, 5.69], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-27', 'time': '15:00', 'code': '3409929', 'home': 'Hearts', 'away': 'Hibernian', 'league': 'İskoçya Premiership', 'odds': [1.37, 3.92, 4.58, 2.04, 1.41, 1.49, 1.89, 1.83, 2.26, 4.78], 'ht': '0-0', 'ft': '1-0'},
        {'day': '2026-12-27', 'time': '15:30', 'code': '3409860', 'home': 'Anderlecht', 'away': 'St. Truidense', 'league': 'Belçika Pro Lig', 'odds': [1.64, 3.49, 3.28, 2.17, 1.35, 1.34, 2.2, 2.1, 2.21, 3.65], 'ht': '2-1', 'ft': '2-2'},
        {'day': '2026-12-27', 'time': '16:00', 'code': '3468352', 'home': 'Club Africain', 'away': 'CS Hammam', 'league': 'Tunus 1. Lig', 'odds': [1.12, 3.99, 9.52, 1.35, 1.97, 2.67, 1.15, 1.57, 1.96, 9.69], 'ht': '2-0', 'ft': '2-1'},
        {'day': '2026-12-27', 'time': '16:00', 'code': '3468357', 'home': 'US Monastir', 'away': 'Olympique B.', 'league': 'Tunus 1. Lig', 'odds': [1.28, 3.29, 6.12, 1.33, 2.02, 2.19, 1.27, 1.78, 1.86, 6.68], 'ht': '0-0', 'ft': '2-1'},
        {'day': '2026-12-27', 'time': '16:00', 'code': '3468358', 'home': 'Club Sportif Sfaxien', 'away': 'ES Metlaoui', 'league': 'Tunus 1. Lig', 'odds': [1.14, 3.85, 9.05, 1.39, 1.9, 2.47, 1.18, 1.57, 2.0, 9.05], 'ht': '0-1', 'ft': '1-1'},
        {'day': '2026-12-27', 'time': '16:00', 'code': '3468366', 'home': 'ES Zarzis', 'away': 'Etoile Sahel', 'league': 'Tunus 1. Lig', 'odds': [2.23, 2.48, 2.52, 1.21, 2.39, 1.95, 1.36, 3.05, 1.6, 3.39], 'ht': '0-1', 'ft': '1-1'},
        {'day': '2026-12-27', 'time': '17:00', 'code': '3409921', 'home': 'Avs Futebol Sad', 'away': 'Porto B', 'league': 'Portekiz 2. Lig', 'odds': [1.96, 2.95, 2.51, 1.73, 1.49, 1.39, 1.9, 2.46, 1.96, 3.02], 'ht': '1-1', 'ft': '2-3'},
        {'day': '2026-12-27', 'time': '17:00', 'code': '3409995', 'home': 'Coventry', 'away': 'Chelsea', 'league': 'İngiltere Premier Lig', 'odds': [4.15, 3.83, 1.43, 2.2, 1.34, 1.4, 2.06, 4.36, 2.29, 1.87], 'ht': '0-1', 'ft': '1-3'},
        {'day': '2026-12-27', 'time': '17:00', 'code': '3409899', 'home': 'Cremonese', 'away': 'Ascoli', 'league': 'İtalya Serie B', 'odds': [1.82, 3.1, 3.06, 1.82, 1.53, 1.44, 1.97, 2.32, 2.06, 3.53], 'ht': '0-0', 'ft': '1-1'},
        {'day': '2026-12-27', 'time': '17:00', 'code': '3409894', 'home': 'V. Entella', 'away': 'Benevento', 'league': 'İtalya Serie B', 'odds': [3.1, 2.85, 1.9, 1.48, 1.9, 1.67, 1.65, 3.76, 1.86, 2.51], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-27', 'time': '17:00', 'code': '3409897', 'home': 'Catanzaro', 'away': 'Empoli', 'league': 'İtalya Serie B', 'odds': [1.61, 3.24, 3.69, 1.87, 1.5, 1.46, 1.94, 2.08, 2.12, 4.06], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-27', 'time': '17:00', 'code': '3409898', 'home': 'Mantova 1911', 'away': 'Padova', 'league': 'İtalya Serie B', 'odds': [1.32, 3.95, 5.23, 1.96, 1.45, 1.58, 1.77, 1.76, 2.26, 5.3], 'ht': '0-0', 'ft': '1-0'},
        {'day': '2026-12-27', 'time': '17:00', 'code': '3409900', 'home': 'SS Arezzo', 'away': 'LR Vicenza V.', 'league': 'İtalya Serie B', 'odds': [1.96, 2.8, 2.98, 1.46, 1.95, 1.7, 1.63, 2.61, 1.84, 3.68], 'ht': '1-1', 'ft': '1-1'},
        {'day': '2026-12-27', 'time': '17:00', 'code': '3409901', 'home': 'Sudtirol', 'away': 'Carrarese C. 1908', 'league': 'İtalya Serie B', 'odds': [2.48, 2.61, 2.41, 1.44, 1.97, 1.66, 1.67, 3.1, 1.83, 3.03], 'ht': '0-2', 'ft': '0-3'},
        {'day': '2026-12-27', 'time': '18:00', 'code': '3409859', 'home': 'KRC Genk', 'away': 'Lommel SK', 'league': 'Belçika Pro Lig', 'odds': [1.19, 4.88, 6.43, 2.52, 1.24, 1.46, 1.94, 1.55, 2.58, 5.88], 'ht': '0-0', 'ft': '0-1'},
        {'day': '2026-12-27', 'time': '18:00', 'code': '3409870', 'home': 'Enppi Club', 'away': 'N. Bank Egypt', 'league': 'Mısır Premier Lig', 'odds': [3.13, 2.59, 1.84, 1.3, 2.08, 1.79, 1.45, 3.87, 1.71, 2.48], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-27', 'time': '18:30', 'code': '3409913', 'home': 'Santa Clara', 'away': 'Estrela', 'league': 'Portekiz Premier Lig', 'odds': [1.77, 3.0, 3.33, 1.57, 1.77, 1.62, 1.71, 2.34, 1.93, 3.93], 'ht': '1-0', 'ft': '4-0'},
        {'day': '2026-12-27', 'time': '19:00', 'code': '3478543', 'home': 'U. Sp. Amal Tiznit', 'away': 'R. Casablanca', 'league': 'Fas Premier Ligi', 'odds': [4.81, 3.0, 1.41, 1.35, 1.96, 1.93, 1.37, 5.39, 1.83, 1.94], 'ht': '1-1', 'ft': '2-1'},
        {'day': '2026-12-27', 'time': '19:15', 'code': '3409902', 'home': 'AC Cesena', 'away': 'AC Pisa', 'league': 'İtalya Serie B', 'odds': [2.9, 3.03, 1.9, 1.78, 1.56, 1.45, 1.96, 3.4, 2.03, 2.42], 'ht': '1-0', 'ft': '2-0'},
        {'day': '2026-12-27', 'time': '19:30', 'code': '3409993', 'home': 'Man. Utd', 'away': 'Nottingham F.', 'league': 'İngiltere Premier Lig', 'odds': [1.79, 3.22, 3.0, 1.99, 1.43, 1.37, 2.12, 2.27, 2.13, 3.43], 'ht': '0-0', 'ft': '2-0'},
        {'day': '2026-12-27', 'time': '20:30', 'code': '3409858', 'home': 'KAA Gent', 'away': 'Antwerp', 'league': 'Belçika Pro Lig', 'odds': [1.49, 3.45, 4.16, 1.76, 1.59, 1.59, 1.76, 1.99, 2.08, 4.56], 'ht': '1-0', 'ft': '3-0'},
        {'day': '2026-12-27', 'time': '21:00', 'code': '3478515', 'home': 'Wydad Temara', 'away': 'I. Tanger', 'league': 'Fas Premier Ligi', 'odds': [2.18, 2.57, 2.5, 1.28, 2.14, 1.79, 1.45, 2.92, 1.66, 3.28], 'ht': '0-0', 'ft': '1-1'},
        {'day': '2026-12-27', 'time': '21:00', 'code': '3478549', 'home': 'Wydad', 'away': 'Hassania A.', 'league': 'Fas Premier Ligi', 'odds': [1.45, 2.96, 4.52, 1.45, 1.79, 1.74, 1.48, 1.93, 1.9, 4.94], 'ht': '0-2', 'ft': '2-2'},
        {'day': '2026-12-27', 'time': '21:00', 'code': '3411891', 'home': 'Pyramids', 'away': 'Zamalek', 'league': 'Mısır Premier Lig', 'odds': [1.52, 2.88, 4.16, 1.42, 1.84, 1.74, 1.48, 2.02, 1.85, 4.68], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-27', 'time': '21:00', 'code': '3409926', 'home': 'Felgueiras 1932', 'away': 'Academica', 'league': 'Portekiz 2. Lig', 'odds': [1.87, 2.8, 2.8, 1.46, 1.78, 1.6, 1.6, 2.48, 1.8, 3.46], 'ht': '1-1', 'ft': '2-1'},
        {'day': '2026-12-27', 'time': '21:15', 'code': '3409857', 'home': 'Mechelen', 'away': 'Zulte Waregem', 'league': 'Belçika Pro Lig', 'odds': [2.52, 3.06, 2.09, 1.8, 1.54, 1.43, 1.99, 3.06, 2.02, 2.63], 'ht': '0-0', 'ft': '2-1'},
        {'day': '2026-12-27', 'time': '21:30', 'code': '3409896', 'home': 'Sampdoria', 'away': 'Hellas Verona', 'league': 'İtalya Serie B', 'odds': [2.5, 2.81, 2.24, 1.53, 1.83, 1.59, 1.74, 3.14, 1.88, 2.86], 'ht': '1-0', 'ft': '2-3'},
        {'day': '2026-12-27', 'time': '22:00', 'code': '3409994', 'home': 'Crystal Palace', 'away': 'Arsenal', 'league': 'İngiltere Premier Lig', 'odds': [5.82, 4.35, 1.25, 2.09, 1.38, 1.57, 1.78, 5.69, 2.36, 1.66], 'ht': '0-0', 'ft': '1-1'},
        {'day': '2026-12-27', 'time': '23:00', 'code': '3478522', 'home': 'Hassan Jdidi', 'away': 'RSB Berkane', 'league': 'Fas Premier Ligi', 'odds': [4.34, 2.94, 1.47, 1.39, 1.9, 1.83, 1.43, 4.92, 1.83, 2.01], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-27', 'time': '23:30', 'code': '3409923', 'home': 'S. Farense', 'away': 'Portimonense', 'league': 'Portekiz 2. Lig', 'odds': [1.92, 2.66, 2.86, 1.41, 1.86, 1.63, 1.58, 2.51, 1.78, 3.48], 'ht': '0-1', 'ft': '1-1'},
        {'day': '2026-12-28', 'time': '11:00', 'code': '3411873', 'home': 'Sydney', 'away': 'Macarthur', 'league': 'Avustralya A-Ligi', 'odds': [1.65, 3.31, 3.4, 1.84, 1.52, 1.47, 1.92, 2.16, 2.08, 3.88], 'ht': '0-1', 'ft': '1-1'},
        {'day': '2026-12-28', 'time': '11:30', 'code': '3409882', 'home': 'Arema', 'away': 'Persita Tangerang', 'league': 'Endonezya 1. Lig', 'odds': [2.56, 3.17, 1.84, 1.96, 1.35, 1.28, 2.16, 2.98, 2.1, 2.29], 'ht': '0-0', 'ft': '1-0'},
        {'day': '2026-12-28', 'time': '15:00', 'code': '3409883', 'home': 'Pusamania Borneo', 'away': 'Madura Utd', 'league': 'Endonezya 1. Lig', 'odds': [1.36, 3.46, 4.4, 1.86, 1.41, 1.47, 1.77, 1.78, 2.14, 4.58], 'ht': '2-0', 'ft': '2-0'},
        {'day': '2026-12-28', 'time': '18:00', 'code': '3411893', 'home': 'Al Mokawloon', 'away': 'ABO Qair Semads', 'league': 'Mısır Premier Lig', 'odds': [1.72, 2.33, 4.25, 1.21, 2.38, 1.99, 1.34, 2.26, 1.67, 4.85], 'ht': '0-0', 'ft': '1-0'},
        {'day': '2026-12-28', 'time': '18:00', 'code': '3409869', 'home': 'El Gouna', 'away': 'Ghazl El Mahallah', 'league': 'Mısır Premier Lig', 'odds': [2.38, 2.28, 2.56, 1.18, 2.48, 1.93, 1.37, 3.13, 1.59, 3.33], 'ht': '0-1', 'ft': '0-1'},
        {'day': '2026-12-28', 'time': '21:00', 'code': '3414321', 'home': 'El Ahly (Mıs)', 'away': 'AL Ittihad', 'league': 'Mısır Premier Lig', 'odds': [1.17, 3.79, 7.57, 1.57, 1.64, 1.97, 1.35, 1.57, 2.12, 7.31], 'ht': '1-0', 'ft': '3-0'},
        {'day': '2026-12-28', 'time': '21:00', 'code': '3414322', 'home': 'Alqana', 'away': 'Petrojet', 'league': 'Mısır Premier Lig', 'odds': [2.27, 2.56, 2.4, 1.36, 1.95, 1.65, 1.56, 2.91, 1.74, 3.04], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-28', 'time': '21:00', 'code': '3409911', 'home': 'Maritimo', 'away': 'Braga', 'league': 'Portekiz Premier Lig', 'odds': [4.52, 3.34, 1.47, 1.65, 1.67, 1.67, 1.66, 4.9, 2.05, 1.96], 'ht': '0-0', 'ft': '0-2'},
        {'day': '2026-12-28', 'time': '21:45', 'code': '3409916', 'home': 'Gil Vicente', 'away': 'Arouca', 'league': 'Portekiz Premier Lig', 'odds': [1.86, 2.93, 3.1, 1.52, 1.84, 1.65, 1.67, 2.48, 1.88, 3.76], 'ht': '1-1', 'ft': '1-1'},
        {'day': '2026-12-29', 'time': '11:45', 'code': '3414317', 'home': 'Melbourne V.', 'away': 'Wellington P.', 'league': 'Avustralya A-Ligi', 'odds': [2.06, 3.1, 2.55, 1.78, 1.57, 1.45, 1.96, 2.62, 2.01, 3.11], 'ht': '0-2', 'ft': '1-2'},
        {'day': '2026-12-29', 'time': '18:00', 'code': '3414319', 'home': 'Wadi Degla', 'away': 'Asyut Petroleum', 'league': 'Mısır Premier Lig', 'odds': [1.38, 3.05, 5.14, 1.35, 1.98, 1.99, 1.34, 1.9, 1.84, 5.71], 'ht': '1-1', 'ft': '1-1'},
        {'day': '2026-12-29', 'time': '18:00', 'code': '3414320', 'home': 'Talaea Gaish', 'away': 'Cer. Cleopatra', 'league': 'Mısır Premier Lig', 'odds': [3.07, 2.58, 1.87, 1.24, 2.24, 1.9, 1.39, 3.92, 1.65, 2.58], 'ht': '0-0', 'ft': '1-1'},
        {'day': '2026-12-29', 'time': '19:45', 'code': '3458898', 'home': 'Temouchent', 'away': 'USM Alger', 'league': 'Cezayir 1. Lig', 'odds': [3.64, 2.62, 1.69, 1.23, 2.27, 1.97, 1.35, 4.5, 1.66, 2.35], 'ht': '0-0', 'ft': '2-0'},
        {'day': '2026-12-29', 'time': '21:00', 'code': '3409868', 'home': 'Modern Sport Club', 'away': 'Al Masry', 'league': 'Mısır Premier Lig', 'odds': [2.84, 2.53, 2.0, 1.26, 2.19, 1.83, 1.42, 3.63, 1.66, 2.7], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-29', 'time': '21:00', 'code': '3411892', 'home': 'ZED', 'away': 'Smouha SC', 'league': 'Mısır Premier Lig', 'odds': [2.07, 2.32, 2.99, 1.15, 2.65, 2.08, 1.3, 2.85, 1.56, 3.92], 'ht': '0-0', 'ft': '1-0'},
        {'day': '2026-12-29', 'time': '21:00', 'code': '3409919', 'home': 'Penafiel', 'away': 'Amarante', 'league': 'Portekiz 2. Lig', 'odds': [1.9, 2.8, 2.75, 1.52, 1.7, 1.53, 1.68, 2.46, 1.84, 3.34], 'ht': '1-1', 'ft': '1-1'},
        {'day': '2026-12-29', 'time': '21:00', 'code': '3414403', 'home': 'Wrexham', 'away': 'Blackburn R.', 'league': 'İngiltere Championship', 'odds': [1.56, 3.19, 4.05, 1.57, 1.77, 1.7, 1.63, 2.11, 1.96, 4.6], 'ht': '0-0', 'ft': '0-1'},
        {'day': '2026-12-29', 'time': '21:45', 'code': '3409917', 'home': 'Casa Pia', 'away': 'Famalicao', 'league': 'Portekiz Premier Lig', 'odds': [2.69, 2.94, 2.05, 1.53, 1.82, 1.62, 1.72, 3.37, 1.88, 2.69], 'ht': '1-1', 'ft': '2-2'},
        {'day': '2026-12-29', 'time': '22:00', 'code': '3458899', 'home': 'MC Alger', 'away': 'JS Saoura', 'league': 'Cezayir 1. Lig', 'odds': [1.17, 3.58, 8.38, 1.34, 2.0, 2.46, 1.19, 1.63, 1.94, 8.55], 'ht': '0-1', 'ft': '3-3'},
        {'day': '2026-12-29', 'time': '22:30', 'code': '3414426', 'home': 'Tottenham', 'away': 'Brighton', 'league': 'İngiltere Premier Lig', 'odds': [2.47, 2.98, 2.17, 1.75, 1.59, 1.45, 1.96, 3.01, 2.0, 2.71], 'ht': '1-1', 'ft': '1-1'},
        {'day': '2026-12-29', 'time': '22:30', 'code': '3414427', 'home': 'Hull City', 'away': 'Leeds Utd', 'league': 'İngiltere Premier Lig', 'odds': [3.85, 3.08, 1.62, 1.53, 1.83, 1.72, 1.62, 4.45, 1.92, 2.2], 'ht': '0-3', 'ft': '0-5'},
        {'day': '2026-12-29', 'time': '22:45', 'code': '3414398', 'home': 'Swansea City', 'away': 'QPR', 'league': 'İngiltere Championship', 'odds': [1.98, 3.2, 2.62, 1.89, 1.49, 1.41, 2.04, 2.51, 2.06, 3.15], 'ht': '1-1', 'ft': '2-2'},
        {'day': '2026-12-29', 'time': '22:45', 'code': '3414399', 'home': 'Norwich City', 'away': 'Charlton', 'league': 'İngiltere Championship', 'odds': [1.32, 3.98, 5.15, 2.12, 1.37, 1.49, 1.89, 1.73, 2.33, 5.12], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-29', 'time': '22:45', 'code': '3414401', 'home': 'Bristol City', 'away': 'Stoke City', 'league': 'İngiltere Championship', 'odds': [2.68, 2.94, 2.05, 1.53, 1.82, 1.62, 1.71, 3.37, 1.88, 2.69], 'ht': '0-0', 'ft': '0-3'},
        {'day': '2026-12-29', 'time': '22:45', 'code': '3414402', 'home': 'Millwall', 'away': 'Portsmouth', 'league': 'İngiltere Championship', 'odds': [1.83, 2.98, 3.15, 1.53, 1.82, 1.65, 1.68, 2.44, 1.9, 3.81], 'ht': '1-1', 'ft': '4-2'},
        {'day': '2026-12-29', 'time': '22:45', 'code': '3414404', 'home': 'Burnley', 'away': 'Lincoln City', 'league': 'İngiltere Championship', 'odds': [1.99, 3.04, 2.71, 1.67, 1.65, 1.52, 1.84, 2.57, 1.96, 3.31], 'ht': '0-0', 'ft': '1-0'},
        {'day': '2026-12-29', 'time': '22:45', 'code': '3414406', 'home': 'Middlesbrough', 'away': 'Bolton', 'league': 'İngiltere Championship', 'odds': [1.21, 4.73, 6.22, 2.45, 1.26, 1.47, 1.93, 1.58, 2.55, 5.76], 'ht': '1-1', 'ft': '3-2'},
        {'day': '2026-12-29', 'time': '22:45', 'code': '3414407', 'home': 'Derby County', 'away': 'Sheffield Utd', 'league': 'İngiltere Championship', 'odds': [2.82, 2.97, 1.96, 1.59, 1.74, 1.57, 1.77, 3.45, 1.92, 2.56], 'ht': '2-0', 'ft': '2-2'},
        {'day': '2026-12-29', 'time': '22:45', 'code': '3414408', 'home': 'W. Bromwich', 'away': 'Preston', 'league': 'İngiltere Championship', 'odds': [1.19, 4.47, 7.23, 1.79, 1.55, 1.88, 1.5, 1.62, 2.27, 6.99], 'ht': '0-4', 'ft': '0-6'},
        {'day': '2026-12-29', 'time': '22:45', 'code': '3414409', 'home': 'Watford', 'away': 'Wolverhampton', 'league': 'İngiltere Championship', 'odds': [5.35, 3.95, 1.31, 1.89, 1.49, 1.62, 1.71, 5.45, 2.23, 1.76], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-29', 'time': '23:00', 'code': '3414405', 'home': 'Birmingham', 'away': 'Cardiff City', 'league': 'İngiltere Championship', 'odds': [1.62, 3.54, 3.3, 2.44, 1.26, 1.27, 2.42, 2.04, 2.32, 3.58], 'ht': '1-2', 'ft': '3-4'},
        {'day': '2026-12-29', 'time': '23:15', 'code': '3414400', 'home': 'Southampton', 'away': 'West Ham', 'league': 'İngiltere Championship', 'odds': [2.3, 3.28, 2.17, 2.11, 1.37, 1.32, 2.26, 2.79, 2.15, 2.66], 'ht': '0-0', 'ft': '0-3'},
        {'day': '2026-12-29', 'time': '23:15', 'code': '3414425', 'home': 'Everton', 'away': 'Man. City', 'league': 'İngiltere Premier Lig', 'odds': [4.3, 3.7, 1.43, 2.01, 1.42, 1.47, 1.91, 4.54, 2.22, 1.89], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-29', 'time': '23:45', 'code': '3409915', 'home': 'Benfica', 'away': 'Sporting CP', 'league': 'Portekiz Premier Lig', 'odds': [1.47, 3.7, 3.92, 2.2, 1.34, 1.37, 2.11, 1.91, 2.28, 4.17], 'ht': '2-1', 'ft': '3-1'},
        {'day': '2026-12-30', 'time': '11:40', 'code': '3416288', 'home': 'Brisbane Roar', 'away': 'Perth Glory', 'league': 'Avustralya A-Ligi', 'odds': [1.69, 3.28, 3.28, 1.84, 1.53, 1.47, 1.92, 2.21, 2.07, 3.77], 'ht': '1-2', 'ft': '1-3'},
        {'day': '2026-12-30', 'time': '15:15', 'code': '3416308', 'home': 'Kuching FA', 'away': 'Penang FA', 'league': 'Malezya Süper Ligi', 'odds': [1.05, 5.07, 10.75, 2.01, 1.33, 1.87, 1.41, 1.35, 2.53, 8.96], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-30', 'time': '19:00', 'code': '3478563', 'home': 'Wydad Temara', 'away': 'R. Casablanca', 'league': 'Fas Premier Ligi', 'odds': [3.17, 2.69, 1.78, 1.34, 2.01, 1.77, 1.47, 3.91, 1.73, 2.42], 'ht': '1-0', 'ft': '1-1'},
        {'day': '2026-12-30', 'time': '21:00', 'code': '3478562', 'home': 'Wydad', 'away': 'AS Far Rabat', 'league': 'Fas Premier Ligi', 'odds': [2.57, 2.6, 2.11, 1.35, 1.98, 1.69, 1.53, 3.27, 1.72, 2.77], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-30', 'time': '21:00', 'code': '3409920', 'home': 'CD Feirense', 'away': 'Tondela', 'league': 'Portekiz 2. Lig', 'odds': [3.66, 2.88, 1.59, 1.41, 1.86, 1.72, 1.49, 4.31, 1.81, 2.16], 'ht': '2-2', 'ft': '2-3'},
        {'day': '2026-12-30', 'time': '21:00', 'code': '3409924', 'home': 'Benfica B', 'away': 'Sporting Lisbon B', 'league': 'Portekiz 2. Lig', 'odds': [2.03, 2.92, 2.42, 1.71, 1.51, 1.4, 1.88, 2.55, 1.95, 2.93], 'ht': '0-1', 'ft': '0-2'},
        {'day': '2026-12-30', 'time': '22:00', 'code': '3458904', 'home': 'CR Belouizdad', 'away': 'CS Constantine', 'league': 'Cezayir 1. Lig', 'odds': [1.27, 3.32, 6.32, 1.41, 1.85, 2.02, 1.33, 1.72, 1.94, 6.57], 'ht': '0-0', 'ft': '1-1'},
        {'day': '2026-12-30', 'time': '22:30', 'code': '3416406', 'home': 'Coventry', 'away': 'Brentford', 'league': 'İngiltere Premier Lig', 'odds': [3.52, 3.48, 1.59, 2.05, 1.4, 1.4, 2.07, 3.89, 2.19, 2.06], 'ht': '1-2', 'ft': '1-3'},
        {'day': '2026-12-30', 'time': '22:30', 'code': '3416407', 'home': 'Newcastle Utd', 'away': 'Nottingham F.', 'league': 'İngiltere Premier Lig', 'odds': [1.87, 3.09, 2.93, 1.73, 1.6, 1.48, 1.9, 2.41, 2.01, 3.48], 'ht': '2-0', 'ft': '2-2'},
        {'day': '2026-12-30', 'time': '22:30', 'code': '3416409', 'home': 'Fulham', 'away': 'Arsenal', 'league': 'İngiltere Premier Lig', 'odds': [5.74, 4.09, 1.28, 1.85, 1.51, 1.69, 1.65, 5.79, 2.23, 1.72], 'ht': '1-2', 'ft': '1-2'},
        {'day': '2026-12-30', 'time': '22:30', 'code': '3416411', 'home': 'Man. Utd', 'away': 'Sunderland', 'league': 'İngiltere Premier Lig', 'odds': [1.37, 3.82, 4.7, 1.96, 1.44, 1.53, 1.84, 1.83, 2.23, 4.89], 'ht': '1-0', 'ft': '2-0'},
        {'day': '2026-12-30', 'time': '22:30', 'code': '3416412', 'home': 'Crystal Palace', 'away': 'Bournemouth', 'league': 'İngiltere Premier Lig', 'odds': [2.94, 3.23, 1.81, 1.97, 1.44, 1.38, 2.1, 3.4, 2.12, 2.31], 'ht': '0-0', 'ft': '0-2'},
        {'day': '2026-12-30', 'time': '22:45', 'code': '3416312', 'home': 'Hibernian', 'away': 'St. Mirren', 'league': 'İskoçya Premiership', 'odds': [1.47, 3.58, 4.13, 1.93, 1.47, 1.49, 1.89, 1.94, 2.17, 4.44], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-30', 'time': '22:45', 'code': '3416314', 'home': 'Dundee Utd', 'away': 'Celtic', 'league': 'İskoçya Premiership', 'odds': [4.71, 4.39, 1.31, 2.84, 1.17, 1.29, 2.35, 4.59, 2.56, 1.69], 'ht': '1-1', 'ft': '1-2'},
        {'day': '2026-12-30', 'time': '22:45', 'code': '3416315', 'home': 'Kilmarnock', 'away': 'Falkirk', 'league': 'İskoçya Premiership', 'odds': [1.88, 3.26, 2.76, 1.98, 1.43, 1.37, 2.12, 2.38, 2.11, 3.25], 'ht': '2-0', 'ft': '2-1'},
        {'day': '2026-12-30', 'time': '22:45', 'code': '3416316', 'home': 'Aberdeen', 'away': 'Motherwell', 'league': 'İskoçya Premiership', 'odds': [1.9, 3.23, 2.75, 1.85, 1.52, 1.43, 1.99, 2.44, 2.05, 3.3], 'ht': '1-1', 'ft': '1-1'},
        {'day': '2026-12-30', 'time': '22:45', 'code': '3416317', 'home': 'St. Johnstone', 'away': 'Hearts', 'league': 'İskoçya Premiership', 'odds': [4.53, 3.94, 1.38, 2.21, 1.34, 1.41, 2.02, 4.64, 2.32, 1.8], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-30', 'time': '23:00', 'code': '3478561', 'home': 'Hassan Jdidi', 'away': 'Mas Maghrib A Fes', 'league': 'Fas Premier Ligi', 'odds': [3.37, 2.59, 1.77, 1.28, 2.14, 1.85, 1.41, 4.13, 1.7, 2.41], 'ht': '0-0', 'ft': '0-0'},
        {'day': '2026-12-30', 'time': '23:00', 'code': '3478574', 'home': 'RSB Berkane', 'away': 'Fus Rabat', 'league': 'Fas Premier Ligi', 'odds': [1.55, 2.71, 4.29, 1.3, 2.08, 1.91, 1.38, 2.1, 1.76, 4.93], 'ht': '1-0', 'ft': '1-0'},
        {'day': '2026-12-30', 'time': '23:15', 'code': '3409922', 'home': 'Lusitania', 'away': 'Uniao Leiria', 'league': 'Portekiz 2. Lig', 'odds': [2.03, 2.86, 2.46, 1.81, 1.44, 1.34, 2.01, 2.49, 2.0, 2.9], 'ht': '0-1', 'ft': '3-3'},
        {'day': '2026-12-30', 'time': '23:15', 'code': '3409912', 'home': 'Estoril Praia', 'away': 'Alverca', 'league': 'Portekiz Premier Lig', 'odds': [2.31, 3.01, 2.3, 1.72, 1.62, 1.47, 1.9, 2.88, 1.97, 2.88], 'ht': '1-0', 'ft': '1-1'},
        {'day': '2026-12-30', 'time': '23:15', 'code': '3416408', 'home': 'Aston Villa', 'away': 'Liverpool', 'league': 'İngiltere Premier Lig', 'odds': [2.26, 3.4, 2.16, 2.43, 1.27, 1.23, 2.54, 2.68, 2.26, 2.6], 'ht': '2-1', 'ft': '2-5'},
        {'day': '2026-12-30', 'time': '23:15', 'code': '3416410', 'home': 'Ipswich Town', 'away': 'Chelsea', 'league': 'İngiltere Premier Lig', 'odds': [4.64, 3.94, 1.36, 2.13, 1.37, 1.46, 1.94, 4.77, 2.3, 1.8], 'ht': '0-1', 'ft': '0-4'},
        {'day': '2026-12-31', 'time': '11:00', 'code': '3418705', 'home': 'C. C. Mariners', 'away': 'Melbourne City', 'league': 'Avustralya A-Ligi', 'odds': [3.95, 3.48, 1.52, 1.85, 1.51, 1.51, 1.85, 4.35, 2.12, 2.01], 'ht': '0-2', 'ft': '2-5'},
        {'day': '2027-01-01', 'time': '07:00', 'code': '3420615', 'home': 'Auckland', 'away': 'Adelaide Utd', 'league': 'Avustralya A-Ligi', 'odds': [1.78, 3.42, 2.87, 2.23, 1.33, 1.3, 2.31, 2.25, 2.21, 3.28], 'ht': '0-1', 'ft': '1-2'},
        {'day': '2027-01-01', 'time': '11:00', 'code': '3420616', 'home': 'W. S. Wanderers', 'away': 'Macarthur', 'league': 'Avustralya A-Ligi', 'odds': [1.39, 4.03, 4.27, 2.43, 1.27, 1.35, 2.18, 1.81, 2.38, 4.38], 'ht': '2-1', 'ft': '3-1'},
        {'day': '2027-01-01', 'time': '15:30', 'code': '3420664', 'home': 'Millwall', 'away': 'Wolverhampton', 'league': 'İngiltere Championship', 'odds': [2.95, 3.14, 1.84, 1.77, 1.58, 1.47, 1.9, 3.5, 2.02, 2.38], 'ht': '2-0', 'ft': '2-0'},
        {'day': '2027-01-01', 'time': '18:00', 'code': '3420656', 'home': 'Derby County', 'away': 'Blackburn R.', 'league': 'İngiltere Championship', 'odds': [2.04, 3.04, 2.62, 1.68, 1.65, 1.51, 1.86, 2.62, 1.96, 3.22], 'ht': '0-1', 'ft': '1-1'},
        {'day': '2027-01-01', 'time': '18:00', 'code': '3420657', 'home': 'Bristol City', 'away': 'West Ham', 'league': 'İngiltere Championship', 'odds': [4.61, 3.64, 1.41, 1.81, 1.54, 1.59, 1.74, 4.91, 2.14, 1.89], 'ht': '0-1', 'ft': '1-2'},
        {'day': '2027-01-01', 'time': '18:00', 'code': '3420658', 'home': 'Southampton', 'away': 'Cardiff City', 'league': 'İngiltere Championship', 'odds': [1.72, 3.62, 2.89, 3.02, 1.15, 1.17, 2.93, 2.1, 2.45, 3.15], 'ht': '1-0', 'ft': '2-1'},
        {'day': '2027-01-01', 'time': '18:00', 'code': '3420659', 'home': 'Middlesbrough', 'away': 'Preston', 'league': 'İngiltere Championship', 'odds': [1.11, 5.41, 8.88, 2.32, 1.3, 1.69, 1.65, 1.45, 2.63, 7.58], 'ht': '4-0', 'ft': '7-1'},
        {'day': '2027-01-01', 'time': '18:00', 'code': '3420660', 'home': 'Watford', 'away': 'QPR', 'league': 'İngiltere Championship', 'odds': [2.57, 3.08, 2.05, 1.75, 1.59, 1.47, 1.92, 3.15, 1.99, 2.62], 'ht': '0-1', 'ft': '0-1'},
        {'day': '2027-01-01', 'time': '18:00', 'code': '3420661', 'home': 'Norwich City', 'away': 'Lincoln City', 'league': 'İngiltere Championship', 'odds': [1.45, 3.61, 4.26, 1.84, 1.53, 1.56, 1.78, 1.94, 2.13, 4.63], 'ht': '1-0', 'ft': '3-0'},
        {'day': '2027-01-01', 'time': '18:00', 'code': '3420662', 'home': 'Birmingham', 'away': 'Portsmouth', 'league': 'İngiltere Championship', 'odds': [1.54, 3.31, 3.99, 1.59, 1.74, 1.7, 1.64, 2.1, 1.97, 4.57], 'ht': '0-1', 'ft': '2-1'},
        {'day': '2027-01-01', 'time': '18:00', 'code': '3420665', 'home': 'W. Bromwich', 'away': 'Stoke City', 'league': 'İngiltere Championship', 'odds': [1.99, 2.9, 2.82, 1.53, 1.83, 1.62, 1.71, 2.62, 1.88, 3.49], 'ht': '0-0', 'ft': '1-0'},
        {'day': '2027-01-01', 'time': '18:00', 'code': '3420666', 'home': 'Wrexham', 'away': 'Bolton', 'league': 'İngiltere Championship', 'odds': [1.72, 3.15, 3.34, 1.63, 1.71, 1.59, 1.74, 2.29, 1.96, 3.95], 'ht': '0-1', 'ft': '1-2'},
        {'day': '2027-01-01', 'time': '18:00', 'code': '3420667', 'home': 'Swansea City', 'away': 'Charlton', 'league': 'İngiltere Championship', 'odds': [1.34, 3.87, 5.09, 1.94, 1.46, 1.57, 1.78, 1.78, 2.25, 5.2], 'ht': '3-1', 'ft': '3-1'},
        {'day': '2027-01-01', 'time': '20:30', 'code': '3420663', 'home': 'Burnley', 'away': 'Sheffield Utd', 'league': 'İngiltere Championship', 'odds': [2.8, 3.03, 1.95, 1.67, 1.65, 1.52, 1.84, 3.39, 1.96, 2.52], 'ht': '0-2', 'ft': '4-2'},
        {'day': '2027-01-01', 'time': '23:00', 'code': '3420677', 'home': 'Leeds Utd', 'away': 'Everton', 'league': 'İngiltere Premier Lig', 'odds': [1.59, 3.11, 3.94, 1.53, 1.83, 1.72, 1.61, 2.16, 1.93, 4.54], 'ht': '3-0', 'ft': '3-1'},
        {'day': '2027-01-02', 'time': '07:00', 'code': '3423026', 'home': 'Wellington P.', 'away': 'Newcastle Utd Jets', 'league': 'Avustralya A-Ligi', 'odds': [1.7, 3.53, 3.04, 2.48, 1.25, 1.25, 2.48, 2.13, 2.31, 3.36], 'ht': '1-1', 'ft': '2-3'},
    ]


if __name__ == "__main__":
    main()
