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
<script>
const META = __META_JSON__;
const ROWS = __ROWS_JSON__;
let mode = "all";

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
    return '<tr class="' + (r.isAlert ? "al" : "") + '">' +
      '<td>' + r.rank + '</td>' +
      '<td>' + esc(r.dt) + '</td>' +
      '<td>' + esc(r.status) + '</td>' +
      '<td>' + esc(r.code) + '</td>' +
      '<td class="mcell">' + badge + esc(r.match) + '</td>' +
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


if __name__ == "__main__":
    main()
