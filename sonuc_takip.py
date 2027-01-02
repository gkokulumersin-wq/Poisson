"""İY/MS 2/1-1/2 sonuç takip aracı.

GitHub dosya indirme katmanı scanner.py ile aynı rate-limit korumasını kullanır.
Günlük JSON sonuçları önceliklidir; tarihsel archive sonuçları yedek olarak kullanılır.
MS, MS+AÜ ve İY/MS %4 Distance değerleri sonuç HTML'inde gösterilir.
MS+AÜ+KG+İY Distance yalnız JSON ve CSV araştırma verisinde saklanır.
Consensus, Profil %4/%5 ve Full Consensus + Dual Profile yalnız maç öncesi snapshot üzerinden yön bazlı takip edilir.
"""

import csv
import math
from decimal import Decimal, ROUND_HALF_UP
import json
import os
import re
import time
from datetime import datetime, timedelta, timezone
from difflib import SequenceMatcher
from typing import Any, Dict, Iterable, List, Optional, Tuple

import requests

# ── AYARLAR ───────────────────────────────────────────────────────────────────
# scanner.py ile aynı repo/branch değişkenlerini öncelikli kullanır;
# eski workflow'larda tanımlı SOURCE_* değişkenleri de geriye dönük desteklenir.
SOURCE_REPO = os.getenv("GITHUB_REPO", os.getenv("SOURCE_REPO", "strouch/Oran-analiz")).strip()
SOURCE_BRANCH = os.getenv("GITHUB_BRANCH", os.getenv("SOURCE_BRANCH", "main")).strip()
GITHUB_TOKEN = os.getenv("GITHUB_TOKEN", "").strip()
_repo_owner, _repo_name = (SOURCE_REPO.split("/", 1) + [""])[:2]
DEFAULT_PAGES_BASE = f"https://{_repo_owner}.github.io/{_repo_name}" if _repo_owner and _repo_name else ""
GITHUB_PAGES_BASE = os.getenv("GITHUB_PAGES_BASE", DEFAULT_PAGES_BASE).strip().rstrip("/")
SCAN_LOG_FILE = os.getenv("SCAN_LOG_FILE", "data/tarama_kayit.json").strip()
OUT_JSON_FILE = os.getenv("OUT_JSON_FILE", "data/oran_analiz_log.json").strip()
OUT_CSV_FILE = os.getenv("OUT_CSV_FILE", "data/oran_analiz_log.csv").strip()
RESULTS_HTML_FILE = os.getenv("RESULTS_HTML_FILE", "docs/sonuclar.html").strip()
USE_ARCHIVE_FALLBACK = os.getenv("USE_ARCHIVE_FALLBACK", "true").lower() == "true"
MAX_LOOKBACK_DAYS = max(1, int(os.getenv("MAX_LOOKBACK_DAYS", "14")))

TR_TZ = timezone(timedelta(hours=3))
_TR_MAP = str.maketrans("çğıöşüÇĞİÖŞÜ", "cgiosuCGIOSU")
SESSION = requests.Session()
SESSION.headers.update({"User-Agent": "Mozilla/5.0 (compatible; OranAnalizSonuc/1.0)"})

# Archive layout verified from the repository ZIP:
# veri_2.js ... veri_9.js = D.push() match-result chunks (49,975 rows in snapshot)
# veri_10.js ... veri_14.js = other auxiliary archive structures
ARCHIVE_FIRST_PART = 2
ARCHIVE_LAST_PART = 9
ARCHIVE_META_FILE = "arsiv/veri_1.js"


# ── TAKIM / SKOR YARDIMCILARI ─────────────────────────────────────────────────
def _norm_team(name: Any) -> str:
    s = str(name or "").translate(_TR_MAP).lower()
    s = re.sub(r"[^a-z0-9\s]", " ", s)
    s = re.sub(
        r"\b(fc|cf|sc|fk|sk|ac|as|cd|ca|rc|sv|vfl|vfb|tsv|afc|bk|ik|if|ifk|nk|hjk|ks|ss|us|ud|sd|ad|kv)\b",
        " ",
        s,
    )
    return re.sub(r"\s+", " ", s).strip()


def _team_flags(name: Any) -> frozenset:
    s = str(name or "").translate(_TR_MAP).lower()
    flags = set()
    if re.search(r"\b(u\d{2}|gencler|youth|akademi)\b", s):
        flags.add("YOUTH")
    if re.search(r"\b(kadin|women|ladies|\bw\b|\(k\)|\(w\)|femenino|feminin)\b", s):
        flags.add("WOMEN")
    if re.search(r"\b(res|rezerv|reserve|ii|b)\b", s):
        flags.add("RES")
    return frozenset(flags)


def _name_sim(a: str, b: str) -> float:
    if not a or not b:
        return 0.0
    if a == b:
        return 1.0
    return SequenceMatcher(None, a, b).ratio()


def _split_title(title: Any) -> Tuple[str, str]:
    parts = re.split(r"\s+[-–]\s+", str(title or "").strip(), maxsplit=1)
    if len(parts) == 2:
        return parts[0].strip(), parts[1].strip()
    return str(title or "").strip(), ""


def _parse_score_pair(val: Any) -> Optional[Tuple[int, int]]:
    if val is None or isinstance(val, bool):
        return None
    if isinstance(val, (list, tuple)) and len(val) == 2:
        try:
            h, a = int(val[0]), int(val[1])
            if h < 0 or a < 0:
                return None
            return h, a
        except (TypeError, ValueError, OverflowError):
            return None

    s = str(val).strip()
    if not s or "/" in s:
        return None
    m = re.fullmatch(r"(\d{1,2})\s*[-:–—]\s*(\d{1,2})", s)
    if m:
        return int(m.group(1)), int(m.group(2))
    return None


def _fmt_score(pair: Optional[Tuple[int, int]]) -> str:
    return f"{pair[0]}-{pair[1]}" if pair is not None else ""


def _calc_iyms(iy_str: Any, ms_str: Any) -> Tuple[str, int, int, int]:
    iy_p = _parse_score_pair(iy_str)
    ms_p = _parse_score_pair(ms_str)
    if iy_p is None or ms_p is None:
        return "", 0, 0, 0
    h1 = "1" if iy_p[0] > iy_p[1] else ("X" if iy_p[0] == iy_p[1] else "2")
    h2 = "1" if ms_p[0] > ms_p[1] else ("X" if ms_p[0] == ms_p[1] else "2")
    iyms = f"{h1}/{h2}"
    g21 = 1 if iyms == "2/1" else 0
    g12 = 1 if iyms == "1/2" else 0
    return iyms, g21, g12, int(bool(g21 or g12))


def _extract_scores_from_mds(mx: Dict[str, Any]) -> Tuple[str, str]:
    """Read final scores from the repository's mds structure only when MS is final."""
    if not isinstance(mx, dict):
        return "", ""
    mds = mx.get("mds")
    if not isinstance(mds, dict):
        return "", ""

    durum = str(mds.get("d") or "").strip().lower()
    kutu = str(mds.get("kutu") or "").strip().upper()
    if durum != "post":
        return "", ""
    if kutu and kutu != "MS":
        return "", ""

    iy_p = _parse_score_pair(mds.get("iy"))
    ms_p = _parse_score_pair(mds.get("s"))

    olay = mx.get("olay")
    if isinstance(olay, dict):
        iy_p = iy_p or _parse_score_pair(olay.get("iy"))
        ms_p = ms_p or _parse_score_pair(olay.get("s"))

    return _fmt_score(iy_p), _fmt_score(ms_p)


def _extract_scores_from_dict(mx: Dict[str, Any]) -> Tuple[str, str]:
    """Fallback parser for alternate result fields used by older JSON variants."""
    if not isinstance(mx, dict):
        return "", ""

    pools = [mx]
    for sub_k in ("ek", "sonuc", "result", "skor", "score", "macSonucu", "olay"):
        sub = mx.get(sub_k)
        if isinstance(sub, dict):
            pools.append(sub)

    iy_keys = (
        "iy", "iy_skor", "iySkor", "ht", "ht_score", "htScore",
        "firstHalf", "ilkYari", "ilkyari",
    )
    ms_keys = (
        "ms", "ms_skor", "msSkor", "ft", "ft_score", "ftScore", "final",
        "skor", "score", "macSonucu", "fullTime",
    )

    iy_p = None
    ms_p = None
    for d in pools:
        if iy_p is None:
            for k in iy_keys:
                p = _parse_score_pair(d.get(k))
                if p is not None:
                    iy_p = p
                    break
        if ms_p is None:
            for k in ms_keys:
                p = _parse_score_pair(d.get(k))
                if p is not None:
                    ms_p = p
                    break

    # Combined forms such as "2-1 (İY 1-0)".
    if iy_p is None or ms_p is None:
        for d in pools:
            for k in ("skor", "score", "sonuc", "result", "ft", "ms"):
                raw = str(d.get(k) or "").strip()
                m = re.search(
                    r"(\d{1,2}\s*[-:–—]\s*\d{1,2})\s*\(\s*(?:(?:[İIıi][Yy]|HT)\s*)?(\d{1,2}\s*[-:–—]\s*\d{1,2})\s*\)",
                    raw,
                    re.I,
                )
                if m:
                    ms_p = ms_p or _parse_score_pair(m.group(1))
                    iy_p = iy_p or _parse_score_pair(m.group(2))
                    break

    if iy_p is None:
        for d in pools:
            try:
                if d.get("iy_ev") is not None and d.get("iy_dep") is not None:
                    iy_p = (int(d["iy_ev"]), int(d["iy_dep"]))
                    break
                if d.get("ht_home") is not None and d.get("ht_away") is not None:
                    iy_p = (int(d["ht_home"]), int(d["ht_away"]))
                    break
            except (TypeError, ValueError, OverflowError):
                pass

    if ms_p is None:
        for d in pools:
            try:
                if d.get("ms_ev") is not None and d.get("ms_dep") is not None:
                    ms_p = (int(d["ms_ev"]), int(d["ms_dep"]))
                    break
                if d.get("ev_gol") is not None and d.get("dep_gol") is not None:
                    ms_p = (int(d["ev_gol"]), int(d["dep_gol"]))
                    break
                if d.get("ft_home") is not None and d.get("ft_away") is not None:
                    ms_p = (int(d["ft_home"]), int(d["ft_away"]))
                    break
            except (TypeError, ValueError, OverflowError):
                pass

    return _fmt_score(iy_p), _fmt_score(ms_p)


# ── GITHUB ERİŞİMİ: scanner.py İLE AYNI RATE-LIMIT KORUMASI ────────────────────
def github_get_text(path: str) -> str:
    """Public repo dosyasını GitHub REST API kotasına takılmadan okur.

    Öncelik sırası scanner.py ile aynıdır:
      1) GitHub Raw
      2) GitHub Pages
      3) jsDelivr
      4) jsDelivr Fastly
      5) raw.githack
      6) Yalnızca GITHUB_TOKEN varsa GitHub REST API

    Anonim GitHub REST API çağrısı özellikle yapılmaz; GitHub Actions ortak
    IP'lerinde 403 rate-limit hatası üretmesini önler.
    """
    clean_path = str(path or "").lstrip("/").replace("\\", "/")
    if not clean_path or ".." in clean_path.split("/"):
        raise ValueError(f"Geçersiz GitHub dosya yolu: {path!r}")

    headers = {
        "User-Agent": "Mozilla/5.0 (compatible; OranAnalizSonuc/1.0)",
        "Cache-Control": "no-cache",
        "Pragma": "no-cache",
    }
    encoded_path = "/".join(requests.utils.quote(part, safe="") for part in clean_path.split("/"))
    encoded_repo = SOURCE_REPO.strip("/")
    encoded_branch = requests.utils.quote(SOURCE_BRANCH, safe="")
    public_headers = {**headers, "Accept": "text/plain, */*"}

    urls = [
        (
            "GitHub Raw",
            f"https://raw.githubusercontent.com/{encoded_repo}/{encoded_branch}/{encoded_path}",
            public_headers,
        ),
    ]
    if GITHUB_PAGES_BASE:
        urls.append(("GitHub Pages", f"{GITHUB_PAGES_BASE}/{encoded_path}", public_headers))
    urls.extend([
        (
            "jsDelivr",
            f"https://cdn.jsdelivr.net/gh/{encoded_repo}@{encoded_branch}/{encoded_path}",
            public_headers,
        ),
        (
            "jsDelivr Fastly",
            f"https://fastly.jsdelivr.net/gh/{encoded_repo}@{encoded_branch}/{encoded_path}",
            public_headers,
        ),
        (
            "raw.githack",
            f"https://raw.githack.com/{encoded_repo}/{encoded_branch}/{encoded_path}",
            public_headers,
        ),
    ])

    failures = []
    for source_name, url, req_headers in urls:
        try:
            response = SESSION.get(url, headers=req_headers, timeout=35)
            if response.ok:
                body = response.text
                head = body.lstrip()[:300].lower()
                content_type = str(response.headers.get("Content-Type", "")).lower()
                # CDN/proxy bazen HTTP 200 ile HTML hata sayfası döndürebilir.
                if "text/html" in content_type or head.startswith(("<!doctype html", "<html")):
                    failures.append(f"{source_name}: HTML hata/içerik sayfası döndü")
                    continue
                print(f"📥 GitHub dosyası {source_name} üzerinden alındı: {clean_path}")
                return body
            failures.append(f"{source_name}: HTTP {response.status_code}")
        except requests.RequestException as exc:
            failures.append(f"{source_name}: {type(exc).__name__}: {exc}")

    # REST API yalnızca kullanıcı bir token tanımladıysa son çare olarak kullanılır.
    if GITHUB_TOKEN:
        api_url = f"https://api.github.com/repos/{encoded_repo}/contents/{encoded_path}"
        try:
            response = SESSION.get(
                api_url,
                params={"ref": SOURCE_BRANCH},
                headers={
                    **headers,
                    "Accept": "application/vnd.github.raw+json",
                    "Authorization": f"Bearer {GITHUB_TOKEN}",
                },
                timeout=35,
            )
            if response.ok:
                print(f"📥 GitHub dosyası token'lı API üzerinden alındı: {clean_path}")
                return response.text
            failures.append(f"GitHub API (token): HTTP {response.status_code} {response.text[:180]}")
        except requests.RequestException as exc:
            failures.append(f"GitHub API (token): {type(exc).__name__}: {exc}")

    details = " | ".join(failures)
    raise RuntimeError(
        f"GitHub public dosyası indirilemedi: {clean_path}. "
        f"Anonim REST API çağrısı rate-limit koruması için devre dışı. "
        f"Denemeler: {details}"
    )


def _extract_archive_meta() -> Dict[str, Any]:
    try:
        txt = github_get_text(ARCHIVE_META_FILE)
        m = re.search(r"const\s+META\s*=\s*(\{.*?\});", txt, re.S)
        return json.loads(m.group(1)) if m else {}
    except Exception as exc:
        print(f"⚠️ Arşiv META okunamadı: {exc}")
        return {}


# ── GÜNLÜK JSON SONUÇLARI ─────────────────────────────────────────────────────
def load_veri_results_for_date(date_str: str) -> List[Dict[str, Any]]:
    items: List[Dict[str, Any]] = []
    try:
        data = json.loads(github_get_text(f"veri/{date_str}.json"))
    except Exception as exc:
        # Missing future dates are normal; only report non-404/general failures compactly.
        msg = str(exc)
        if "404" not in msg and "Not Found" not in msg:
            print(f"⚠️ veri/{date_str}.json okunamadı: {msg[:180]}")
        return items

    if isinstance(data, list):
        rows = data
    elif isinstance(data, dict):
        rows = data.get("maclar") or data.get("sonuclar") or data.get("matches") or []
    else:
        rows = []

    for mx in rows:
        if not isinstance(mx, dict):
            continue

        # If mds exists, only accept it after the event is explicitly final.
        # This prevents live/half-time scores in olay or alternate fields from
        # being mistakenly recorded as full-time results.
        mds = mx.get("mds")
        if isinstance(mds, dict) and mds:
            if str(mds.get("d") or "").strip().lower() != "post":
                continue
            iy_s, ms_s = _extract_scores_from_mds(mx)
            if not (iy_s and ms_s):
                iy_alt, ms_alt = _extract_scores_from_dict(mx)
                iy_s = iy_s or iy_alt
                ms_s = ms_s or ms_alt
        else:
            iy_s, ms_s = _extract_scores_from_dict(mx)

        if not (iy_s and ms_s):
            continue

        kod = str(mx.get("kod") or mx.get("code") or "").strip()
        home = str(mx.get("ev") or mx.get("home") or "").strip()
        away = str(mx.get("dep") or mx.get("away") or "").strip()
        if not (home and away) and (mx.get("mac") or mx.get("title")):
            home, away = _split_title(mx.get("mac") or mx.get("title"))
        if not (home and away):
            continue

        items.append({
            "date": date_str,
            "code": kod,
            "home": home,
            "away": away,
            "home_n": _norm_team(home),
            "away_n": _norm_team(away),
            "flags_h": _team_flags(home),
            "flags_a": _team_flags(away),
            "iy": iy_s,
            "ms": ms_s,
            "src": f"veri/{date_str}.json",
        })

    return items


# ── TARİHSEL ARŞİV SONUÇLARI ──────────────────────────────────────────────────
def _archive_day_month(value: Any) -> str:
    """Normalize archive short date DD.MM (or DD.MM.YYYY) to DD.MM."""
    s = str(value or "").strip()
    m = re.match(r"^(\d{1,2})[./-](\d{1,2})(?:[./-]\d{2,4})?$", s)
    if not m:
        return ""
    try:
        return f"{int(m.group(1)):02d}.{int(m.group(2)):02d}"
    except (TypeError, ValueError):
        return ""


def load_archive_results(target_dates: Iterable[str]) -> Dict[str, List[Dict[str, Any]]]:
    """Load result rows for requested full dates from archive's DD.MM metadata.

    Important: archive D rows store date as DD.MM, not YYYY-MM-DD. The old
    implementation compared these formats directly and therefore returned 0
    archive candidates. This version builds a DD.MM -> requested ISO-date map.
    """
    target_dates = sorted({str(d).strip() for d in target_dates if str(d).strip()})
    if not target_dates:
        return {}

    by_date: Dict[str, List[Dict[str, Any]]] = {d: [] for d in target_dates}
    target_by_dm: Dict[str, List[str]] = {}
    for d_str in target_dates:
        try:
            dt = datetime.strptime(d_str, "%Y-%m-%d").date()
        except ValueError:
            continue
        target_by_dm.setdefault(dt.strftime("%d.%m"), []).append(d_str)

    if not target_by_dm:
        return by_date

    meta = _extract_archive_meta()
    expected_n = int(meta.get("n", 0) or 0)
    parsed_total = 0
    matched_total = 0

    print(
        f"Arşiv sonuçları taranıyor: veri_{ARCHIVE_FIRST_PART}.js .. "
        f"veri_{ARCHIVE_LAST_PART}.js | hedef gün: {len(target_dates)}"
    )

    for part_no in range(ARCHIVE_FIRST_PART, ARCHIVE_LAST_PART + 1):
        path = f"arsiv/veri_{part_no}.js"
        try:
            txt = github_get_text(path).strip()
        except Exception as exc:
            print(f"⚠️ {path} okunamadı: {exc}")
            continue

        m = re.search(r"D\.push\((.*)\);\s*$", txt, re.S)
        if not m:
            print(f"⚠️ {path} içinde D.push() bulunamadı.")
            continue

        try:
            chunk_rows = json.loads("[" + m.group(1) + "]")
        except json.JSONDecodeError as exc:
            print(f"⚠️ {path} JSON çözümlenemedi: {exc}")
            continue

        parsed_total += len(chunk_rows)
        for row in chunk_rows:
            if not isinstance(row, list) or len(row) < 10:
                continue

            meta_parts = str(row[9] or "").split("|")
            if len(meta_parts) < 3:
                continue

            dm = _archive_day_month(meta_parts[0])
            matching_dates = target_by_dm.get(dm, [])
            if not matching_dates:
                continue

            try:
                iy_home, iy_away, ms_home, ms_away = (int(row[5]), int(row[6]), int(row[7]), int(row[8]))
                if min(iy_home, iy_away, ms_home, ms_away) < 0:
                    continue
            except (TypeError, ValueError, OverflowError):
                continue

            home, away = meta_parts[1].strip(), meta_parts[2].strip()
            if not home or not away:
                continue

            for d_str in matching_dates:
                by_date[d_str].append({
                    "date": d_str,
                    "code": "",
                    "home": home,
                    "away": away,
                    "home_n": _norm_team(home),
                    "away_n": _norm_team(away),
                    "flags_h": _team_flags(home),
                    "flags_a": _team_flags(away),
                    "iy": f"{iy_home}-{iy_away}",
                    "ms": f"{ms_home}-{ms_away}",
                    "src": path,
                })
                matched_total += 1

    if expected_n and parsed_total != expected_n:
        print(
            f"⚠️ Arşiv parça kontrolü: META {expected_n:,} maç bekliyor, "
            f"{parsed_total:,} satır okundu. Arşivin güncel/sabit sürümü farklı olabilir."
        )
    else:
        print(f"✅ Arşiv parça kontrolü: {parsed_total:,} maç okundu.")

    print(f"📚 Hedef tarihler için arşiv sonuç adayı: {matched_total:,}")
    return by_date


# ── MAÇ SONUCU EŞLEŞTİRME ─────────────────────────────────────────────────────
def find_match_result(rec: Dict[str, Any], candidates_by_date: Dict[str, List[Dict[str, Any]]]) -> Optional[Dict[str, Any]]:
    d_str = str(rec.get("Tarih", "")).strip()
    if not d_str:
        return None
    try:
        base_dt = datetime.strptime(d_str, "%Y-%m-%d").date()
    except ValueError:
        return None

    kod = str(rec.get("Kod", "")).strip()
    home, away = _split_title(rec.get("Maç", ""))
    hn, an = _norm_team(home), _norm_team(away)
    fh, fa = _team_flags(home), _team_flags(away)
    if not hn or not an:
        return None

    date_order = [
        d_str,
        (base_dt + timedelta(days=1)).strftime("%Y-%m-%d"),
        (base_dt - timedelta(days=1)).strftime("%Y-%m-%d"),
    ]

    # Nesine match code is the strongest key when the daily JSON has it.
    if kod:
        for c_date in date_order:
            for cand in candidates_by_date.get(c_date, []):
                if cand.get("code") and str(cand["code"]).strip() == kod:
                    return cand

    best = None
    best_score = 0.0
    best_exact_date_score = 0.0

    for c_date in date_order:
        day_bonus = 0.04 if c_date == d_str else 0.0
        for cand in candidates_by_date.get(c_date, []):
            if cand.get("flags_h", frozenset()) != fh or cand.get("flags_a", frozenset()) != fa:
                continue
            sh = _name_sim(hn, cand.get("home_n", ""))
            sa = _name_sim(an, cand.get("away_n", ""))
            if sh < 0.55 or sa < 0.55:
                continue
            score = ((sh + sa) / 2.0) + day_bonus
            if score > best_score:
                best_score = score
                best = cand
            if c_date == d_str and score > best_exact_date_score:
                best_exact_date_score = score

        # A strong exact-date match is sufficient; do not let an adjacent-date
        # fixture with a similar team name displace it.
        if c_date == d_str and best_exact_date_score >= 0.72:
            return best

    return best if best_score >= 0.68 else None


# ── DOSYA OKUMA / YAZMA ───────────────────────────────────────────────────────
def load_json_dict(path: str) -> Dict[str, Any]:
    if not os.path.exists(path):
        return {}
    try:
        with open(path, "r", encoding="utf-8") as f:
            raw = json.load(f)
        return raw if isinstance(raw, dict) else {}
    except Exception as exc:
        print(f"⚠️ {path} okunamadı: {exc}")
        return {}


def save_json_atomic(path: str, payload: Dict[str, Any]) -> None:
    parent = os.path.dirname(path)
    if parent:
        os.makedirs(parent, exist_ok=True)
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(payload, f, ensure_ascii=False, indent=2)
    os.replace(tmp, path)


def save_csv(path: str, rows: List[Dict[str, Any]]) -> None:
    parent = os.path.dirname(path)
    if parent:
        os.makedirs(parent, exist_ok=True)

    base_cols = [
        "Tarih", "Saat", "Kod", "Maç", "Lig", "Tolerans", "Alarm",
        "Acilis_MS", "Kapanis_MS", "Kapanis_AÜ", "Kapanis_Saat", "Son_Tarama",
        "MS_Kiyas", "MS_AU_Kiyas", "MS_n", "MS_Pct", "MS_AU_n", "MS_AU_Pct",
        "MS_AU_KG_IY_Kiyas", "MS_AU_KG_IY_n", "MS_AU_KG_IY_Pct",
        "IYMS_2_Kiyas", "IYMS_2_n", "IYMS_2_Pct",
        "IYMS_4_Kiyas", "IYMS_4_n", "IYMS_4_Pct",
        "Distance_21", "Distance_12", "Distance_21_Tarih", "Distance_12_Tarih",
        "IYMS4_Distance_21", "IYMS4_Distance_12",
        "IYMS4_Distance_21_Tarih", "IYMS4_Distance_12_Tarih",
        "Kiyas_Pct", "MS_AU_Toplam", "2/1", "1/2", "2/1+1/2 %",
        "IY", "MS_Skor", "IY_MS_Sonuc", "Geldi_21", "Geldi_12", "Geldi_21_12",
        "Sonuc_Kaynak", "Sonuc_Saat",
    ]
    # Var olan sütun sırasını koru; yeni alanlar sona eklenir.
    base_cols.extend(k for k in _PROFILE_RAW_FIELDS if k != "Profil_5_DI")
    base_cols.append("Profil_Snapshot_Gecerli")
    for key, _, prefix in _GROUPS:
        if key == "di744":
            continue
        base_cols.extend(prefix + suffix for suffix in ("_Sinyal", "_Yon", "_Isabet", "_Oran"))
    # Yeni Distance alanları her zaman CSV'ye eklenir; eski sütunlar yerinde kalır.
    base_cols.extend(_EXTRA_DISTANCE_FIELDS)
    base_cols.extend(["Profil_5_DI", "Profil_5_DI_21", "Profil_5_DI_12", "Profil_5_DI_Oran21",
                      "DI_744_Sinyal", "DI_744_Yon", "DI_744_Isabet", "DI_744_Oran"])
    extra = sorted({k for r in rows for k in r.keys() if k not in base_cols})
    cols = base_cols + extra

    # Always rewrite the file, even for zero rows, so an old CSV cannot remain.
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8-sig", newline="") as f:
        w = csv.DictWriter(f, fieldnames=cols, extrasaction="ignore")
        w.writeheader()
        for r in rows:
            # Yapılandırılmış profil değerleri CSV'de tekrar okunabilir JSON olsun.
            w.writerow({k: json.dumps(v, ensure_ascii=False, separators=(",", ":"))
                        if isinstance(v, (dict, list, tuple)) else v for k, v in r.items()})
    os.replace(tmp, path)


# ── SONUÇ HTML ────────────────────────────────────────────────────────────────
def _read_pct(value: Any) -> Optional[float]:
    """Read a saved percentage robustly (numeric, decimal comma, or '%'-prefixed)."""
    if value in (None, "") or isinstance(value, bool):
        return None
    try:
        raw = str(value).strip().replace("%", "").replace(",", ".")
        return float(raw)
    except (TypeError, ValueError):
        return None


def _iyms4_pct(rec: Dict[str, Any]) -> Optional[float]:
    """Read scanner's numeric IYMS_4_Pct, with a text-column fallback."""
    pct = _read_pct(rec.get("IYMS_4_Pct"))
    if pct is not None:
        return pct
    text = str(rec.get("IYMS_4_Kiyas", "") or "").strip()
    match = re.search(r"\|\s*%?\s*(-?\d+(?:[.,]\d+)?)\s*$", text)
    return _read_pct(match.group(1)) if match else None


def _is_iyms4_positive(rec: Dict[str, Any]) -> bool:
    pct = _iyms4_pct(rec)
    return pct is not None and pct > 0.0


# ── CONSENSUS / PROFİL V1 (scanner maç öncesi snapshot, yön bazlı) ─────────────
_PROFILE_RAW_FIELDS = (
    "Consensus", "Consensus_Yon", "Consensus_Adet", "Consensus_Metin",
    "Profil", "Profil_Metin", "Profil_Versiyon", "Profil_4_Eslesme",
    "Profil_5_Eslesme", "Profil_Odds9", "Profil_Tarama_Saat", "Profil_5_DI",
)
# scanner.py ile birebir aynı alan adları. D=0 geçerli kayıttır.
_EXTRA_DISTANCE_FIELDS = tuple(
    field
    for prefix in ("MS_AU", "MS_AU_KG_IY")
    for direction in ("21", "12")
    for field in (f"{prefix}_Distance_{direction}", f"{prefix}_Distance_{direction}_Tarih")
)
_GROUPS = (
    ("cons4", "4/4 Consensus", "Consensus_44"),
    ("p4", "Profil %4", "Profil_4"),
    ("p5", "Profil %5", "Profil_5"),
    ("di744", "P%5 DI · 7/44", "DI_744"),
    ("dual", "Dual Profile", "Dual_Profile"),
    ("full", "Full Consensus + Dual Profile", "Full_Consensus_Dual_Profile"),
)
_VALID_RESULTS = {f"{a}/{b}" for a in ("1", "X", "2") for b in ("1", "X", "2")}


def _dict(value: Any) -> Dict[str, Any]:
    return value if isinstance(value, dict) else {}


def _direction(value: Any) -> Optional[str]:
    return value if value in ("2/1", "1/2") else None


def _snapshot_time(rec: Dict[str, Any], result_time: Any = None) -> Optional[datetime]:
    """Yeni alanlar yalnız doğrulanabilir, maçtan ÖNCEKİ taramadan değerlendirilir."""
    if not (_dict(rec.get("Consensus")) or _dict(rec.get("Profil"))):
        return None
    try:
        stamp = datetime.strptime(str(rec.get("Profil_Tarama_Saat") or ""), "%Y-%m-%d %H:%M")
        kickoff = datetime.strptime(f"{rec.get('Tarih','')} {rec.get('Saat','')}", "%Y-%m-%d %H:%M")
        if stamp >= kickoff:
            return None
        # Sonuç daha önce kayıt edilmişse ondan sonra yazılmış snapshot kabul edilmez.
        result_time = result_time or rec.get("Sonuc_Saat")
        if result_time:
            try:
                if stamp >= datetime.strptime(str(result_time), "%Y-%m-%d %H:%M"):
                    return None
            except ValueError:
                pass
        return stamp
    except (TypeError, ValueError):
        return None


def _merge_profile_snapshot(prev: Dict[str, Any], incoming: Dict[str, Any],
                            merged: Dict[str, Any]) -> None:
    """Profil, consensus ve odds9 TEK snapshot olarak taşınır; alan bazlı karışmaz."""
    old_time = _snapshot_time(prev)
    new_time = _snapshot_time(incoming, prev.get("Sonuc_Saat"))
    selected = incoming if new_time is not None and (old_time is None or new_time >= old_time) else prev
    for key in _PROFILE_RAW_FIELDS:
        merged.pop(key, None)
        if key in selected:
            merged[key] = selected[key]


def _merge_extra_distances(prev: Dict[str, Any], incoming: Dict[str, Any],
                           merged: Dict[str, Any]) -> None:
    """Yeni Distance alanlarını yalnız scanner'ın doğrulanmış maç öncesi
    snapshot'ından al. Eski maçlar için yeniden hesaplama/sonradan doldurma yok.
    Yeni snapshot'taki boş değer de geçerlidir; eski distance ile karıştırılmaz.
    """
    old_time = _snapshot_time(prev)
    new_time = _snapshot_time(incoming, prev.get("Sonuc_Saat"))
    has_fields = all(key in incoming for key in _EXTRA_DISTANCE_FIELDS)
    if has_fields and new_time is not None and (old_time is None or new_time >= old_time):
        selected = incoming
    else:
        selected = prev
    for key in _EXTRA_DISTANCE_FIELDS:
        merged.pop(key, None)
        if key in selected:
            merged[key] = selected[key]


def _di_snapshot(rec, matched, direction):
    """Sadece scanner tarafından kaydedilen P%5 verisini değerlendir."""
    raw = _dict(rec.get("Profil_5_DI")) if matched else {}
    if not raw:
        return {}
    def number(key):
        value = _read_pct(raw.get(key))
        return value if value is not None and math.isfinite(value) and value >= 0 else None

    a, b, odd = number("di21"), number("di12"), number("odd21")
    flag = None
    if (direction and odd is not None and odd == _directional_odd(rec, "2/1")
            and (a is not None or direction == "1/2")):
        expected = direction == "2/1" and a >= 1 and odd < 25
        if raw.get("match744") is expected:
            flag = expected
    def fmt(value):
        if value is None:
            return "–"
        return str(Decimal(str(value)).quantize(Decimal("0.01"), rounding=ROUND_HALF_UP)).replace(".", ",")
    text = f"DI 2/1: {fmt(a)} | 1/2: {fmt(b)}"
    if odd is not None:
        text += f" · 2/1 @{fmt(odd)}"
    return {"di21": a, "di12": b, "odd21": odd, "flag": flag, "text": text}


def _profile_view(rec: Dict[str, Any]) -> Dict[str, Any]:
    valid = _snapshot_time(rec) is not None
    c = _dict(rec.get("Consensus")) if valid else {}
    p = _dict(rec.get("Profil")) if valid else {}
    tracks = _dict(p.get("tracks"))
    cdir = _direction(c.get("direction"))
    votes = _dict(c.get("votes"))
    # Doğrudan 4/4 bayrağına değil, scanner'ın 4 oyu ve aynı yöne de bak.
    full_cons = bool(c.get("unanimous") is True and cdir and len(votes) == 4
                     and all(v == cdir for v in votes.values()))
    band_match = {}
    band_direction = {}
    for k in ("4", "5"):
        t = _dict(tracks.get(k))
        band_match[k] = bool(p.get("matched" + k) is True and t)
        band_direction[k] = (
            _direction(t.get("direction"))
            if band_match[k] and t.get("conflict") is not True and t.get("status") == "match"
            else None
        )
    dual = bool(band_direction["4"] and band_direction["4"] == band_direction["5"]
                and p.get("status") == "match")
    full = bool(dual and full_cons and band_direction["4"] == cdir)
    di = _di_snapshot(rec, band_match["5"], band_direction["5"])
    directions = {
        "di744": "2/1" if di.get("flag") else None,
        "cons4": cdir if full_cons else None,
        "p4": band_direction["4"],
        "p5": band_direction["5"],
        "dual": band_direction["4"] if dual else None,
        "full": cdir if full else None,
    }
    actual = str(rec.get("IY_MS_Sonuc") or "")
    finished = actual in _VALID_RESULTS
    hits = {k: (int(actual == d) if d and finished else None) for k, d in directions.items()}
    return {
        "di": di, "valid": valid, "consensus": c, "profile": p,
        "matched4": band_match["4"], "matched5": band_match["5"],
        "matched": band_match["4"] or band_match["5"],
        "directions": directions, "hits": hits,
        "full": full, "dual": dual, "cons4": full_cons,
        "finished": finished, "actual": actual if finished else None,
    }


def _directional_odd(rec: Dict[str, Any], direction: str) -> Optional[float]:
    odds = rec.get("Profil_Odds9")
    if not isinstance(odds, (list, tuple)) or len(odds) != 9:
        return None
    val = _read_pct(odds[6 if direction == "2/1" else 2])
    return val if val is not None and 1.0 < val < 100.0 else None


def _add_profile_results(rec: Dict[str, Any]) -> None:
    """Eski kayıtları yapay 0 ile doldurma; yalnız yeni geçerli snapshot türet."""
    if not any(k in rec for k in _PROFILE_RAW_FIELDS):
        return
    view = _profile_view(rec)
    rec["Profil_Snapshot_Gecerli"] = view["valid"]
    di = view["di"]
    rec["Profil_5_DI_21"] = di.get("di21")
    rec["Profil_5_DI_12"] = di.get("di12")
    rec["Profil_5_DI_Oran21"] = di.get("odd21")
    for name, _, prefix in _GROUPS:
        d = view["directions"][name]
        rec[prefix + "_Sinyal"] = di.get("flag") if name == "di744" else (bool(d) if view["valid"] else None)
        rec[prefix + "_Yon"] = d
        rec[prefix + "_Isabet"] = view["hits"][name]
        rec[prefix + "_Oran"] = _directional_odd(rec, d) if d else None


def _research_summary(rows: List[Dict[str, Any]], views: List[Dict[str, Any]]) -> List[Dict[str, Any]]:
    """Her grup ve yön için benzersiz maç; bekleyenler/çelişki paydada yok."""
    result = []
    for key, title, _ in _GROUPS:
        picked = [(r, v) for r, v in zip(rows, views) if v["directions"][key]]
        def summarize(direction=None):
            part = [(r, v) for r, v in picked if direction is None or v["directions"][key] == direction]
            finished = [(r, v) for r, v in part if v["finished"]]
            hits = sum(v["hits"][key] == 1 for _, v in finished)
            any_hits = sum(v["actual"] in ("2/1", "1/2") for _, v in finished)
            with_odds = [(v, _directional_odd(r, v["directions"][key])) for r, v in finished]
            with_odds = [(v, odds) for v, odds in with_odds if odds is not None]
            roi = (100.0 * (sum(odds for v, odds in with_odds if v["hits"][key] == 1)
                           / len(with_odds) - 1.0)) if with_odds else None
            return {"signals": len(part), "finished": len(finished), "pending": len(part)-len(finished),
                    "hits": hits, "anyHits": any_hits,
                    "pct": round(100.0 * hits / len(finished), 1) if finished else None,
                    "roi": round(roi, 1) if roi is not None else None, "roiN": len(with_odds)}
        result.append({"key": key, "title": title, "all": summarize(),
                       "d21": summarize("2/1"), "d12": summarize("1/2")})
    return result


# Scanner ile aynı açılış modelleri. Maç öncesi sayfa kaydı ve geriye dönük
# hesaplamalar ayrı tutulur. Güncel oranlar hiçbir zaman açılışa çevrilmez.
from pathlib import Path

OPEN_KEYS = ("P5", "P8", "P10", "Ayna", "P8_Ayna")


def _opening_page():
    path = Path(os.getenv("PAGES_FILE", "docs/index.html"))
    try:
        page = path.read_text(encoding="utf-8")
        def block(key):
            start = page.index("const " + key + " = ") + len("const " + key + " = ")
            return json.JSONDecoder().raw_decode(page[start:])[0]
        stamp = datetime.strptime(block("META")["updated"], "%d.%m.%Y %H:%M TR")
        return stamp, {(str(r["code"]), r["dt"]): r["opening"]
                       for r in block("ROWS") if r.get("code") and r.get("opening")}
    except (ValueError, KeyError, TypeError, OSError) as exc:
        print("Scanner sayfasında açılış kaydı okunamadı:", exc)
        return None, {}


def _opening_db():
    db = {}
    for path in sorted(Path(os.getenv("ACILIS_DIR", "data/acilis")).glob("????-??.json")):
        for code, r in load_json_dict(str(path)).items():
            if not isinstance(r,dict) or not all(k in r for k in ("day","time","code","home","away")):
                continue
            v = r.get("odds")
            if isinstance(v,list) and len(v)==10 and all(
                    x is None or isinstance(x,(float,int)) and 1 < x < 1000 for x in v):
                db[code] = r
    return db


def _track_openings(rows, now_tr):
    stamp, page = _opening_page()
    db = _opening_db()
    try:
        from scanner import opening_models, opening_target
    except ImportError:
        opening_models = None
        print("Scanner açılış fonksiyonları yok, sadece kayıtlı açılışlar kullanılıyor.")
    history = sorted((x for x in db.values() if x.get("ht") and x.get("ft") and all(x["odds"])
                      and _calc_iyms(x["ht"], x["ft"])[0]),
                     key=lambda x:(x["day"],x["time"],x["code"]),reverse=True)
    now = now_tr.replace(tzinfo=None)
    for r in rows:
        day, tm = str(r.get("Tarih","")), str(r.get("Saat",""))
        try:
            ko = datetime.strptime(day+" "+tm,"%Y-%m-%d %H:%M")
        except ValueError:
            continue
        code = str(r.get("Kod",""))
        saved = r.get("Acilis_Profil") or {}
        finished = r.get("IY_MS_Sonuc") in _VALID_RESULTS
        op = page.get((code,ko.strftime("%m-%d %H:%M")))
        observed = bool(op and stamp and stamp <= now and stamp < ko and
                        (ko-stamp).days < 60)
        kind, ts = "Maç önü", stamp
        if saved.get("kind")=="Maç önü" and (not observed or
                saved.get("time","") >= stamp.strftime("%Y-%m-%d %H:%M")):
            op = None
        elif not observed:
            op = None
            if opening_models and db and not saved and (finished or now >= ko):
                home,away = _split_title(r.get("Maç"))
                target = opening_target(dict(date=day,code=code,home=home,away=away),db)
                op = opening_models(target,history)
                kind, ts = "Arşiv", now
        if op and len(op.get("stats",[]))==4:
            stats = op["stats"]
            flags = [bool(s["ok"]) if s.get("ready",True) else None for s in stats]
            flags.append((flags[1] and flags[3]) if None not in (flags[1],flags[3]) else None)
            if saved.get("kind")!="Maç önü" or all(
                    old is None or new is not None for old,new in zip(saved["flags"],flags)):
                saved = dict(time=ts.strftime("%Y-%m-%d %H:%M"),kind=kind,
                             flags=flags,odds=op["odds"],stats=stats)
                r["Acilis_Profil"] = saved
        if not saved:
            continue
        r["Acilis_Profil_Zamani"] = saved["time"]
        r["Acilis_Profil_Turu"] = saved["kind"]
        for i, key in enumerate(OPEN_KEYS):
            pre = "Acilis_"+key+"_"
            signal = saved["flags"][i]
            r[pre+"Sinyal"] = None if signal is None else int(signal)
            r[pre+"Isabet"] = int(r["IY_MS_Sonuc"] in ("1/2","2/1")) if signal and finished else None
            if i<4:
                stat = saved["stats"][i]
                for suffix,val in zip(("n","21","12","D21","D12"),
                                      [stat["n"],*stat["counts"],*stat["d"]]):
                    r[pre+suffix] = val if signal is not None else None
    print("Açılış takip • maç önü",sum(r.get("Acilis_Profil_Turu")=="Maç önü" for r in rows),
          "• arşiv",sum(r.get("Acilis_Profil_Turu")=="Arşiv" for r in rows))


def build_results_html(now_tr: datetime, rows: List[Dict[str, Any]], source_info: str) -> str:
    total = len(rows)
    views = [_profile_view(r) for r in rows]
    research = _research_summary(rows, views)
    finished = [r for r in rows if "/" in str(r.get("IY_MS_Sonuc", ""))]
    n_fin = len(finished)
    h21 = sum(1 for r in finished if r.get("Geldi_21") == 1)
    h12 = sum(1 for r in finished if r.get("Geldi_12") == 1)
    h_any = sum(1 for r in finished if r.get("Geldi_21_12") == 1)

    alerts_fin = [r for r in finished if int(r.get("Alarm") or 0) == 1]
    na_fin = len(alerts_fin)
    ha_any = sum(1 for r in alerts_fin if r.get("Geldi_21_12") == 1)

    # The new scanner filter is strictly IYMS_4_Pct > 0.
    iyms4_candidates = [r for r in rows if _is_iyms4_positive(r)]
    iyms4_finished = [r for r in iyms4_candidates if "/" in str(r.get("IY_MS_Sonuc", ""))]
    iyms4_hits = sum(1 for r in iyms4_finished if int(r.get("Geldi_21_12") or 0) == 1)

    def _safe_json(obj: Any) -> str:
        return (
            json.dumps(obj, ensure_ascii=False)
            .replace("</", "<\\/")
            .replace("\u2028", "\\u2028")
            .replace("\u2029", "\\u2029")
        )

    meta = {
        "updated": now_tr.strftime("%d.%m.%Y %H:%M TR"),
        "total": total,
        "finished": n_fin,
        "pending": total - n_fin,
        "h21": h21,
        "h12": h12,
        "hAny": h_any,
        "pctAny": round(100.0 * h_any / n_fin, 1) if n_fin else 0.0,
        "alertFin": na_fin,
        "alertHit": ha_any,
        "alertPct": round(100.0 * ha_any / na_fin, 1) if na_fin else 0.0,
        "iyms4Candidates": len(iyms4_candidates),
        "iyms4Finished": len(iyms4_finished),
        "iyms4Hits": iyms4_hits,
        "iyms4Pct": round(100.0 * iyms4_hits / len(iyms4_finished), 1) if iyms4_finished else 0.0,
        "sourceInfo": source_info,
        "research": research,
        "researchSnapshots": sum(v["valid"] for v in views),
    }

    ui_rows = []
    for r, view in zip(rows, views):
        has_result = "/" in str(r.get("IY_MS_Sonuc", ""))
        ui_rows.append({
            "date": r.get("Tarih", ""),
            "time": r.get("Saat", ""),
            "code": str(r.get("Kod", "")),
            "match": r.get("Maç", ""),
            "rank": len(ui_rows)+1, "opening": r.get("Acilis_Profil"),
            "lig": r.get("Lig", ""),
            "tol": r.get("Tolerans", ""),
            "alarm": int(r.get("Alarm") or 0),
            "kMs": r.get("Kapanis_MS", ""),
            "kAu": r.get("Kapanis_AÜ", ""),
            "msK": r.get("MS_Kiyas", ""),
            "auK": r.get("MS_AU_Kiyas", ""),
            "comboK": r.get("MS_AU_KG_IY_Kiyas", "–"),
            "iyms2K": r.get("IYMS_2_Kiyas", "–"),
            "iyms4K": r.get("IYMS_4_Kiyas", "–"),
            "iyms4Pct": _iyms4_pct(r),
            "iyms4Positive": _is_iyms4_positive(r),
            "iyms4Hit": (1 if int(r.get("Geldi_21_12") or 0) == 1 else 0) if has_result and _is_iyms4_positive(r) else -1,
            # scanner.py'nin maç başlamadan önce kaydettiği Distance anlık görüntüsü.
            # 0 geçerli bir değerdir; yalnızca boş/None veri bulunmadığını gösterir.
            "distance21": r.get("Distance_21") if r.get("Distance_21") not in (None, "") else "–",
            "distance12": r.get("Distance_12") if r.get("Distance_12") not in (None, "") else "–",
            "last21Date": r.get("Distance_21_Tarih", "") or "",
            "last12Date": r.get("Distance_12_Tarih", "") or "",
            "auDistance21": r.get("MS_AU_Distance_21") if r.get("MS_AU_Distance_21") not in (None, "") else "–",
            "auDistance12": r.get("MS_AU_Distance_12") if r.get("MS_AU_Distance_12") not in (None, "") else "–",
            "auLast21Date": r.get("MS_AU_Distance_21_Tarih", "") or "",
            "auLast12Date": r.get("MS_AU_Distance_12_Tarih", "") or "",
            "iyms4Distance21": r.get("IYMS4_Distance_21") if r.get("IYMS4_Distance_21") not in (None, "") else "–",
            "iyms4Distance12": r.get("IYMS4_Distance_12") if r.get("IYMS4_Distance_12") not in (None, "") else "–",
            "iyms4Last21Date": r.get("IYMS4_Distance_21_Tarih", "") or "",
            "iyms4Last12Date": r.get("IYMS4_Distance_12_Tarih", "") or "",
            "consensus": view["consensus"], "profile": view["profile"],
            "snapshotValid": view["valid"], "di5": view["di"],
            "profile4": view["matched4"], "profile5": view["matched5"],
            "profileMatched": view["matched"],
            "consensus4": view["cons4"], "dual": view["dual"], "full": view["full"],
            "researchDirections": view["directions"], "researchHits": view["hits"],
            "top": r.get("MS_AU_Toplam", 0),
            "iy": r.get("IY", ""),
            "ms": r.get("MS_Skor", ""),
            "iyms": r.get("IY_MS_Sonuc", ""),
            "hit": int(r.get("Geldi_21_12") or 0) if has_result else -1,
            "src": r.get("Sonuc_Kaynak", ""),
        })

    template = """<!doctype html>
<html lang="tr">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>İY/MS Sonuç &amp; Başarı Özeti</title>
<style>
:root{--bg:#f4f3ef;--card:#fff;--ink:#1d1d1b;--muted:#66645e;--line:#e2dfd7;--acc:#1f6f5c;--accbg:#e4f2ed;--hit:#15803d;--hitbg:#dcfce7;--warn:#b45309;--warnbg:#fdf2df}
*{box-sizing:border-box}
body{margin:0;background:var(--bg);color:var(--ink);font-family:system-ui,-apple-system,Segoe UI,Roboto,sans-serif;font-size:14px;line-height:1.4}
.wrap{max-width:1440px;margin:0 auto;padding:14px}
.hdr{background:var(--card);border:1px solid var(--line);border-radius:14px;padding:14px 16px;margin-bottom:12px}
.hdr-top{display:flex;justify-content:space-between;align-items:center;gap:10px;flex-wrap:wrap;margin-bottom:8px}
h1{margin:0;font-size:19px}
.back{font-size:12.5px;color:var(--acc);text-decoration:none;font-weight:600;border:1px solid #bddfd3;background:var(--accbg);padding:5px 10px;border-radius:8px}
.stats{display:grid;grid-template-columns:repeat(auto-fit,minmax(130px,1fr));gap:8px;margin-top:8px}
.st{background:var(--bg);border:1px solid var(--line);border-radius:10px;padding:8px 10px;font-variant-numeric:tabular-nums}
.st span{display:block;font-size:11px;color:var(--muted)}
.st b{font-size:17px}
.st.hit{background:var(--hitbg);border-color:#86efac;color:var(--hit)}
.st.al{background:var(--warnbg);border-color:#f0c987;color:var(--warn)}
.note{font-size:12px;color:var(--muted);margin-top:8px}
.ctrl{display:flex;flex-wrap:wrap;gap:8px;align-items:center;margin-bottom:10px;position:sticky;top:0;z-index:10;background:var(--bg);padding:6px 0}
.ctrl input{flex:1 1 200px;padding:9px 12px;border:1px solid var(--line);border-radius:10px;background:#fff;font-size:14px}
.chips{display:flex;flex-wrap:wrap;gap:6px}
.chip{border:1px solid var(--line);background:#fff;color:var(--ink);padding:7px 11px;border-radius:999px;font-size:12px;font-weight:600;cursor:pointer}
.chip.on{background:var(--acc);border-color:var(--acc);color:#fff}
.tbl-box{background:var(--card);border:1px solid var(--line);border-radius:12px;overflow:auto;max-height:76vh}
table{width:100%;border-collapse:collapse;font-size:12.5px;font-variant-numeric:tabular-nums}
th{position:sticky;top:0;background:var(--acc);color:#fff;text-align:left;padding:9px 8px;white-space:nowrap}
td{padding:8px;border-top:1px solid var(--line);white-space:nowrap;vertical-align:top}
tr.hit td{background:var(--hitbg)}
tr.al td:first-child{border-left:4px solid var(--warn)}
.cards{display:none;flex-direction:column;gap:9px}
.card{background:var(--card);border:1px solid var(--line);border-radius:12px;padding:12px}
.card.hit{background:var(--hitbg);border-color:#86efac}
.card.al{border-left:4px solid var(--warn)}
.ct{display:flex;justify-content:space-between;gap:8px;font-weight:700;font-size:15px}
.cm{font-size:12px;color:var(--muted);margin:3px 0 7px}
.badge{display:inline-block;font-size:11px;font-weight:700;padding:2px 7px;border-radius:6px;white-space:nowrap}
.b-hit{background:var(--hit);color:#fff}
.b-miss{background:#e5e7eb;color:#374151}
.b-wait{background:var(--warnbg);color:var(--warn)}
.b-al{background:var(--warn);color:#fff;margin-right:4px}
.dist-sep{color:#8b8983;margin:0 2px}
.dist-red{display:inline-block;background:#fee2e2;color:#991b1b;border:1px solid #fecaca;padding:0 4px;border-radius:5px;font-weight:400;white-space:nowrap}
.grid{display:grid;grid-template-columns:minmax(0,1fr) minmax(0,1fr);gap:6px;font-size:12px;font-variant-numeric:tabular-nums;overflow-wrap:anywhere}
.research{margin-top:12px;border-top:1px solid var(--line);padding-top:10px}
.research h2{font-size:15px;margin:0 0 6px}
.research-box{overflow:auto;border:1px solid var(--line);border-radius:8px}
.research-box table{min-width:650px}
.research-box th{position:static;background:var(--acc);padding:6px 8px}
.research-box td{padding:6px 8px}
.research-box tr:last-child td{background:var(--accbg);font-weight:600}
.consensus-tag{display:inline-block;padding:2px 6px;border-radius:6px;background:var(--accbg);color:var(--acc);font-weight:600}
.profile-cell{min-width:220px;white-space:normal}
.profile-line{font-size:12px;line-height:1.5;margin-bottom:4px}
.profile-line summary{cursor:pointer;white-space:normal}
.profile-sub{color:var(--muted);font-size:11px;white-space:normal;overflow-wrap:anywhere}
.profile-label{color:var(--acc);font-weight:600}
.direction-hit{color:var(--hit);font-weight:600}
.direction-miss{color:#991b1b;font-weight:600}
.full-tag{display:inline-block;margin-top:4px;padding:2px 5px;border-radius:5px;background:var(--accbg);color:var(--acc);font-weight:600;font-size:11px}
.profile-mobile{grid-column:1/-1}
.empty{padding:26px;text-align:center;color:var(--muted);background:var(--card);border:1px solid var(--line);border-radius:12px}
@media(max-width:959px){.tbl-box{display:none}.cards{display:flex}.wrap{padding:10px}}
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

.opselect{padding:6px;border:1px solid var(--line);border-radius:6px;background:white;color:var(--ink)}
#op-summary tr:last-child td{background:transparent;font-weight:400}
.op-tag{font-size:12px;color:#175681;padding:4px 0}
</style>
</head>
<body>
<div class="wrap">
  <div class="hdr">
    <div class="hdr-top">
      <h1>📈 İY/MS Sonuç &amp; Başarı Özeti</h1>
      <a class="back" href="./index.html">← Canlı Tarama</a>
    </div>
    <div class="stats" id="stats"></div>
    <div class="research">
      <h2>Açılış ±%5 · İki yönde dönüş</h2>
      <select id="op-kind" class="opselect"><option>Maç önü</option><option>Arşiv</option></select>
      <select id="op-model" class="opselect"><option value="-1">Tüm maçlar</option><option value="0">P5</option><option value="1">P8</option><option value="2">P10</option><option value="3">P10-Ayna</option><option value="4">P8 + P10-Ayna</option></select>
      <div class="research-box"><table><thead><tr><th>Model</th><th>Sinyal</th><th>Bekleyen</th><th>Biten</th><th>2/1</th><th>1/2</th><th>Dönüş / Biten</th><th>Oran</th></tr></thead><tbody id="op-summary"></tbody></table></div>
      <div class="note">Özet seçili gruptaki tüm sinyalleri kapsar. Model seçimi aşağıdaki listeyi süzer. Maç önü, başlama saatinden önceki kayıtları gösterir. Arşiv sonradan hesaplanır. Her iki dönüş yönü de isabet sayılır.</div>
    </div>
    <div class="research">
      <h2>Consensus &amp; Profil — yön bazlı performans</h2>
      <div class="research-box"><table><thead><tr><th>Strateji</th><th>Sinyal</th><th>Bekleyen</th><th>Doğru yön / sonuçlanan</th><th>2/1</th><th>1/2</th><th>Yön bazlı ROI*</th></tr></thead><tbody id="researchStats"></tbody></table></div>
      <div class="note" id="researchNote"></div>
    </div>
    <div class="note" id="note"></div>
    <div class="note">MS, MS+AÜ ve İY/MS %4 Distance değerleri kendi benzerlik havuzlarından alınır. D=0 en yeni benzer maçta ilgili sonucun gerçekleştiğini gösterir; – ilgili sonuç veya maç öncesi Distance kaydı yok demektir. Eski maçlar için sonradan Distance hesaplanmaz.</div>
  </div>
  <div class="ctrl">
    <input id="q" type="search" placeholder="Takım, lig, tarih veya kod ara...">
    <div class="chips" id="chips">
      <button class="chip on" data-f="all">Tümü</button>
      <button class="chip" data-f="hit">2/1-1/2 Gelen</button>
      <button class="chip" data-f="fin">Sonuçlanan</button>
      <button class="chip" data-f="alert">Alarm Olan</button>
      <button class="chip" data-f="iyms4pos">İY/MS %4 &gt; 0</button>
      <button class="chip" data-f="wait">Bekleyen</button>
      <button class="chip" data-f="cons4">4/4 Consensus</button>
      <button class="chip" data-f="profile">Profil Eşleşenler</button>
      <button class="chip" data-f="p4">Profil %4</button>
      <button class="chip" data-f="p5">Profil %5</button>
      <button class="chip" data-f="di744" title="P%5 yönü 2/1, DI ≥ 1, oran &lt; 25,00">P%5 DI · 7/44</button>
      <button class="chip" data-f="dual">Dual Profile</button>
      <button class="chip" data-f="full">Full Consensus + Dual Profile</button>
    </div>
  </div>
  <div class="tbl-box"><table><thead><tr>
    <th>Tarih</th><th>Saat</th><th>Kod</th><th>Maç</th><th>Kapanış MS</th><th>2,5 A/Ü</th>
    <th>MS (D 2/1 | D 1/2)</th><th>MS+AÜ (D 2/1 | D 1/2)</th><th>MS+AÜ+KG+İY</th><th>İY/MS %2</th><th>İY/MS %4 (D 2/1 | D 1/2)</th><th>Consensus</th><th>İY/MS Profil</th><th>Top</th><th>İY</th><th>MS Skor</th><th>İY/MS</th><th>Kaynak</th>
  </tr></thead><tbody id="tb"></tbody></table></div>
  <div class="cards" id="cards"></div>
</div>
<dialog id="op-dialog"><form method="dialog"><button>Kapat ×</button></form><div id="op-history"></div></dialog>
<script>
const M = __META__;
const R = __ROWS__;
let mode = "all";
const esc = s => String(s==null?"":s).replace(/&/g,"&amp;").replace(/</g,"&lt;").replace(/>/g,"&gt;").replace(/"/g,"&quot;");
function comparisonCell(base, d21, d12, date21, date12){
  if (base == null || base === "" || base === "–" || base === "-") return esc(base || "–");
  const a = d21 == null || d21 === "" || d21 === "–" ? "–" : String(d21);
  const b = d12 == null || d12 === "" || d12 === "–" ? "–" : String(d12);
  const title = [date21 ? "2/1 son: " + date21 : "", date12 ? "1/2 son: " + date12 : ""].filter(Boolean).join(" · ");
  return esc(base) + ' <span class="dist-sep">|</span> D 2/1:<span class="dist-red" title="' + esc(title) + '">' + esc(a) + '</span>' +
    ' <span class="dist-sep">|</span> D 1/2:<span class="dist-red" title="' + esc(title) + '">' + esc(b) + '</span>';
}

function hitMark(hit){
  if (hit === 1) return ' <span class="direction-hit" title="Tahmin edilen yön doğru">✓</span>';
  if (hit === 0) return ' <span class="direction-miss" title="Tahmin edilen yön yanlış">×</span>';
  return "";
}
function consensusCell(r){
  const c=r.consensus || {};
  if (!c.text) return "–";
  const title=Object.entries(c.votes || {}).map(([k,v])=>k+": "+v).join(" · ");
  const text='<span class="'+(r.consensus4?'consensus-tag':'')+'" title="'+esc(title)+'">'+esc(c.text)+'</span>';
  return text+hitMark(r.researchHits.cons4)+(r.full?'<div class="full-tag">Full + Dual'+hitMark(r.researchHits.full)+'</div>':"");
}
function profileCell(r){
  const p=r.profile || {};
  if (!p.matched) return esc(p.text || "–");
  const lines=Object.entries(p.tracks || {}).map(([band,t])=>{
    const st=(t.stats || {})[band] || {};
    const di=band==="5" && r.di5.text ? '<br><span class="profile-sub">'+esc(r.di5.text)+'</span>'+
      (r.di5.flag?'<br><b>7/44 · 2/1</b> '+(r.researchHits.di744===null?'Bekliyor':hitMark(r.researchHits.di744)):'') : '';
    const direction=t.direction || "Çelişkili/iki yönlü";
    const base=st.n+" | "+st.c21+"/"+st.c12+" | %"+Number(st.pct).toFixed(1);
    const all=Object.entries(t.stats || {}).map(([k,v])=>'<div>%'+esc(k)+': '+comparisonCell(v.n+" | "+v.c21+"/"+v.c12+" | %"+Number(v.pct).toFixed(1),v.d21,v.d12,v.date21,v.date12)+'</div>').join("");
    return '<details class="profile-line"><summary><span class="profile-label">P%'+esc(band)+' · '+esc(direction)+'</span> · '+esc(t.profile_id)+' · ±%'+esc(t.min_tolerance)+hitMark(r.researchHits["p"+band])+'<br>'+comparisonCell(base,st.d21,st.d12,st.date21,st.date12)+di+'</summary><div class="profile-sub">'+esc(t.label)+' · '+esc(t.reference_date)+' · '+esc(t.n_refs)+' profil<br>'+all+'<div>Versiyon: '+esc(p.version)+'</div></div></details>';
  });
  return lines.join("")+(p.status==="conflict"?'<span class="profile-sub">Yön çelişkisi</span>':"")+(r.dual?'<div class="full-tag">Dual Profile'+hitMark(r.researchHits.dual)+'</div>':"");
}
function scoreText(v){
  return v.finished ? v.hits+"/"+v.finished+" (%"+v.pct+")" : "—";
}
function roiText(v){
  return v.roiN ? (v.roi>0?"+":"")+"%"+v.roi+" (n="+v.roiN+")" : "—";
}
document.getElementById("researchStats").innerHTML = M.research.map(g =>
  '<tr><td>'+esc(g.title)+'</td><td>'+esc(g.all.signals)+'</td><td>'+esc(g.all.pending)+'</td><td title="Herhangi bir dönüş: '+esc(g.all.anyHits)+'">'+esc(scoreText(g.all))+'</td><td>'+esc(scoreText(g.d21))+'</td><td>'+esc(scoreText(g.d12))+'</td><td>'+esc(roiText(g.all))+'</td></tr>'
).join("");
document.getElementById("researchNote").textContent = "Doğru yön = önceden seçilen 2/1 veya 1/2 ile gerçekleşen sonucun aynı olması. "+M.researchSnapshots+" doğrulanmış maç öncesi snapshot. Eski kayıtlar, bekleyenler ve yönü belirsiz/çelişkili profiller yön başarı paydasına girmez. 7/44 yalnız maç öncesinde işaretlenmiş P%5 2/1, DI ≥ 1 ve oran < 25,00 kayıtlarını sayar. Full + Dual: 4/4, P%4 ve P%5 aynı yönde. *ROI: kaydedilmiş İY/MS oranı bulunan sonuçlanmış sinyallerde eşit birim başına teorik tarihsel getiri; n oran kapsamıdır.";

document.getElementById("stats").innerHTML = [
  ["Toplam Kayıt", M.total, ""],
  ["Sonuçlanan", M.finished, ""],
  ["Bekleyen", M.pending, ""],
  ["2/1 | 1/2", M.h21 + " | " + M.h12, ""],
  ["Genel Başarı", M.hAny + " (%" + M.pctAny + ")", M.hAny>0?"hit":""],
  ["Alarm Başarı", M.alertHit + "/" + M.alertFin + " (%" + M.alertPct + ")", M.alertHit>0?"al":""],
  ["İY/MS %4>0 Sinyal", M.iyms4Candidates, ""],
  ["İY/MS %4>0 Başarı", M.iyms4Hits + "/" + M.iyms4Finished + " (%" + M.iyms4Pct + ")", M.iyms4Hits>0?"hit":""],
].map(x => '<div class="st '+x[2]+'"><span>'+esc(x[0])+'</span><b>'+esc(x[1])+'</b></div>').join("");

document.getElementById("note").textContent = "Son kontrol: " + M.updated + " · " + M.sourceInfo + " · Kapanış oranları maç başlamadan önceki son taramadan kilitlenir.";

const labelsOpen = ['P5','P8','P10','P10-Ayna','P8 + P10-Ayna'];
function openingBlock(r){
  if(!r.opening) return '<span class="op-empty">Açılış kaydı yok</span>';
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
  const r=R.find(x=>x.rank===rank),o=r.opening,box=document.getElementById('op-dialog');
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



const opKind=document.getElementById("op-kind"), opModel=document.getElementById("op-model");
opKind.addEventListener("change",render);
opModel.addEventListener("change",render);
function opCaption(r){
 return '<div class="op-tag">🔵 Açılış ±%5'+(r.opening?' · '+esc(r.opening.kind)+' · '+esc(r.opening.time):'')+'</div>';
}
function render(){
  const index=Number(opModel.value);
  const selected=(r,i)=>r.opening && r.opening.kind===opKind.value && r.opening.flags[i]===true;
  document.getElementById("op-summary").innerHTML=labelsOpen.map((name,i)=>{
    const all=R.filter(r=>selected(r,i)), done=all.filter(r=>r.hit!==-1);
    const a=done.filter(r=>r.iyms==='2/1').length,b=done.filter(r=>r.iyms==='1/2').length;
    return '<tr>'+[name,all.length,all.length-done.length,done.length,a,b,(a+b)+'/'+done.length,done.length?'%'+(100*(a+b)/done.length).toFixed(2).replace('.',','):'–'].map(x=>'<td>'+x+'</td>').join('')+'</tr>';
  }).join('');

  const q = document.getElementById("q").value.trim().toLowerCase();
  const data = R.filter(r => {
    if(index>=0 && !selected(r,index)) return false;
    if (mode === "hit" && r.hit !== 1) return false;
    if (mode === "fin" && r.hit === -1) return false;
    if (mode === "alert" && r.alarm !== 1) return false;
    if (mode === "iyms4pos" && !r.iyms4Positive) return false;
    if (mode === "wait" && r.hit !== -1) return false;
    if (mode === "cons4" && !r.consensus4) return false;
    if (mode === "profile" && !r.profileMatched) return false;
    if (mode === "p4" && !r.profile4) return false;
    if (mode === "di744" && !r.di5.flag) return false;
    if (mode === "p5" && !r.profile5) return false;
    if (mode === "dual" && !r.dual) return false;
    if (mode === "full" && !r.full) return false;
    if (q && (r.match+" "+r.lig+" "+r.code+" "+r.date).toLowerCase().indexOf(q) === -1) return false;
    return true;
  });
  if (!data.length){
    document.getElementById("tb").innerHTML = '<tr><td colspan="18" style="text-align:center;padding:24px;color:#666">Kayıt yok.</td></tr>';
    document.getElementById("cards").innerHTML = '<div class="empty">Kayıt yok.</div>';
    return;
  }
  document.getElementById("tb").innerHTML = data.map(r => {
    const al = r.alarm ? '<span class="badge b-al">ALARM</span>' : "";
    const won = mode==="di744" ? r.researchHits.di744===1 : r.hit===1;
    const cls = (won?"hit ":"") + (r.alarm?"al":"");
    return '<tr class="op-row"><td colspan="4"><b>'+esc(r.match)+'</b>'+opCaption(r)+'</td><td colspan="14">'+openingBlock(r)+'</td></tr>'+
      '<tr class="'+cls+'">' +
      '<td>'+esc(r.date)+'</td><td>'+esc(r.time)+'</td><td>'+esc(r.code)+'</td>' +
      '<td><span class="op-current">🟠 Güncel</span><br><b>'+al+esc(r.match)+'</b></td><td>'+esc(r.kMs)+'</td><td>'+esc(r.kAu)+'</td>' +
      '<td>'+comparisonCell(r.msK, r.distance21, r.distance12, r.last21Date, r.last12Date)+'</td>' +
      '<td>'+comparisonCell(r.auK, r.auDistance21, r.auDistance12, r.auLast21Date, r.auLast12Date)+'</td><td>'+esc(r.comboK||"–")+'</td>' +
      '<td>'+esc(r.iyms2K||"–")+'</td>' +
      '<td>'+comparisonCell(r.iyms4K, r.iyms4Distance21, r.iyms4Distance12, r.iyms4Last21Date, r.iyms4Last12Date)+'</td>' +
      '<td>'+consensusCell(r)+'</td><td class="profile-cell">'+profileCell(r)+'</td>' +
      '<td><b>'+esc(r.top)+'</b></td>' +
      '<td>'+esc(r.iy||"–")+'</td><td>'+esc(r.ms||"–")+'</td><td><b>'+esc(r.iyms||"Bekliyor")+'</b></td>' +
      '<td>'+esc(r.src||"–")+'</td></tr>';
  }).join("");
  document.getElementById("cards").innerHTML = data.map(r => {
    const al = r.alarm ? '<span class="badge b-al">ALARM</span>' : "";
    const hit = mode==="di744" ? (r.researchHits.di744 ?? -1) : r.hit;
    const bd = hit===1 ? '<span class="badge b-hit">'+esc(r.iyms)+' ✓</span>' :
               (hit===0 ? '<span class="badge b-miss">'+esc(r.iyms)+'</span>' : '<span class="badge b-wait">Bekliyor</span>');
    const cls = (hit===1?"hit ":"") + (r.alarm?"al":"");
    return '<div class="card '+cls+'">' +
      '<div class="ct"><span>'+al+esc(r.match)+'</span>'+bd+'</div>' +
      '<div class="cm">'+esc(r.date)+' '+esc(r.time)+' · Kod '+esc(r.code)+(r.lig?' · '+esc(r.lig):'')+' · Kapanış: '+esc(r.kMs)+'</div>' +
      opCaption(r)+openingBlock(r)+'<div class="op-current">🟠 Güncel</div>'+
      '<div class="grid"><div><b>MS:</b> '+comparisonCell(r.msK, r.distance21, r.distance12, r.last21Date, r.last12Date)+'</div>' +
      '<div><b>MS+AÜ:</b> '+comparisonCell(r.auK, r.auDistance21, r.auDistance12, r.auLast21Date, r.auLast12Date)+'</div>' +
      '<div><b>MS+AÜ+KG+İY:</b> '+esc(r.comboK||"–")+'</div><div><b>İY/MS %2:</b> '+esc(r.iyms2K||"–")+'</div>' +
      '<div><b>İY/MS %4:</b> '+comparisonCell(r.iyms4K, r.iyms4Distance21, r.iyms4Distance12, r.iyms4Last21Date, r.iyms4Last12Date)+'</div>' +
      '<div class="profile-mobile"><b>Consensus:</b> '+consensusCell(r)+'</div>' +
      '<div class="profile-mobile"><b>İY/MS Profil:</b> '+profileCell(r)+'</div>' +
      '<div><b>Top:</b> '+esc(r.top)+'</div>' +
      '<div><b>Skor:</b> '+esc(r.iy||"–")+' / '+esc(r.ms||"–")+'</div></div>' +
      '</div>';
  }).join("");
}
document.getElementById("q").addEventListener("input", render);
document.querySelectorAll("#chips .chip").forEach(b => b.addEventListener("click", () => {
  document.querySelectorAll("#chips .chip").forEach(x => x.classList.remove("on"));
  b.classList.add("on"); mode = b.dataset.f; render();
}));
render();
</script>
</body>
</html>"""

    return template.replace("__META__", _safe_json(meta)).replace("__ROWS__", _safe_json(ui_rows))


# ── ANA AKIŞ ─────────────────────────────────────────────────────────────────
def _check_distances(row: Dict[str, Any]) -> None:
    """Havuzla çelişen eski mesafeleri ve tarihlerini kaldır. D=0 geçerlidir."""
    for prefix, comparison in (("", "MS_Kiyas"), ("IYMS4_", "IYMS_4_Kiyas"),
                               ("MS_AU_", "MS_AU_Kiyas"), ("MS_AU_KG_IY_", "MS_AU_KG_IY_Kiyas")):
        text = str(row.get(comparison) or "").strip()
        parsed = re.match(r"^(\d+)\s*\|\s*(\d+)\s*/\s*(\d+)", text)
        for idx, direction in enumerate(("21", "12"), 2):
            key = prefix + "Distance_" + direction
            if key not in row and key + "_Tarih" not in row:
                continue
            val = str(row.get(key, "")).strip()
            if (not re.fullmatch(r"[0-9]+", val) or text in ("–", "-")
                    or (parsed and (int(parsed[idx]) == 0 or int(val) >= int(parsed[1])))):
                row[key] = ""
                row[key + "_Tarih"] = ""


def main() -> None:
    now_tr = datetime.now(TR_TZ)
    now_str = now_tr.strftime("%Y-%m-%d %H:%M")

    scan_map = load_json_dict(SCAN_LOG_FILE)
    out_map = load_json_dict(OUT_JSON_FILE)

    # Merge new scan rows while preserving any previously matched final score.
    for k, rec in scan_map.items():
        prev = out_map.get(k, {})
        merged = {**prev, **rec}
        for keep_k in (
            "IY", "MS_Skor", "IY_MS_Sonuc", "Geldi_21", "Geldi_12",
            "Geldi_21_12", "Sonuc_Kaynak", "Sonuc_Saat",
        ):
            if prev.get(keep_k) not in (None, ""):
                merged[keep_k] = prev[keep_k]

        # {**prev, **rec} eksik anahtarları zaten korur. Açıkça boş
        # gönderilen Distance ve tarih eski bir havuzdan doldurulmamalı.
        for prefix, comparison in (("", "MS_Kiyas"), ("IYMS4_", "IYMS_4_Kiyas")):
            for direction in ("21", "12"):
                field = prefix + "Distance_" + direction
                if field in rec or prev.get(comparison) != rec.get(comparison, prev.get(comparison)):
                    merged[field] = rec.get(field, "")
                    merged[field + "_Tarih"] = rec.get(field + "_Tarih", "")
        _merge_extra_distances(prev, rec, merged)
        _merge_profile_snapshot(prev, rec, merged)
        out_map[k] = merged

    cutoff_date = (now_tr.date() - timedelta(days=MAX_LOOKBACK_DAYS)).strftime("%Y-%m-%d")

    pending_dates = sorted({
        str(r.get("Tarih", "")).strip()
        for r in out_map.values()
        if cutoff_date <= str(r.get("Tarih", "")).strip()
        and "/" not in str(r.get("IY_MS_Sonuc", ""))
    })

    query_dates = set()
    for d_str in pending_dates:
        try:
            dt = datetime.strptime(d_str, "%Y-%m-%d").date()
            query_dates.update({
                d_str,
                (dt + timedelta(days=1)).strftime("%Y-%m-%d"),
                (dt - timedelta(days=1)).strftime("%Y-%m-%d"),
            })
        except ValueError:
            continue

    latest_json_date = (now_tr.date() + timedelta(days=1)).strftime("%Y-%m-%d")
    # Include the day before the lookback boundary: find_match_result checks
    # adjacent dates to handle midnight/time-zone date differences.
    query_dates = sorted(d for d in query_dates if d <= latest_json_date)

    # First attempt: daily JSONs, which carry match codes and current final scores.
    candidates_by_date: Dict[str, List[Dict[str, Any]]] = {}
    veri_hits = 0
    for d_str in query_dates:
        found = load_veri_results_for_date(d_str)
        if found:
            candidates_by_date.setdefault(d_str, []).extend(found)
            veri_hits += len(found)

    updated_json = 0
    for k, rec in out_map.items():
        if "/" in str(rec.get("IY_MS_Sonuc", "")):
            continue
        d_str = str(rec.get("Tarih", "")).strip()
        if not (cutoff_date <= d_str <= latest_json_date):
            continue

        match = find_match_result(rec, candidates_by_date)
        if match:
            iyms, g21, g12, g_any = _calc_iyms(match.get("iy"), match.get("ms"))
            if iyms:
                rec.update({
                    "IY": match["iy"],
                    "MS_Skor": match["ms"],
                    "IY_MS_Sonuc": iyms,
                    "Geldi_21": g21,
                    "Geldi_12": g12,
                    "Geldi_21_12": g_any,
                    "Sonuc_Kaynak": match["src"],
                    "Sonuc_Saat": now_str,
                })
                updated_json += 1

    # Second attempt: archive fallback only for still-unresolved matches.
    still_pending_dates = set()
    for rec in out_map.values():
        d_str = str(rec.get("Tarih", "")).strip()
        if cutoff_date <= d_str <= latest_json_date and "/" not in str(rec.get("IY_MS_Sonuc", "")):
            try:
                dt = datetime.strptime(d_str, "%Y-%m-%d").date()
                still_pending_dates.update({
                    d_str,
                    (dt + timedelta(days=1)).strftime("%Y-%m-%d"),
                    (dt - timedelta(days=1)).strftime("%Y-%m-%d"),
                })
            except ValueError:
                continue

    arsiv_hits = 0
    updated_archive = 0
    if USE_ARCHIVE_FALLBACK and still_pending_dates:
        arsiv_by_date = load_archive_results(still_pending_dates)
        arsiv_hits = sum(len(v) for v in arsiv_by_date.values())

        for rec in out_map.values():
            if "/" in str(rec.get("IY_MS_Sonuc", "")):
                continue
            d_str = str(rec.get("Tarih", "")).strip()
            if not (cutoff_date <= d_str <= latest_json_date):
                continue

            match = find_match_result(rec, arsiv_by_date)
            if match:
                iyms, g21, g12, g_any = _calc_iyms(match.get("iy"), match.get("ms"))
                if iyms:
                    rec.update({
                        "IY": match["iy"],
                        "MS_Skor": match["ms"],
                        "IY_MS_Sonuc": iyms,
                        "Geldi_21": g21,
                        "Geldi_12": g12,
                        "Geldi_21_12": g_any,
                        "Sonuc_Kaynak": match["src"],
                        "Sonuc_Saat": now_str,
                    })
                    updated_archive += 1

    # Yerel arşiv yalnızca kesinleşen ve kod/tarih eşleşen skorları tamamlar.
    local_scores = _opening_db()
    updated_local = 0
    for rec in out_map.values():
        if rec.get("IY_MS_Sonuc") in _VALID_RESULTS:
            continue
        entry = local_scores.get(str(rec.get("Kod","")))
        if not entry or entry["day"] != rec.get("Tarih") or entry["day"] > now_str[:10]:
            continue
        ht, ft = _parse_score_pair(entry.get("ht")), _parse_score_pair(entry.get("ft"))
        if not ht or not ft or any(a>b for a,b in zip(ht,ft)):
            continue
        iy, ms = _fmt_score(ht), _fmt_score(ft)
        value, a, b, hit = _calc_iyms(iy,ms)
        if value:
            rec.update(IY=iy, MS_Skor=ms, IY_MS_Sonuc=value, Geldi_21=a,
                       Geldi_12=b, Geldi_21_12=hit, Sonuc_Kaynak="Yerel açılış arşivi",
                       Sonuc_Saat=now_str)
            updated_local += 1
    updated = updated_json + updated_archive + updated_local
    print(f"Yerel arşivden tamamlanan skor: {updated_local}")
    rows = sorted(
        out_map.values(),
        key=lambda r: (
            str(r.get("Tarih", "")),
            str(r.get("Saat", "")),
            str(r.get("Maç", "")),
        ),
        reverse=True,
    )

    # Türetilmiş yön sonuçları, skor eşleştirmesi bittikten sonra hesaplanır.
    for r in rows:
        _check_distances(r)
        _add_profile_results(r)
    _track_openings(rows, now_tr)
    save_json_atomic(OUT_JSON_FILE, out_map)
    save_csv(OUT_CSV_FILE, rows)

    combo_records = sum(1 for r in rows if str(r.get("MS_AU_KG_IY_Kiyas", "")).strip() not in ("", "–", "-"))
    iyms4_positive_records = sum(1 for r in rows if _is_iyms4_positive(r))
    distance21_records = sum(1 for r in rows if r.get("Distance_21") not in (None, ""))
    distance12_records = sum(1 for r in rows if r.get("Distance_12") not in (None, ""))
    iyms4_distance21_records = sum(1 for r in rows if r.get("IYMS4_Distance_21") not in (None, ""))
    iyms4_distance12_records = sum(1 for r in rows if r.get("IYMS4_Distance_12") not in (None, ""))
    src_info = (
        f"veri JSON skor adayı: {veri_hits} · "
        f"arşiv skor adayı: {arsiv_hits} · "
        f"JSON eşleşen: {updated_json} · arşiv eşleşen: {updated_archive} · "
        f"MS+AÜ+KG+İY verisi olan kayıt: {combo_records} · "
        f"İY/MS %4>0 sinyal: {iyms4_positive_records} · "
        f"MS Distance 2/1: {distance21_records} · MS Distance 1/2: {distance12_records} · "
        f"İY/MS %4 Distance 2/1: {iyms4_distance21_records} · İY/MS %4 Distance 1/2: {iyms4_distance12_records}"
    )
    html_out = build_results_html(now_tr, rows, src_info)
    parent = os.path.dirname(RESULTS_HTML_FILE)
    if parent:
        os.makedirs(parent, exist_ok=True)
    with open(RESULTS_HTML_FILE, "w", encoding="utf-8") as f:
        f.write(html_out)

    finished_count = sum(1 for r in rows if "/" in str(r.get("IY_MS_Sonuc", "")))
    pending_count = len(rows) - finished_count
    hit21 = sum(1 for r in rows if r.get("Geldi_21") == 1)
    hit12 = sum(1 for r in rows if r.get("Geldi_12") == 1)

    print("\n──────── İY/MS SONUÇ TAKİP ÖZETİ ────────")
    print(f"Kayıt toplamı       : {len(rows):,}")
    print(f"Sonuçlanan          : {finished_count:,}")
    print(f"Bekleyen            : {pending_count:,}")
    print(f"Gerçekleşen 2/1     : {hit21:,}")
    print(f"Gerçekleşen 1/2     : {hit12:,}")
    print(f"Günlük JSON aday    : {veri_hits:,}")
    print(f"Arşiv sonuç adayı   : {arsiv_hits:,}")
    print(f"JSON eşleşen        : {updated_json:,}")
    print(f"Arşiv eşleşen       : {updated_archive:,}")
    print(f"Yeni eşleşen toplam : {updated:,}")
    for group in _research_summary(rows, [_profile_view(r) for r in rows]):
        v = group["all"]
        pct = f"%{v['pct']:.1f}" if v["pct"] is not None else "–"
        print(f"{group['title']}: {v['hits']}/{v['finished']} ({pct}) | sinyal {v['signals']} | bekleyen {v['pending']}")
    print(f"JSON çıktı          : {OUT_JSON_FILE}")
    print(f"CSV çıktı           : {OUT_CSV_FILE}")
    print(f"HTML çıktı          : {RESULTS_HTML_FILE}")
    print("────────────────────────────────────────\n")


if __name__ == "__main__":
    main()
