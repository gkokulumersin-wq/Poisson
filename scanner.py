import sys
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

import difflib
import html
import json
import math
import os
import re
import time
import unicodedata
from datetime import datetime, timedelta
from zoneinfo import ZoneInfo

import numpy as np
import pandas as pd
import requests
from scipy.stats import poisson
from sklearn.neighbors import NearestNeighbors
from sklearn.preprocessing import StandardScaler

# ==============================================================================
# 1. AYARLAR (Environment variable ile workflow'dan ezilebilir)
# ==============================================================================
GITHUB_JSON_URL     = os.getenv("GITHUB_JSON_URL", "https://raw.githubusercontent.com/teador612/sistem2/main/data/matches.json")
TELEGRAM_BOT_TOKEN  = os.getenv("TELEGRAM_BOT_TOKEN", "").strip()
TELEGRAM_CHAT_ID    = os.getenv("TELEGRAM_CHAT_ID", "").strip()
NUM_DAYS            = int(os.getenv("NUM_DAYS", "4"))
FORCE_SEND          = os.getenv("FORCE_SEND", "false").lower() == "true"
EXCLUDE_YOUTH       = os.getenv("EXCLUDE_YOUTH", "false").lower() == "true"
INCLUDE_WATCH_LIST  = os.getenv("INCLUDE_WATCH_LIST", "true").lower() == "true"
INCLUDE_MASA1_NN    = os.getenv("INCLUDE_MASA1_NN", "false").lower() == "true"
STATE_FILE          = os.getenv("STATE_FILE", "state.json")

# Backtest ile sabitlenen eşikler (Sadece Poisson v2)
POIS_MIN_SINGLE     = 3.5
MIN_PLAY_ODD        = 19.00
MIN_NESINE_NEAR     = 18.00  # iddaa.com farkıyla ~19.00'a çıkabilecek alt sınır

# GKOK 2H-Surge + π-ASAL v2 sabitleri
PI_DIGITS_COUNT     = 30000
GOLD_SURGE_MIN      = 1.220
SURGE_CORE_MAX      = 1.350
SURGE_WIDE_MAX      = 1.405
MAX_FAV_ODD         = 4.60
MIN_REV_ODD         = 19.00
SNIPER_MAX_UNDERDOG = 6.80
SNIPER_MIN_REV_ODD  = 24.45
PI_EARLY_LIMIT      = 12000

TR_TZ    = ZoneInfo("Europe/Istanbul")
ORDER_9  = ["1/1", "1/X", "1/2", "X/1", "X/X", "X/2", "2/1", "2/X", "2/2"]
YOUTH_RE = re.compile(r"U18|U19|U20|U21|U23|GENÇ|YOUTH", re.IGNORECASE)

# ==============================================================================
# 2. YARDIMCI FONKSİYONLAR
# ==============================================================================
def parse_odd(val):
    if val is None or isinstance(val, bool):
        return None
    if isinstance(val, float) and not math.isfinite(val):
        return None
    if val in ("", 0, "0"):
        return None
    try:
        n = float(str(val).replace(",", "."))
        return n if (math.isfinite(n) and n > 1.0) else None
    except Exception:
        return None

def parse_int_score(val):
    if val is None or isinstance(val, bool):
        return None
    s = str(val).strip()
    return int(s) if s.isdigit() else None

def date_key(val):
    if not val:
        return ""
    s = str(val).strip()
    m = re.match(r"^(\d{4})[-/](\d{2})[-/](\d{2})", s)
    if m:
        return f"{m.group(1)}-{m.group(2)}-{m.group(3)}"
    m = re.match(r"^(\d{2})[./-](\d{2})[./-](\d{4})", s)
    if m:
        return f"{m.group(3)}-{m.group(2)}-{m.group(1)}"
    return s[:10]

def fetch_fresh_matches(url):
    sep = "&" if "?" in url else "?"
    resp = requests.get(f"{url}{sep}t={int(time.time())}", headers={"Cache-Control": "no-cache"}, timeout=30)
    resp.raise_for_status()
    raw = resp.json()
    return (raw["matches"] if isinstance(raw, dict) else raw), (raw.get("updatedAt", "-") if isinstance(raw, dict) else "-")

def batch_poisson_9_htft(ms1, msX, ms2, u25, a25, iy15u, iy15a, max_g=10):
    ms1, msX, ms2 = np.asarray(ms1, float), np.asarray(msX, float), np.asarray(ms2, float)
    u25, a25 = np.asarray(u25, float), np.asarray(a25, float)
    iy15u, iy15a = np.asarray(iy15u, float), np.asarray(iy15a, float)
    n = len(ms1)
    if n == 0:
        return np.zeros((0, 9))

    p_u25 = (1.0 / u25) / ((1.0 / u25) + (1.0 / a25))
    lo, hi = np.full(n, 0.4), np.full(n, 6.5)
    for _ in range(30):
        mid = 0.5 * (lo + hi)
        cdf = 1.0 - np.exp(-mid) * (1.0 + mid + 0.5 * mid * mid)
        lo, hi = np.where(cdf < p_u25, mid, lo), np.where(cdf < p_u25, hi, mid)
    lam_tot = 0.5 * (lo + hi)

    ms_sum = (1.0 / ms1) + (1.0 / msX) + (1.0 / ms2)
    target_diff = ((1.0 / ms1) - (1.0 / ms2)) / ms_sum
    lo_s, hi_s = np.full(n, 0.12), np.full(n, 0.88)
    g12 = np.arange(12)
    tril_m = np.tril(np.ones((12, 12), bool), -1)
    triu_m = np.triu(np.ones((12, 12), bool), 1)
    for _ in range(25):
        s = 0.5 * (lo_s + hi_s)
        diff = np.empty(n)
        for st in range(0, n, 2500):
            en = min(st + 2500, n)
            ph = poisson.pmf(g12[None, :], (lam_tot[st:en] * s[st:en])[:, None])
            pa = poisson.pmf(g12[None, :], (lam_tot[st:en] * (1.0 - s[st:en]))[:, None])
            mat = ph[:, :, None] * pa[:, None, :]
            diff[st:en] = mat[:, tril_m].sum(axis=1) - mat[:, triu_m].sum(axis=1)
        lo_s, hi_s = np.where(diff < target_diff, s, lo_s), np.where(diff < target_diff, hi_s, s)
    s = 0.5 * (lo_s + hi_s)
    lam_h, lam_a = lam_tot * s, lam_tot * (1.0 - s)

    has_iy = np.isfinite(iy15u) & np.isfinite(iy15a) & (iy15u > 1.0) & (iy15a > 1.0)
    u_s, a_s = np.where(has_iy, iy15u, 2.0), np.where(has_iy, iy15a, 2.0)
    p_iy = (1.0 / u_s) / ((1.0 / u_s) + (1.0 / a_s))
    lo_h, hi_h = np.full(n, 0.25), np.full(n, 0.65)
    for _ in range(25):
        hs = 0.5 * (lo_h + hi_h)
        lt1 = lam_tot * hs
        cdf2 = 1.0 - np.exp(-lt1) * (1.0 + lt1)
        lo_h, hi_h = np.where(cdf2 < p_iy, hs, lo_h), np.where(cdf2 < p_iy, hi_h, hs)
    ht_share = np.where(has_iy, 0.5 * (lo_h + hi_h), 0.43)
    lh1, la1, lh2, la2 = lam_h * ht_share, lam_a * ht_share, lam_h * (1.0 - ht_share), lam_a * (1.0 - ht_share)

    g = np.arange(max_g + 1)
    n_d = 2 * max_g + 1
    d_vals = np.arange(-max_g, max_g + 1)
    d1_g, d2_g = np.meshgrid(d_vals, d_vals, indexing="ij")
    d_sum = d1_g + d2_g
    masks = np.stack([
        (d1_g > 0) & (d_sum > 0),  (d1_g > 0) & (d_sum == 0),  (d1_g > 0) & (d_sum < 0),
        (d1_g == 0) & (d_sum > 0), (d1_g == 0) & (d_sum == 0), (d1_g == 0) & (d_sum < 0),
        (d1_g < 0) & (d_sum > 0),  (d1_g < 0) & (d_sum == 0),  (d1_g < 0) & (d_sum < 0),
    ], axis=0).reshape(9, -1).astype(float)

    out = np.zeros((n, 9))
    for st in range(0, n, 2000):
        en = min(st + 2000, n)
        m = en - st
        m1 = poisson.pmf(g[None, :], lh1[st:en, None])[:, :, None] * poisson.pmf(g[None, :], la1[st:en, None])[:, None, :]
        m2 = poisson.pmf(g[None, :], lh2[st:en, None])[:, :, None] * poisson.pmf(g[None, :], la2[st:en, None])[:, None, :]
        pd1, pd2 = np.zeros((m, n_d)), np.zeros((m, n_d))
        for d in range(-max_g, max_g + 1):
            pd1[:, d + max_g] = np.diagonal(m1, offset=-d, axis1=1, axis2=2).sum(axis=1)
            pd2[:, d + max_g] = np.diagonal(m2, offset=-d, axis1=1, axis2=2).sum(axis=1)
        out[st:en] = (pd1[:, :, None] * pd2[:, None, :]).reshape(m, -1) @ masks.T

    tot = out.sum(axis=1, keepdims=True)
    return (out / np.where(tot > 0, tot, 1.0)) * 100.0

def build_pi_and_primes(n_digits=30000):
    scale = 10 ** (n_digits + 20)
    def arccot(x):
        x2, total, term, k = x * x, scale // x, scale // x, 1
        while term > 0:
            term //= x2
            total += (-term // (2 * k + 1)) if (k & 1) else (term // (2 * k + 1))
            k += 1
        return total
    pi_str = str(4 * (12 * arccot(18) + 8 * arccot(57) - 5 * arccot(239)))[1 : n_digits + 1]
    sieve = np.ones(n_digits + 1, dtype=bool)
    sieve[:2] = False
    for i in range(2, int(n_digits ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i :: i] = False
    return pi_str, sieve

def _team_flags(s):
    raw = str(s or "").replace("İ", "i").replace("I", "i").replace("ı", "i")
    raw = unicodedata.normalize("NFKD", raw).encode("ascii", "ignore").decode("ascii").lower()
    is_fem = bool(re.search(r"\(\s*k\s*\)|\b(kadin|women|femenino|fem)\b", raw))
    cleaned = re.sub(r"\bwillem\s+ii\b", "willem", raw)
    is_res = bool(re.search(r"\(\s*[bc]\s*\)|\b(ii|iii|u18|u19|u20|u21|u23|jong|reserves?)\b|\s[bc]\s*$", cleaned))
    return is_fem, is_res

def _norm_team(s):
    s = str(s or "").replace("İ", "i").replace("I", "i").replace("ı", "i")
    s = unicodedata.normalize("NFKD", s).encode("ascii", "ignore").decode("ascii").lower()
    s = re.sub(r"[^a-z0-9\s]", " ", s)
    drop = {"fc","cf","sc","ac","as","us","fk","sk","rk","rkc","nac","afc","cd","ud","sd","ad","ss","cfr","rsc","rfc","sv","ts","bk","vv","v"}
    rep = {"utd":"united","man":"manchester","ath":"athletic","atl":"atletico","st":"saint"}
    return " ".join(rep.get(t, t) for t in s.split() if t not in drop).strip()

def _name_sim(a, b):
    if not a or not b:
        return 0.0
    r = difflib.SequenceMatcher(None, a, b).ratio()
    return max(r, 0.85) if (min(len(a), len(b)) >= 4 and (a in b or b in a)) else r

def _pair_sim(match_str, nh, na):
    parts = str(match_str).split(" - ")
    jh, ja = parts[0].strip(), parts[-1].strip()
    if _team_flags(jh) != _team_flags(nh) or _team_flags(ja) != _team_flags(na):
        return 0.0
    return (_name_sim(_norm_team(jh), _norm_team(nh)) + _name_sim(_norm_team(ja), _norm_team(na))) / 2.0

def fetch_nesine_htft_bulletin():
    url = "https://cdnbulten.nesine.com/api/bulten/getprebultenfull"
    headers = {"User-Agent": "Mozilla/5.0", "Referer": "https://www.nesine.com/iddaa/futbol"}
    by_code, events, ea, last_err = {}, [], [], ""
    for attempt in range(3):
        try:
            resp = requests.get(url, headers=headers, timeout=25)
            if resp.status_code != 200:
                last_err = f"HTTP {resp.status_code}"
                time.sleep(2)
                continue
            ea = resp.json().get("sg", {}).get("EA", [])
            if ea:
                break
            last_err = "Boş EA listesi"
            time.sleep(2)
        except Exception as e:
            last_err = str(e)
            time.sleep(2)
    if not ea:
        return by_code, events, (last_err or "Bilinmeyen hata")
    for ev in ea:
        if ev.get("TYPE") != 1:
            continue
        h, a = str(ev.get("HN", "")).strip(), str(ev.get("AN", "")).strip()
        if not h or not a:
            continue
        code = str(ev.get("C", "")).strip()
        esd = ev.get("ESD", 0)
        ko = datetime.fromtimestamp(esd / 1000.0, tz=TR_TZ) if esd > 0 else None
        odds9 = None
        for m in ev.get("MA", []):
            if m.get("MTID") == 5 or (m.get("MST") == 90 and len(m.get("OCA", [])) == 9):
                oc = sorted(m.get("OCA", []), key=lambda x: x.get("N", 0))
                if len(oc) == 9:
                    vals = [parse_odd(x.get("O")) for x in oc]
                    if all(vals):
                        odds9 = vals
                break
        if odds9:
            rec = {"code": code, "home": h, "away": a, "hn": _norm_team(h), "an": _norm_team(a),
                   "fh": _team_flags(h), "fa": _team_flags(a), "ko": ko, "odds9": odds9}
            if code:
                by_code[code] = rec
            events.append(rec)
    return by_code, events, ""

def match_nesine_event(code, match_str, j_date_str, by_code, events):
    try:
        j_dt = datetime.strptime(j_date_str, "%Y-%m-%d").date()
    except Exception:
        j_dt = None
    if code in by_code and _pair_sim(match_str, by_code[code]["home"], by_code[code]["away"]) >= 0.35:
        return by_code[code]
    parts = str(match_str).split(" - ")
    jh, ja = parts[0].strip(), parts[-1].strip()
    jhn, jan = _norm_team(jh), _norm_team(ja)
    jhf, jaf = _team_flags(jh), _team_flags(ja)
    best, best_sc = None, 0.0
    for ev in events:
        if ev["fh"] != jhf or ev["fa"] != jaf:
            continue
        bonus = 0.0
        if j_dt and ev["ko"]:
            dd = abs((ev["ko"].date() - j_dt).days)
            if dd > 1:
                continue
            if dd == 0:
                bonus = 0.04
        sh, sa = _name_sim(jhn, ev["hn"]), _name_sim(jan, ev["an"])
        if sh < 0.50 or sa < 0.50:
            continue
        sc = (sh + sa) / 2.0 + bonus
        if sc > best_sc:
            best_sc, best = sc, ev
    return best if best_sc >= 0.62 else None

def analyze_masa_kilit(odds9, pi_str, sieve):
    if odds9 is None or len(odds9) != 9:
        return None, "-", -1, "·", "-", 99
    o11, _, o12, ox1, _, ox2, o21, _, o22 = odds9
    min_surge = min(ox1 / o11, ox2 / o22)
    surge_dir = "1/2" if o12 <= o21 else "2/1"
    sig4 = f"{int(round(o12)) % 100:02d}{int(round(o21)) % 100:02d}"
    idx = pi_str.find(sig4)
    k_pi = (idx + 1) if idx != -1 else -1
    is_prime = bool(sieve[k_pi]) if 0 < k_pi < len(sieve) else False
    asal_lbl = "🔑" if is_prime else "·"
    if min(o11, o22) > MAX_FAV_ODD or min(o12, o21) < MIN_REV_ODD or min_surge > SURGE_WIDE_MAX:
        return round(min_surge, 3), surge_dir, k_pi, asal_lbl, "-", 99
    is_core = min_surge <= SURGE_CORE_MAX
    is_gold = GOLD_SURGE_MIN <= min_surge <= SURGE_CORE_MAX
    is_snip = is_gold and max(o11, o22) <= SNIPER_MAX_UNDERDOG and min(o12, o21) >= SNIPER_MIN_REV_ODD
    if is_prime:
        star = "★" if k_pi <= PI_EARLY_LIMIT else ""
        return (round(min_surge, 3), surge_dir, k_pi, asal_lbl,
                f"MASA 0A{star}" if is_core else f"MASA 0B{star}",
                0 if is_core else 1)
    if is_snip:
        return round(min_surge, 3), surge_dir, k_pi, asal_lbl, "MASA 1", 2
    if is_gold:
        return round(min_surge, 3), surge_dir, k_pi, asal_lbl, "MASA 2", 3
    return round(min_surge, 3), surge_dir, k_pi, asal_lbl, "MASA 3", 4

def load_state(path, today_str):
    if not os.path.exists(path):
        return {"sent": {}}
    try:
        with open(path, "r", encoding="utf-8") as f:
            data = json.load(f)
        sent = data.get("sent", {}) if isinstance(data, dict) else {}
    except Exception:
        sent = {}
    cutoff = (datetime.strptime(today_str, "%Y-%m-%d") - timedelta(days=3)).strftime("%Y-%m-%d")
    cleaned = {k: v for k, v in sent.items() if k[:10] >= cutoff}
    return {"sent": cleaned}

def save_state(path, state):
    with open(path, "w", encoding="utf-8") as f:
        json.dump(state, f, ensure_ascii=False, indent=2, sort_keys=True)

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

def format_row(r):
    tag_masa = f" | {r['masa']}" if r["masa"] != "-" else ""
    tag_pi   = f" | k_π={r['k_pi']}{r['asal']}" if r["k_pi"] > 0 and r["asal"] == "🔑" else (f" | k_π={r['k_pi']}" if r["k_pi"] > 0 else "")
    tag_s    = f" | S:{r['surge']:.3f}" if r["surge"] is not None else ""
    return (
        f"• <b>{html.escape(r['match'])}</b> ({html.escape(r['day'])} {html.escape(r['time'])} · {html.escape(r['league'])})\n"
        f"  {html.escape(r['hamle'])} | Pois: <b>%{r['y_pct']:.2f}</b> ({r['p_dir']}) | NN: <b>{r['nn']}</b> | N: <b>{r['y_odd']:.2f}</b>{html.escape(tag_s)}{html.escape(tag_pi)}{html.escape(tag_masa)}\n"
        f"  {html.escape(r['uyum'])}"
    )

# ==============================================================================
# 3. ANA AKIŞ
# ==============================================================================
def main():
    now_tr = datetime.now(TR_TZ)
    today_str = now_tr.strftime("%Y-%m-%d")
    print(f"⏳ Tarama başladı: {now_tr.strftime('%d.%m.%Y %H:%M')} TR")

    pi_str, prime_sieve = build_pi_and_primes(PI_DIGITS_COUNT)
    raw_matches, updated_at = fetch_fresh_matches(GITHUB_JSON_URL)
    nes_by_code, nes_events, nes_err = fetch_nesine_htft_bulletin()
    print(f"🔗 Nesine aktif İY/MS maç sayısı: {len(nes_events)}" + (f" (hata: {nes_err})" if nes_err else ""))

    if not nes_events:
        if FORCE_SEND:
            send_telegram_html(
                f"⚠️ <b>GKOK v4 Uyarı</b> ({now_tr.strftime('%d.%m %H:%M')})\n"
                f"Nesine İY/MS bülteni alınamadı: <code>{html.escape(nes_err)}</code>\n"
                f"(GitHub Actions IP kısıtı olabilir.)"
            )
        return

    rows = []
    for m in raw_matches:
        oo, co = (m.get("openingOdds") or {}), (m.get("currentOdds") or (m.get("openingOdds") or {}))
        ms1, msX, ms2 = parse_odd(oo.get("ms1")), parse_odd(oo.get("msX")), parse_odd(oo.get("ms2"))
        u25, a25 = parse_odd(oo.get("au25Ust")), parse_odd(oo.get("au25Alt"))
        kgv, kgy = parse_odd(oo.get("kgVar")), parse_odd(oo.get("kgYok"))
        if not all([ms1, msX, ms2, u25, a25, kgv, kgy]):
            continue
        sc = m.get("score") if isinstance(m.get("score"), dict) else {}
        ht = m.get("halfTimeScore") if isinstance(m.get("halfTimeScore"), dict) else {}
        ft_h, ft_a = parse_int_score(sc.get("home")), parse_int_score(sc.get("away"))
        ht_h, ht_a = parse_int_score(ht.get("home")), parse_int_score(ht.get("away"))
        fin = (None not in (ft_h, ft_a, ht_h, ht_a) and ft_h >= ht_h and ft_a >= ht_a)
        ht_ft_idx = -1
        if fin:
            ht_r = "1" if ht_h > ht_a else ("X" if ht_h == ht_a else "2")
            ft_r = "1" if ft_h > ft_a else ("X" if ft_h == ft_a else "2")
            ht_ft_idx = ORDER_9.index(f"{ht_r}/{ft_r}")
        ms_sum = (1.0 / ms1) + (1.0 / msX) + (1.0 / ms2)
        rows.append({
            "code": str(m.get("code", "")).strip(),
            "date": date_key(m.get("date")),
            "time": str(m.get("time", "")),
            "league": str(m.get("league", "")),
            "match": f"{m.get('home')} - {m.get('away')}",
            "fin": fin, "ht_ft_idx": ht_ft_idx,
            "ms1": ms1, "msX": msX, "ms2": ms2, "u25": u25, "a25": a25,
            "iy15u": parse_odd(oo.get("iy15Ust")), "iy15a": parse_odd(oo.get("iy15Alt")),
            "odd_12": parse_odd(co.get("iyMs12")) or parse_odd(oo.get("iyMs12")),
            "odd_21": parse_odd(co.get("iyMs21")) or parse_odd(oo.get("iyMs21")),
            "f_ms1": (1.0 / ms1) / ms_sum, "f_msX": (1.0 / msX) / ms_sum,
            "f_u25": (1.0 / u25) / ((1.0 / u25) + (1.0 / a25)),
            "f_kgv": (1.0 / kgv) / ((1.0 / kgv) + (1.0 / kgy)),
            "vig25": ((1.0 / u25) + (1.0 / a25) - 1.0) * 100.0,
        })

    df_all = pd.DataFrame(rows)
    hist = df_all[df_all["fin"]].sort_values(["date", "time", "code"]).reset_index(drop=True)
    fcols = ["f_ms1", "f_msX", "f_u25", "f_kgv", "vig25"]

    target_days = [(now_tr + timedelta(days=d)).strftime("%Y-%m-%d") for d in range(NUM_DAYS)]
    day_lbl = {d: ("BUGÜN" if i == 0 else ("YARIN" if i == 1 else d[5:])) for i, d in enumerate(target_days)}
    curr = df_all[(~df_all["fin"]) & (df_all["date"].isin(target_days))].copy().reset_index(drop=True)
    print(f"GitHub: {updated_at} | Havuz: {len(hist):,} | Aday bülten: {len(curr)}")
    if curr.empty:
        return

    scaler = StandardScaler()
    nn_disp = NearestNeighbors(n_neighbors=min(120, len(hist)), metric="euclidean").fit(scaler.fit_transform(hist[fcols].values))
    _, idxs = nn_disp.kneighbors(scaler.transform(curr[fcols].values))
    y_h = hist["ht_ft_idx"].values
    p_pois_c = batch_poisson_9_htft(curr["ms1"], curr["msX"], curr["ms2"], curr["u25"], curr["a25"], curr["iy15u"], curr["iy15a"])

    candidates = []
    for i, (_, r) in enumerate(curr.iterrows()):
        if EXCLUDE_YOUTH and YOUTH_RE.search(r["league"]):
            continue
        ev_nes = match_nesine_event(r["code"], r["match"], r["date"], nes_by_code, nes_events)
        if ev_nes is None:
            continue  # Sadece Nesine'de İY/MS açık maçlar

        # Başlamış maçları atla
        if ev_nes["ko"] is not None and ev_nes["ko"] <= now_tr:
            continue
        if ev_nes["ko"] is None and r["time"]:
            try:
                ko_fb = datetime.strptime(f"{r['date']} {r['time'][:5]}", "%Y-%m-%d %H:%M").replace(tzinfo=TR_TZ)
                if ko_fb <= now_tr:
                    continue
            except ValueError:
                pass

        c12, c21 = int((y_h[idxs[i]] == 2).sum()), int((y_h[idxs[i]] == 6).sum())
        p12, p21 = float(p_pois_c[i, 2]), float(p_pois_c[i, 6])
        p_dir = "1/2" if p12 >= p21 else "2/1"
        y_pct = max(p12, p21)
        y_nn, opp_nn = (c12, c21) if p_dir == "1/2" else (c21, c12)

        o12, o21 = ev_nes["odds9"][2], ev_nes["odds9"][6]
        y_odd = o12 if p_dir == "1/2" else o21
        surge_val, surge_dir, k_pi, asal_lbl, masa_lbl, m_rk = analyze_masa_kilit(ev_nes["odds9"], pi_str, prime_sieve)

        if not (y_pct >= POIS_MIN_SINGLE or m_rk <= 2):
            continue

        has_p_sig   = (y_pct >= POIS_MIN_SINGLE)
        has_odd_ok  = (y_odd is not None and y_odd >= MIN_PLAY_ODD)
        has_iddaa   = (y_odd is not None and MIN_NESINE_NEAR <= y_odd < MIN_PLAY_ODD)
        has_nn_lean = (y_nn >= 7 and y_nn >= opp_nn * 2)
        is_surge_ok = (surge_val is not None and surge_val <= SURGE_WIDE_MAX)
        is_prime_k  = (asal_lbl == "🔑")
        is_neutral  = (abs(p12 - p21) < 0.40)
        same_dir    = (surge_dir != "-") and (p_dir == surge_dir)

        if m_rk <= 2:
            if is_neutral:
                uyum = f"≈ NÖTR (S:{surge_dir})"
            elif same_dir:
                uyum = f"🎯 TAM UYUM ({surge_dir})" if (has_p_sig and has_odd_ok) else f"✅ YÖN UYUM ({surge_dir})"
            else:
                uyum = f"↔️ TERS (P:{p_dir}/S:{surge_dir})"
        elif m_rk <= 4:
            uyum = f"≈ NÖTR (S:{surge_dir})" if is_neutral else (f"○ Aynı ({surge_dir})" if same_dir else f"↔️ TERS (P:{p_dir}/S:{surge_dir})")
        else:
            uyum = "≈ NÖTR" if is_neutral else (f"· Aynı ({surge_dir})" if same_dir else f"· Ters (P:{p_dir}/S:{surge_dir})")

        if m_rk <= 2 and has_p_sig and has_odd_ok and same_dir and not is_neutral:
            hamle, sort_rk = f"★ OYNA {p_dir} (Tam)", 0
        elif has_p_sig and has_odd_ok and has_nn_lean and m_rk <= 3 and same_dir:
            hamle, sort_rk = f"★ OYNA {p_dir} (P+NN+Masa)", 1
        elif has_p_sig and has_iddaa and has_nn_lean and same_dir and not is_neutral:
            hamle, sort_rk = (f"★ İDDAA {p_dir} (P+NN+Geo)", 2) if (is_surge_ok or is_prime_k) else (f"★ İDDAA {p_dir} (P+NN)", 3)
        elif has_p_sig and has_odd_ok:
            hamle, sort_rk = (f"OYNA {p_dir} (P+NN)" if has_nn_lean else f"OYNA {p_dir} (P)"), 4
        elif m_rk <= 1:
            if same_dir and not is_neutral and has_nn_lean:
                hamle, sort_rk = f"◆ {surge_dir} (Asal+NN)", 5
            elif same_dir and not is_neutral:
                hamle, sort_rk = f"◆ {surge_dir} (Asal Masa)", 5
            elif is_neutral:
                hamle, sort_rk = f"İzle {surge_dir} (Nötr)", 6
            else:
                continue
        elif has_p_sig and has_iddaa and (is_surge_ok or is_prime_k):
            hamle, sort_rk = (f"İzle {p_dir} (İddaa+Geo)" if is_surge_ok else f"İzle {p_dir} (İddaa+Asal)"), 6
        elif m_rk == 2 and same_dir and not is_neutral and y_nn >= 5:
            hamle, sort_rk = f"İzle {surge_dir} (Masa1+NN)", 7
        else:
            continue

        # Bildirim filtreleri
        if sort_rk == 6 and not INCLUDE_WATCH_LIST:
            continue
        if sort_rk == 7 and not INCLUDE_MASA1_NN:
            continue

        candidates.append({
            "key": f"{r['date']}|{r['code'] or r['match']}|{p_dir}",
            "sig": hamle,
            "day": day_lbl.get(r["date"], r["date"]),
            "time": r["time"],
            "league": r["league"],
            "match": r["match"],
            "p_dir": p_dir,
            "y_pct": y_pct,
            "nn": f"{c12}|{c21}",
            "y_odd": y_odd,
            "surge": surge_val,
            "k_pi": k_pi,
            "asal": asal_lbl,
            "masa": masa_lbl,
            "uyum": uyum,
            "hamle": hamle,
            "sort_rk": sort_rk,
            "m_rk": m_rk,
        })

    candidates.sort(key=lambda x: (x["sort_rk"], x["m_rk"], -x["y_pct"]))
    state = load_state(STATE_FILE, today_str)
    sent = state["sent"]

    if FORCE_SEND:
        to_send = candidates
        header = f"🎯 <b>GKOK v4 Anlık Rapor</b> ({target_days[0][5:]} → {target_days[-1][5:]})"
    else:
        to_send = [c for c in candidates if sent.get(c["key"]) != c["sig"]]
        header = f"🚨 <b>GKOK v4 Yeni / Güncellenen Adaylar</b> ({now_tr.strftime('%d.%m %H:%M')})"

    if not to_send:
        print("ℹ️ Yeni / değişen aday yok, Telegram mesajı atılmadı.")
        save_state(STATE_FILE, state)
        return

    tier_star = [c for c in to_send if c["sort_rk"] <= 4]
    tier_asal = [c for c in to_send if c["sort_rk"] == 5]
    tier_izle = [c for c in to_send if c["sort_rk"] >= 6]

    parts = [
        f"{header}\n<i>Havuz: {len(hist):,} | Nesine İY/MS: {len(nes_events)} | {now_tr.strftime('%H:%M')} TR</i>"
    ]
    if tier_star:
        parts.append("\n<b>🔥 ÖNCELİKLİ (★ OYNA / ★ İDDAA / OYNA)</b>\n" + "\n\n".join(format_row(c) for c in tier_star))
    if tier_asal:
        parts.append("\n<b>🔑 ASAL KİLİT (MASA 0A / 0B)</b>\n" + "\n\n".join(format_row(c) for c in tier_asal))
    if tier_izle:
        parts.append("\n<b>👀 İZLEME (İddaa Sınır / Masa1+NN)</b>\n" + "\n\n".join(format_row(c) for c in tier_izle))

    msg = "\n".join(parts)
    send_telegram_html(msg)
    print(f"✅ Telegram'a {len(to_send)} maç gönderildi.")

    for c in candidates:
        sent[c["key"]] = c["sig"]
    save_state(STATE_FILE, state)

if __name__ == "__main__":
    main()
