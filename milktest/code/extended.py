"""Extended window: 2017-01-20 to 2026-12-28, by administration and pooled. Same tests as the core run, for series whose source reaches back to 2017.
Missing before 2017-2024: news volume, Trump posts, markets beyond FRED, DOJ before the oldest page fetched. Outcome A before 2025 comes from military_2017_2024.csv."""
import csv, gzip, json, re, sys, pathlib, collections, numpy as np
from datetime import date, timedelta
sys.path.insert(0, str(pathlib.Path(__file__).parent)); import outcome_scan as o; from scan import LAGS, sim_segments
o.NS = int(sys.argv[1]) if len(sys.argv) > 1 else 20000; R = o.R; D0 = date(2017, 1, 20); N = (date(2026, 12, 28) - D0).days + 1; ix = lambda d: (date.fromisoformat(d) - D0).days; o.n = N
rd = lambda p: csv.DictReader((gzip.open if p.endswith("gz") else open)(R / p, "rt", encoding="utf-8")); slug = lambda s: re.sub(r"[^a-z0-9]+", "_", s.lower()).strip("_")[:48]
S = collections.defaultdict(set); doj0 = "9999"
def put(n, d):
    if d and 0 <= ix(d) < N: S[n].add(ix(d))
for x in rd("data/clean/official_events.csv.gz"):
    d, t, s = x["date_occurred"], x["type"], x["subtype"]
    if not d: continue
    if t == "fr": put("fr:" + s, d)
    elif t == "doj_release": put("doj:any", d); doj0 = min(doj0, d)
    else: put(t, d); s and put(f"{t}:{s}", d)
for x in rd("data/clean/extra_events.csv"):
    if x["type"] in ("supreme_court",): put("supreme_court", x["date_occurred"]); put("supreme_court:" + x["subtype"], x["date_occurred"])
rec = np.zeros(N, np.int64)
for x in rd("data/research/executive_context.csv"):
    if x["type"] == "recess":
        m = re.search(r"recess (\d{4}-\d\d-\d\d) to (\d{4}-\d\d-\d\d)", x["description"])
        if m: rec[max(0, ix(m[1])):max(0, min(N, ix(m[2]) + 1))] = 1
    if x["type"] not in ("bill_signing", "veto"): put(x["type"], x["date_occurred"])
for x in rd("data/research/controls.csv"): put(x["type"], x["date_occurred"])
for x in rd("data/research/epstein_scandals.csv"): put(x["type"], x["date_occurred"]); put(f"{x['type']}:{x['subtype']}", x["date_occurred"]) if x["type"] == "epstein" else None
for x in rd("data/clean/events.csv"):
    if x["type"] == "full_moon": put("full_moon", x["date_occurred"])
A = json.loads((R / "data/clean/outcomes.json").read_text()); theaters = collections.defaultdict(dict); rows = []; busy = set()
for x in rd("data/research/military_2017_2024.csv"):
    if x["type"] in ("us_buildup", "attack_on_us_forces", "evacuation", "negotiation"): put(x["type"], x["date_occurred"])
    if x["type"] == "us_strike" and x["date_occurred"]:
        for c in re.split(r"[;/]", x["country"]):
            c = c.strip(); p = theaters[c].get(x["date_occurred"]); theaters[c][x["date_occurred"]] = x["subtype"] if p in (None, "continuing") else p; "[Prior 30 days: yes" in x["description"] and busy.add((c, x["date_occurred"]))  # collector found, or inferred from an ongoing campaign, a strike in the prior 30 days
for f in ("iran", "strikes_other"):
    for x in rd(f"data/research/{f}.csv"): put(x["type"], x["date_occurred"]) if x["type"] in ("us_buildup", "attack_on_us_forces", "evacuation", "negotiation") else None
for c, d in theaters.items():
    prev = None
    for k in sorted(d):
        gap = 999 if prev is None else (date.fromisoformat(k) - date.fromisoformat(prev)).days
        if d[k] != "continuing": put("OUT_all_major", k); rows.append([k, c, d[k], gap]); (gap > 30 and (c, k) not in busy) and put("OUT_primary", k)
        prev = k
for x in A["A_primary"]:
    if x[0] >= "2025-01-20": put("OUT_primary", x[0]); put("OUT_all_major", x[0]); rows.append([x[0], x[1], x[3], x[2] or 999])
last_theater = {c: max(d) for c, d in theaters.items()}; print("last strike before the core window, by theater:", last_theater)
names = sorted(k for k, v in S.items() if not k.startswith("OUT_") and k != "us_strike" and len(v) >= 5); X = np.zeros((len(names), N), np.uint8); C = np.ones_like(X)
for i, k in enumerate(names): X[i, list(S[k])] = 1; C[i, :max(0, ix(doj0))] = k != "doj:any"
wd = np.array([(D0 + timedelta(i)).weekday() for i in range(N)]); st = wd + 7 * rec; adm = np.zeros(N, np.int64); adm[ix("2021-01-20"):] = 1; adm[ix("2025-01-20"):] = 2
rng = np.random.default_rng(20250120); pick = rng.choice(len(names), 60); Z = np.stack([sim_segments(np.flatnonzero(X[p]), st, adm, 1, 500 + j, 1)[0] for j, p in enumerate(pick)]); names += [f"random_{j}" for j in range(60)]; X = np.vstack([X, Z]); C = np.vstack([C, np.ones_like(Z)])
ctl = [k.startswith(("control_", "mcd", "movie", "sports", "awards", "product", "full_moon", "random")) for k in names]; out = []
ofile = open(R / "results/extended_scan.csv" if __name__ == "__main__" else "/dev/null", "w", newline=""); w = csv.writer(ofile); w.writerow("outcome period name is_control n_days lag hits eligible expected_rate lift p_raw p_maxT p_minP".split())
P = {"trump1": adm == 0, "biden": adm == 1, "trump2": adm == 2, "before_2025": adm < 2, "pooled": adm >= 0}
for on in ("OUT_primary", "OUT_all_major"):
    y = np.zeros(N, np.uint8); y[list(S[on])] = 1
    for per, m in P.items():
        a, b = np.flatnonzero(m)[[0, -1]]; sl = slice(a, b + 1); o.n = b + 1 - a; yy = y[sl]; sg = adm[sl] - adm[sl].min()
        h, e, x, p, pm, z, p5, mp = o.run(yy, np.ones(o.n, np.uint8), X[:, sl], C[:, sl], st[sl], 31, seg=sg, minp=10000); den = X[:, sl].sum(1) >= 5
        r = np.array(ctl) & den; print(f"{on} {per}: {int(yy.sum())} onset days in {o.n} | raw p<=.05 at 1-14d: controls {np.mean(p[r, 3] <= .05):.1%}, real {np.mean(p[~np.array(ctl) & den, 3] <= .05):.1%} | corrected survivors:", [(names[i], f"{LAGS[k][0]}-{LAGS[k][1]}", int(h[i, k]), int(e[i, k])) for i, k in zip(*np.where((p5 <= .05) | (mp <= .05)))][:8], flush=True)
        for i, k in enumerate(names):
            for j, (lo, hi) in enumerate(LAGS):
                if e[i, j]: w.writerow([on, per, k, int(ctl[i]), int(X[i, sl].sum()), f"{lo}-{hi}", int(h[i, j]), int(e[i, j]), round(float(x[i, j] / e[i, j]), 4), round(float(h[i, j] / x[i, j]), 3) if x[i, j] else "", f"{p[i, j]:.4g}", f"{p5[i, j]:.4g}", f"{mp[i, j]:.4g}"])
csv.writer(open(R / "data/clean/onsets_2017_2026.csv", "w", newline="")).writerows([["date", "country", "kind", "days_since_last_listed_strike"], *sorted(rows)])
