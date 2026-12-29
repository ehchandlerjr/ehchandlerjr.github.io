"""Merge all sources for the core window into day-by-series matrices.
Outputs: results/matrix.npz (opaque ids only), results/series_key.csv (names, families, control tags; joined after scoring), data/clean/core_events.csv.gz, results/coverage_matrix.csv."""
import csv, gzip, json, re, pathlib, collections, sys
from datetime import date, timedelta
import numpy as np
sys.path.insert(0, str(pathlib.Path(__file__).parent)); from scan import sim_calendars
R = pathlib.Path(__file__).resolve().parents[1]; D0, D1 = date(2025, 1, 20), date(2026, 12, 28); N = (D1 - D0).days + 1; SEED = 20250120
ix = lambda d: (date.fromisoformat(d) - D0).days
rd = lambda p: csv.DictReader((gzip.open if p.endswith("gz") else open)(R / p, "rt", encoding="utf-8"))
ser, ends, starts, holes, events = collections.defaultdict(collections.Counter), {}, {}, {}, []
example = {}
def put(name, fam, d, row=None, src=""):
    if not d or not (0 <= ix(d) < N): return
    ser[(name, fam)][ix(d)] += 1; r = row or globals().get("x")  # x is the row being read in the loops below
    if isinstance(r, dict) and r.get("source_url") and (name, d) not in example: example[(name, d)] = (" ".join(r["description"].split())[:260], r["source_url"])
    if row: events.append([d, name, fam, src, row.get("actor", ""), " ".join(row["description"].split())[:300], row["source_url"], row.get("source_url_2", ""), row["confidence"]])
def cov(fam, a=None, b=None, hole=()): starts[fam], ends[fam], holes[fam] = a, b, hole
doj_start, vetoed = None, set()
slug = lambda s: re.sub(r"[^a-z0-9]+", "_", s.lower()).strip("_")[:48]
for x in rd("data/clean/official_events.csv.gz"):
    d, t, s = x["date_occurred"], x["type"], x["subtype"]
    if d < D0.isoformat(): continue
    if t == "bill" and s == "veto":  # the same veto appears again when Congress receives the message
        if x["description"] in vetoed: continue
        vetoed.add(x["description"])
    if t == "fr": put("fr:" + s, "fr", d, x, t); put(f"fr:{slug(x['department']) or 'unknown'}:{s}", "fr", d)
    elif t == "doj_release": doj_start = min(doj_start or d, d); put("doj", "doj", d, x, t); put("doj:" + s, "doj", d)
    elif t.startswith("control_"): put(t, t, d, x, t); put(f"{t}:{s}", t, d) if s != "other_action" else None
    elif t == "sanctions_action": put(t, t, d)  # the classified page is the listed row
    else: put(t, "bill" if t == "bill" else t, d, x, t); put(f"{t}:{s}", "bill" if t == "bill" else t, d)
cov("doj", a=doj_start)
DIG = "2026-12-12"
for x in rd("data/research/executive_context.csv"):
    t, d = x["type"], x["date_occurred"]
    if t in ("bill_signing", "veto") or not d: continue
    n = t; fam = t; put(n, fam, d, x, "context")
    if n == t and x["subtype"]: put(f"{t}:{slug(x['subtype'])}", fam, d)
    cov(fam, b="2026-11-08" if t == "foreign_attack" else None if t == "recess" else DIG)
for x in rd("data/clean/extra_events.csv"):
    t, d = x["type"], x["date_occurred"]
    if t == "ofac_page": put("sanctions:" + x["subtype"], "sanctions_action", d, x, "extra")
    else: put(t, t, d, x, "extra"); put(f"{t}:{x['subtype']}", t, d) if x["subtype"] else None
for f in ("iran", "strikes_other"):
    for x in rd(f"data/research/{f}.csv"):
        t, d = x["type"], x["date_occurred"]
        if not d: continue
        c = "Iran" if f == "iran" else x["country"]; put(t, "military" if t == "us_strike" else t, d, x, f); put(f"{t}:{slug(c)}", "military" if t == "us_strike" else t, d)
        if t in ("negotiation", "ceasefire") and re.search("cancel|collaps|breakdown|refus|reject|suspend|postpone|expired|stalled", x["subtype"]): put("talks_failed", "talks_failed", d)
for x in rd("data/clean/boat_strikes_militarytimes.csv"): x["confidence"] = "medium: one published list per row"; x["description"] = x["text"]; put("us_strike", "military", x["date"], x, "boats"); put("us_strike:boats", "military", x["date"])
O = json.loads((R / "data/clean/outcomes.json").read_text())
for k in ("A_primary", "A_loose", "A_quiet30"):
    for x in O[k]: put("OUTCOME_" + k, "military", x[0])
for x in O["A_primary"]:
    put("OUTCOME_A_alt_dates", "military", {"2025-12-24": "2026-01-03", "2026-03-03": "2026-03-06"}.get(x[0], x[0]))
last = None  # one onset per cluster: the first onset, then the next one more than 14 days later (suggested by the independent review, after seeing results)
for x in sorted(O["A_primary"]):
    if last is None or ix(x[0]) - last > 14: put("OUTCOME_A_clustered", "military", x[0]); last = ix(x[0])
for d in O["B"]: put("OUTCOME_B", "military", d)
for k, v in list(ser.items()):
    if k[1] == "military" and k[0].startswith("us_strike:") and k[0] != "us_strike:somalia":
        for i in v: ser[("OUTCOME_B_no_somalia", "military")][i] += 1
for x in rd("data/research/epstein_scandals.csv"):
    t, d = x["type"], x["date_occurred"]
    if d: put(t, t, d, x, "epstein_scandals"); put(f"{t}:{x['subtype']}", t, d)
for i, c in list(ser[("epstein", "epstein")].items()):
    if c >= 3: ser[("epstein:major_day_3plus", "epstein")][i] = 1
for x in rd("data/research/controls.csv"):
    t, d = x["type"], x["date_occurred"]
    if d: put(t, "ctl_" + t, d, x, "controls"); put(f"{t}:{slug(x['subtype'])}", "ctl_" + t, d) if x["subtype"] else None
for x in rd("data/clean/events.csv"):
    if x["type"] == "full_moon": put("full_moon", "ctl_moon", x["date_occurred"], x, "computed")
cov("war_month"); ser_hole_oct = [i for i in range(N) if (D0 + timedelta(i)).strftime("%Y-%m") == "2026-10"]

def bursts(name, fam, val, ok):
    """Day is a burst if its value exceeds the 90th percentile of the prior 56 observed days (trailing window, so no look-ahead)."""
    for i in range(N):
        past = [val[j] for j in range(max(0, i - 56), i) if ok[j]]
        if ok[i] and len(past) >= 28 and val[i] > np.quantile(past, .9): ser[(name, fam)][i] = 1
    holes[fam] = [i for i in range(N) if not ok[i] or i < 28]; starts[fam] = ends[fam] = None
P = np.zeros(N); [P.__setitem__(ix(x["date"]), float(x["posts"])) for x in rd("data/clean/daily_posts.csv") if 0 <= ix(x["date"]) < N]
ok = np.arange(N) < N - 1; bursts("trump_posts_burst", "posts", P, ok)
nw = {ix(x["date"]): x for x in rd("data/clean/daily_news.csv")}; ok = np.array([nw.get(i, {}).get("observed") == "1" for i in range(N)])
for k in ("epstein", "us_strike", "iran", "tariff", "shutdown", "dairy", "mcdonalds"):
    bursts(f"news_{k}_burst", f"news_{k}", np.array([float(nw[i][k]) / float(nw[i]["headlines"]) if ok[i] else 0 for i in range(N)]), ok)
for f, how in (("DCOILBRENTEU", "oil"), ("SP500", "sp500"), ("VIXCLS", "vix"), ("DGS10", "ust10y")):
    p = pathlib.Path(sys.argv[1]) / f"fred/{f}.csv"; L = [(a, float(b)) for a, b in (l.strip().split(",") for l in open(p).readlines()[1:]) if b not in ("", ".")]
    ch = [(b[0], b[1] / a[1] - 1) for a, b in zip(L, L[1:])]
    for j, (d, v) in enumerate(ch):
        past = [abs(c[1]) for c in ch[max(0, j - 60):j]]
        if len(past) >= 40 and abs(v) > np.quantile(past, .9): put(f"{how}_{'jump' if v > 0 else 'drop'}", "market_" + how, d)
    ends["market_" + how] = L[-1][0]; starts["market_" + how] = None; holes["market_" + how] = ()

keys = sorted(ser); X = np.zeros((len(keys), N), np.uint8); C = np.ones((len(keys), N), np.uint8)
for r, k in enumerate(keys):
    for i in ser[k]: X[r, i] = 1
    f = k[1]
    if starts.get(f): C[r, :ix(starts[f])] = 0
    if ends.get(f): C[r, ix(ends[f]) + 1:] = 0
    for i in holes.get(f) or (): C[r, i] = 0
    if k[0] in ("us_strike", "us_strike:iran", "OUTCOME_B", "OUTCOME_B_no_somalia"): C[r, ser_hole_oct] = 0
C[X > 0] = 1
for r, k in enumerate(keys):  # undated Iran strikes in October 2026: mask the whole month, including days with a known strike
    if k[0] in ("us_strike", "us_strike:iran", "OUTCOME_B", "OUTCOME_B_no_somalia"): C[r, ser_hole_oct] = 0; X[r, ser_hole_oct] = 0
rec = np.zeros(N, np.int64)
for x in rd("data/research/executive_context.csv"):
    if x["type"] == "recess":
        a, b = re.search(r"recess (\d{4}-\d\d-\d\d) to (\d{4}-\d\d-\d\d)", x["description"]).groups()
        for i in range(max(0, ix(a)), min(N, ix(b) + 1)): rec[i] = 1
wd = np.array([(D0 + timedelta(i)).weekday() for i in range(N)]); strata = wd + 7 * rec; half = np.arange(N) * 4 // N
wk = np.where(wd < 5, 0, 1); trend = wk + 2 * rec + 4 * half
rng = np.random.default_rng(SEED); real = [i for i, k in enumerate(keys) if not k[1].startswith(("ctl_", "control_", "military")) and X[i].sum() >= 3]
pick = rng.choice(real, 200, replace=True); Z = np.stack([sim_calendars(np.flatnonzero(X[p]), strata, 1, SEED + 31 * j)[0] for j, p in enumerate(pick)])
X = np.vstack([X, Z]); C = np.vstack([C, np.ones_like(Z)]); allk = keys + [(f"random_{j:03d}", "ctl_random") for j in range(200)]
perm = rng.permutation(len(allk)); X, C = X[perm], C[perm]; allk = [allk[i] for i in perm]
(R / "results").mkdir(exist_ok=True); np.savez_compressed(R / "results/matrix.npz", X=X, C=C, strata=strata, trend=trend, ids=np.array([f"S{i:04d}" for i in range(len(allk))]))
with open(R / "results/series_key.csv", "w", newline="") as f:
    w = csv.writer(f); w.writerow("id name family is_control n_days n_events covered_days".split())
    for i, k in enumerate(allk): w.writerow([f"S{i:04d}", *k, int(k[1].startswith(("ctl_", "control_")) or k[0] in ("news_dairy_burst", "news_mcdonalds_burst")), int(X[i].sum()), sum(ser[k].values()) if k in ser else int(X[i].sum()), int(C[i].sum())])
with gzip.open(R / "data/clean/core_events.csv.gz", "wt", newline="", encoding="utf-8") as f:
    w = csv.writer(f); w.writerow("date series family source actor description source_url source_url_2 confidence".split()); w.writerows(sorted(events))
with gzip.open(R / "data/clean/series_examples.csv.gz", "wt", newline="", encoding="utf-8") as f:  # one sourced example per series and day, for timelines
    w = csv.writer(f); w.writerow("series date description source_url".split()); w.writerows([a, b, *v] for (a, b), v in sorted(example.items()))
fams = sorted({k[1] for k in allk if k[1] != "ctl_random"}); mon = [(D0 + timedelta(i)).strftime("%Y-%m") for i in range(N)]
with open(R / "results/coverage_matrix.csv", "w", newline="") as f:
    w = csv.writer(f); M = sorted(set(mon)); w.writerow(["family"] + M)
    for fm in fams:
        r = [i for i, k in enumerate(allk) if k[1] == fm]; w.writerow([fm] + [("MISSING" if not C[r][:, [j for j in range(N) if mon[j] == m]].any() else int(sum(X[i, j] for i in r[:1] for j in range(N) if mon[j] == m)) if len(r) == 1 else int(max(X[r][:, [j for j in range(N) if mon[j] == m]].sum(1)))) for m in M])
    for o in ("President: public schedule", "Vice President: schedule and domestic trips", "State: releases", "Defense: releases and schedule", "Combatant commands: releases", "Other Cabinet schedules", "FOIA calendars", "Polls", "Congressional hearings outside bill records"): w.writerow([o] + ["MISSING"] * len(M))
n = X.sum(1); print("series", len(allk), "incl 200 random | n<5:", int((n < 5).sum()), "| on >60% of days:", int((n > .6 * N).sum()), "| events", len(events)); print("strata sizes", np.bincount(strata), np.bincount(trend))
