"""Deliverable 1: one event table, 2017-01-20 to 2026-12-28, with every required field. Nothing is filled in that a source did not give: unknown dates stay blank.
Splits by administration so each file stays small. Also writes the coverage summary by office and month with a thin-period flag."""
import csv, gzip, hashlib, pathlib, collections, statistics as st
R = pathlib.Path(__file__).resolve().parents[1]; O = R / "results/database"; O.mkdir(exist_ok=True)
F = "event_id date_occurred date_announced date_first_reported date_earliest_planning scheduled_in_advance actor department branch type subtype country description source_url source_url_2 source_type confidence single_source is_control collected_in".split()
SRC = ["data/clean/official_events.csv.gz", "data/clean/extra_events.csv", "data/clean/events.csv", "data/clean/boat_strikes_militarytimes.csv"] + [f"data/research/{f}.csv" for f in "strikes_other iran epstein_scandals executive_context controls military_2017_2024".split()]
CTL = {"mcdonalds_launch", "awards_show", "sports_final", "movie_release", "product_launch", "full_moon"}; TWO = {"us_strike", "epstein", "attack_on_us_forces", "us_buildup"}
def branch(t, dep, ctl):
    if ctl: return "Control"
    if t.startswith(("bill", "rollcall", "recess")): return "Legislative"
    if t == "supreme_court": return "Judicial"
    if t in ("foreign_attack", "attack_on_us_forces", "election", "disaster_declaration", "economic_release", "evacuation", "scandal", "epstein"): return "Context" if t not in ("disaster_declaration", "economic_release") else "Executive"
    return "Executive"
seen, rows, dup = {}, [], 0
for p in SRC:
    for x in csv.DictReader((gzip.open if p.endswith("gz") else open)(R / p, "rt", encoding="utf-8")):
        if "strikes_stated" in x: x = dict(date_occurred=x["date"], actor="U.S. Southern Command area", department="Defense", type="us_strike", subtype="boat_strike", country="Boats: " + x["theater"], description=x["text"], source_url=x["source_url"], source_type="news", confidence="medium: one published list per row")
        d, t = x.get("date_occurred", ""), x["type"]; desc = " ".join((x.get("description") or "").split())
        if not d and not x.get("date_announced"): continue
        if d and not "2017-01-20" <= d <= "2026-12-28": continue
        k = (d, t, desc.lower()[:200], x["source_url"] if t.startswith(("fr", "doj", "bill", "control")) else "")
        if k in seen: dup += 1; continue
        seen[k] = 1; c = int(t in CTL or t.startswith("control_")); r = {f: (x.get(f) or "") for f in F}; r.update(description=desc, is_control=c, branch=branch(t, x.get("department", ""), c), collected_in=p.split("/")[-1].split(".")[0])
        r["single_source"] = "yes" if t in TWO and not x.get("source_url_2") and "two" not in x["confidence"].lower() else "no" if t in TWO else ""
        r["event_id"] = hashlib.sha1("|".join(map(str, k)).encode()).hexdigest()[:14]; rows.append(r)
rows.sort(key=lambda r: (r["date_occurred"] or r["date_announced"], r["type"])); n = collections.Counter(r["event_id"] for r in rows); assert max(n.values()) == 1, n.most_common(2)
cut = [("trump1", "2017-01-20", "2021-01-20"), ("biden", "2021-01-20", "2025-01-20"), ("trump2", "2025-01-20", "2027")]
for nm, a, b in cut:
    q = [r for r in rows if a <= (r["date_occurred"] or r["date_announced"]) < b]; h = max(1, -(-len(q) // 150000))
    for i in range(h):
        with gzip.open(O / f"events_{nm}{'_' + str(i + 1) if h > 1 else ''}.csv.gz", "wt", newline="", encoding="utf-8") as f: w = csv.DictWriter(f, F); w.writeheader(); w.writerows(q[i * 150000:(i + 1) * 150000])
    print(nm, len(q), "events | military/Epstein rows flagged single-source:", sum(r["single_source"] == "yes" for r in q), "of", sum(r["single_source"] != "" for r in q))
C = list(csv.reader(open(R / "results/coverage_matrix.csv"))); out = []
for r in C[1:]:
    v = [int(x) for x in r[1:-1] if x != "MISSING"]; md = st.median(v) if v else 0; miss = sum(x == "MISSING" for x in r[1:]); thin = [m for m, x in zip(C[0][1:], r[1:]) if x != "MISSING" and md >= 4 and int(x) < md * .4 and m not in ("2025-01",)]; out.append([r[0], len(r) - 1 - miss, miss, md, " ".join(thin)])
with open(R / "results/coverage_thin_periods.csv", "w", newline="") as f: w = csv.writer(f); w.writerow(["source_family", "months_covered", "months_missing", "median_active_days_per_month", "thin_months_below_40pct_of_median"]); w.writerows(out)
print("total", len(rows), "| duplicates removed", dup, "| types", len({r['type'] for r in rows})); [print("  ", *o) for o in out if o[2] or o[4]]
