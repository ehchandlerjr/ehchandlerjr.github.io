"""Apply source-audit corrections to the research files. Safe to rerun; every change is written to data/clean/corrections.csv."""
import csv, pathlib
R = pathlib.Path(__file__).resolve().parents[1]; log = []
def edit(f, fn):
    p = R / f"data/research/{f}.csv"; rows = list(csv.DictReader(open(p, encoding="utf-8"))); cols = list(rows[0]); rows = fn(rows, f) or rows
    with open(p, "w", newline="", encoding="utf-8") as h: w = csv.DictWriter(h, cols, quoting=csv.QUOTE_ALL); w.writeheader(); w.writerows(rows)
def ch(f, r, k, v, why):
    if r[k] != v: log.append([f, r["description"][:90], k, r[k], v, why]); r[k] = v
def iran(rows, f):
    for r in rows:
        if r["date_occurred"] == "2026-06-10" and r["type"] == "blockade_enforcement" and "tanker" in r["description"]:
            for k in ("date_occurred", "date_announced"): ch(f, r, k, "2026-06-09", "audit 59: digest was a day off")
            ch(f, r, "source_url_2", "https://www.militarytimes.com/news/your-navy/2026/06/10/us-aircraft-fires-at-disables-another-oil-tanker-in-gulf-of-oman/", "audit 59")
        if r["date_occurred"] == "2026-03-12" and "Epic Fury" in r["description"] and not r["source_url_2"]: ch(f, r, "source_url_2", "https://www.stripes.com/theaters/middle_east/2026-03-12/centcom-update-march-12-6000-targets-21042030.html", "audit 27: day-specific source found")
def ctx(rows, f):
    for r in rows:
        if r["type"] == "leader_meeting":
            if "photo only" in r["subtype"]: ch(f, r, "subtype", "greeting or ceremony recorded; a meeting may also have taken place", "audit 66: the digest omits meetings")
            for d, new, who in (("2026-05-14", "2026-05-13", "Xi Jinping"), ("2025-10-28", "2025-10-27", "Takaichi"), ("2025-10-26", "2025-10-25", "Anwar Ibrahim"), ("2025-10-30", "2025-10-29", "Xi Jinping")):
                if r["date_occurred"] == d and who in r["description"] and ("greeted" in r["description"]): ch(f, r, "date_occurred", new, "local morning in East Asia is the evening before in U.S. Eastern" + ("" if d.startswith("2026") else " (inferred from trip schedule, not re-sourced)"))
def ep(rows, f):
    if not any(r["date_occurred"] == "2026-07-09" and "Torrez" in r["actor"] for r in rows):
        n = dict.fromkeys(rows[0], ""); n.update(date_occurred="2026-07-09", date_first_reported="2026-07-09", scheduled_in_advance="no", actor="New Mexico AG Raul Torrez", department="DOJ", type="epstein", subtype="executive_statement", country="US", description="New Mexico attorney general accuses the Justice Department of impeding the Epstein ranch inquiry (allegation, first made public in a letter)", source_url="https://www.aljazeera.com/news/2026/7/9/new-mexico-accuses-us-justice-department-of-impeding-epstein-investigation", source_type="news", confidence="low: single source")
        rows.append(n); rows.sort(key=lambda r: r["date_occurred"]); log.append([f, n["description"][:90], "new row", "", "2026-07-09", "audit 71: the July 16 row is a follow-up interview"]); return rows
def mil(rows, f):
    for r in rows:
        if r["date_occurred"] == "2017-09-22" and r["country"] == "Libya" and r["type"] == "us_strike": ch(f, r, "subtype", "major_escalation", "first Libya strikes since January 2017; collector flagged that the upgrade had not been saved")
if __name__ == "__main__":
    edit("military_2017_2024", mil)
    edit("iran", iran); edit("executive_context", ctx); edit("epstein_scandals", ep)
    if log:
        with open(R / "data/clean/corrections.csv", "a", newline="", encoding="utf-8") as h: w = csv.writer(h); w.writerows(log)
    print(len(log), "changes"); [print("  ", l[0], l[1][:60], l[2], l[3][:20], "->", l[4][:20]) for l in log if "photo only" not in l[3]]
