"""Do silly controls pass more often than chance allows? Run before interpreting anything."""
import csv, pathlib, collections
from scipy.stats import binomtest
R = pathlib.Path(__file__).resolve().parents[1]; K = {r["id"]: r for r in csv.DictReader(open(R / "results/series_key.csv"))}
rows = list(csv.DictReader(open(R / "results/outcome_scan.csv")))
grp = lambda k: "random" if k["family"] == "ctl_random" else "silly" if k["is_control"] == "1" else "real"
print("Primary lag 1-14 days, series with 5+ days: share with raw p<=.05 | any maxT p<=.05 at any lag")
for o in ("OUTCOME_A_primary", "OUTCOME_A_clustered", "OUTCOME_A_loose", "OUTCOME_A_quiet30", "OUTCOME_B", "OUTCOME_B_no_somalia"):
    for nul in ("session", "trend"):
        for dr in ("forward", "reversed"):
            out = []
            for g in ("random", "silly", "real"):
                S = [r for r in rows if r["outcome"] == o and r["null"] == nul and r["direction"] == dr and grp(K[r["id"]]) == g and int(K[r["id"]]["n_days"]) >= 5]
                a = [float(r["p_raw"]) <= .05 for r in S if r["lag"] == "1-14"]; fw = {r["id"] for r in S if float(r["p_maxT_n5plus"]) <= .05}
                out.append(f"{g} {sum(a)}/{len(a)}={sum(a)/len(a):.1%} (p={binomtest(sum(a), len(a), .05, 'greater').pvalue:.2g}) maxT:{len(fw)}")
            print(f"{o:22}{nul:8}{dr:9}", " | ".join(out))
