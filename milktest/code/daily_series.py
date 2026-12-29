"""Build data/clean/daily_continuous.csv: every continuous daily series, blank where unobserved. Usage: daily_series.py CACHE"""
import csv, gzip, json, pathlib, sys, collections
import pandas as pd, numpy as np
R = pathlib.Path(__file__).resolve().parents[1]; S = pathlib.Path(sys.argv[1]); I = pd.date_range("2025-01-20", "2026-12-28"); D = pd.DataFrame(index=I)
g = pd.DataFrame({pd.Timestamp(p.stem): json.loads(p.read_text()) for p in sorted((S / "gdelt").glob("*.json"))}).T
for c, a in dict(threaten="usa_root_13", protest="usa_root_14", force_posture="usa_root_15", coerce="usa_root_17", assault="usa_root_18", fight="usa_root_19", consult="usa_root_04", cooperate="usa_root_05", reduce_relations="usa_root_16", reject="usa_root_12").items(): D["gdelt_us_" + c] = (g[a].fillna(0) / g.usa_actor).reindex(I)
D["gdelt_force_against_us"] = (g.force_against_usa / g.events).reindex(I)
n = pd.read_csv(R / "data/clean/daily_news.csv", index_col=0, parse_dates=True).reindex(I); ok = n.observed == 1
for c in ("epstein", "us_strike", "iran", "tariff", "shutdown", "dairy", "mcdonalds"): D["news_" + c] = (n[c] / n.headlines).where(ok)
p = pd.read_csv(R / "data/clean/daily_posts.csv", index_col=0, parse_dates=True).posts.reindex(I).fillna(0); p.iloc[-1] = np.nan; D["trump_posts"] = p
for f, k in (("DCOILBRENTEU", "oil"), ("SP500", "sp500"), ("VIXCLS", "vix"), ("DGS10", "ust10y")):
    s = pd.read_csv(S / f"fred/{f}.csv", index_col=0, parse_dates=True, na_values=".").iloc[:, 0].dropna(); D[k + "_change"] = (s.diff() if k == "ust10y" else np.log(s).diff()).reindex(I)
M = np.load(R / "results/matrix.npz"); K = list(csv.DictReader(open(R / "results/series_key.csv"))); C = {k["name"]: M["C"][i] for i, k in enumerate(K)}
e = pd.read_csv(R / "data/clean/core_events.csv.gz", usecols=["date", "series", "family"], parse_dates=["date"])
for nm in ("fr:notice", "fr:rule", "fr:proposed_rule", "fr:presidential_document", "doj", "epstein", "us_strike", "sanctions_action", "us_buildup", "foreign_attack", "attack_on_us_forces", "control_post_office", "control_dairy"):
    s = e[e.series == nm]
    if len(s): v = s.groupby("date").size().reindex(I).fillna(0).astype(float); D["n_" + nm.replace("fr:", "fr_")] = v.where(C[nm] > 0)
for f in ("rollcall_house", "rollcall_senate", "bill"):
    s = e[e.family == f]
    if len(s): D["n_" + f] = s.groupby("date").size().reindex(I).fillna(0).astype(float)
D.to_csv(R / "data/clean/daily_continuous.csv", index_label="date", float_format="%.6g"); print(D.shape); print(D.notna().sum().to_string())
