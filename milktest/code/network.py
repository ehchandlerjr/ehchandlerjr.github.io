"""Correlation network over all pairs, using each pair's strongest window (only 20 links exist at 1-14 days alone): communities, hubs, and bursts. Usage: network.py (needs pairs_table outputs)."""
import csv, gzip, pathlib, numpy as np, pandas as pd, networkx as nx
R = pathlib.Path(__file__).resolve().parents[1]; K = pd.read_csv(R / "results/series_key.csv"); d = pd.read_csv(R / "results/pairs_top.csv.gz")
q = d[(d.null_both <= .001) & (d.same_family == 0) & (d["sparse"] == 0) & (d.lift > 1)]; q = q[~q.precursor.str.startswith(("OUTCOME", "us_strike")) & ~q.outcome.str.startswith("OUTCOME_A")]
q = q.sort_values("null_both").drop_duplicates(["precursor", "outcome"])
def build(q):
    G = nx.DiGraph(); [G.add_edge(a, b, w=z) for a, b, z in zip(q.precursor, q.outcome, q.z)]; return G
G = build(q); U = G.to_undirected(); com = nx.community.louvain_communities(U, weight="w", seed=20250120); com = sorted(com, key=len, reverse=True); c = {n: i for i, s in enumerate(com) for n in s}; ctl = dict(zip(K.name, K.is_control)); fam = dict(zip(K.name, K.family)); pr = nx.pagerank(G.reverse(), weight="w")
N = pd.DataFrame([[n, fam.get(n), ctl.get(n), G.out_degree(n), G.in_degree(n), round(pr[n], 5), c[n]] for n in G], columns="name family is_control leads follows hub_score community".split()).sort_values("leads", ascending=False); N.to_csv(R / "results/network_nodes.csv", index=False); q[["precursor", "outcome", "lift", "z", "null_both"]].to_csv(R / "results/network_edges.csv", index=False)
print(f"{len(G)} series, {G.number_of_edges()} links, {len(com)} communities; controls among nodes {N.is_control.mean():.0%} (all series {K.is_control.mean():.0%})"); print(N.head(12).to_string())
for i, s in enumerate(com[:6]): print(i, len(s), N[N.community == i].name.head(9).tolist())
# bursts: weeks in which unusually many series are unusually active (own 90th percentile)
M = np.load(R / "results/matrix.npz"); X = M["X"].astype(float); use = [i for i, r in K.iterrows() if r.family not in ("ctl_random", "military") and not r["name"].count(":") and X[i].sum() >= 10]; n = X.shape[1] // 7; W = X[use][:, :n * 7].reshape(len(use), n, 7).sum(2); hot = (W > np.quantile(W, .9, axis=1, keepdims=True)).sum(0)
rng = np.random.default_rng(1); mx = np.quantile([np.sum([np.roll(r > np.quantile(r, .9), rng.integers(n)) for r in W], 0).max() for _ in range(2000)], .95); D = pd.Timestamp("2025-01-20"); B = pd.DataFrame(dict(week=[(D + pd.Timedelta(days=7 * i)).date() for i in range(n)], busy_series=hot)); B.to_csv(R / "results/bursts.csv", index=False)
print(f"busy-week threshold (95% of shifted calendars) {mx:.0f} of {len(use)} series; weeks above:", B[B.busy_series >= mx].values.tolist())
