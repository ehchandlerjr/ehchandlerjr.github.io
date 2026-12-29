"""Stage 5, step 1: score every series for meme appeal and evidence. Reads opaque ids only; no names, families or control tags are opened here."""
import csv, pathlib, sys, json, numpy as np, pandas as pd
sys.path.insert(0, str(pathlib.Path(__file__).parent)); from scan import covered
R = pathlib.Path(__file__).resolve().parents[1]
def meme(X, C, y, lo=1, hi=14):
    """Share of onsets preceded within 1-14 days, mean gap in days from the last event to the onset, longest run of consecutive onsets preceded."""
    n = X.shape[1]; days = np.flatnonzero(y); out = []
    for x, c in zip(X, C):
        g = []
        for d in days:
            if d < hi or (c[d - hi:d] == 0).any(): continue
            w = np.flatnonzero(x[d - hi:d - lo + 1]); g.append(hi - w[-1] if len(w) else 0)
        g = np.array(g); hit = g > 0; run = best = 0
        for v in hit: run = run + 1 if v else 0; best = max(best, run)
        out.append((len(g), int(hit.sum()), hit.mean() if len(g) else 0, g[hit].mean() if hit.any() else 99, best))
    return pd.DataFrame(out, columns="onsets preceded share mean_gap streak".split())
def appeal(d): r = (d.share.rank(pct=True) + (-d.mean_gap).rank(pct=True) + d.streak.rank(pct=True)) / 3; return r.where(d.preceded > 0, 0)
if __name__ == "__main__":
    M = np.load(R / "results/matrix.npz"); y = M["X"][int(json.loads((R / "results/outcome_rows.json").read_text())["OUTCOME_A_primary"])]; d = meme(M["X"], M["C"], y); d.insert(0, "id", M["ids"]); d["events"] = M["X"].sum(1)
    d["base_coverage"] = [covered(x[None], 1, 14)[0][14:].mean() for x in M["X"]]; d["expected_hits"] = np.nan
    S = pd.read_csv(R / "results/outcome_scan.csv"); S = S[S.outcome == "OUTCOME_A_primary"]; f = S[S.direction == "forward"]
    for nul in ("session", "trend"):
        q = f[f.null == nul]; i = q.groupby("id").p_raw.idxmin(); b = q.loc[i].set_index("id"); d[f"{nul}_best_lag"] = d.id.map(b.lag); d[f"{nul}_p_raw"] = d.id.map(b.p_raw); d[f"{nul}_p_maxT"] = d.id.map(q.groupby("id").p_maxT.min()); d[f"{nul}_p_minP"] = d.id.map(q.groupby("id").p_minP.min())
    q = f[(f.null == "session")]; p14 = q[q.lag == "1-14"].set_index("id"); d["expected_hits"] = d.id.map(p14.expected); d["p_1_14"] = d.id.map(p14.p_raw)
    b = q.loc[q.groupby("id").p_raw.idxmin()]; d["best_hits"] = d.id.map(b.set_index("id").hits); d["best_eligible"] = d.id.map(b.set_index("id").eligible); d["best_expected"] = d.id.map(b.set_index("id").expected)
    key = lambda t: t.id + "|" + t.lag; best = d.id + "|" + d.session_best_lag.astype(str); rv = S[(S.direction == "reversed") & (S.null == "session")]; d["placebo_p_raw"] = best.map(pd.Series(rv.p_raw.values, key(rv))); d["placebo_p_maxT"] = d.id.map(rv.groupby("id").p_maxT.min())
    H = pd.read_csv(R / "results/holdout.csv"); H = H[H.outcome == "OUTCOME_A_primary"]; H.index = key(H); d["holdout_hits"], d["holdout_onsets"], d["holdout_expected"], d["holdout_p"] = (best.map(H[c]) for c in ("t_hits", "t_elig", "t_exp", "t_p"))
    A = pd.read_csv(R / "results/added_value.csv"); A.index = key(A); d["added_OR"], d["added_p"] = best.map(A.OR), best.map(A.p_added)
    d["appeal"] = appeal(d); d["rank_A"] = d.appeal.rank(ascending=False, method="first"); d["rank_B"] = (d.session_p_minP.fillna(1) + d.session_p_raw.fillna(1) * 1e-3).rank(method="first"); d.round(5).to_csv(R / "results/board_scores.csv", index=False); print(len(d), "series scored")
