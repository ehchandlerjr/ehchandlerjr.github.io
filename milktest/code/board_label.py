"""Stage 5, step 2: join names, control tags and mechanism ratings, then label every series by the same rules."""
import pathlib, pandas as pd, numpy as np, csv
R = pathlib.Path(__file__).resolve().parents[1]
def label(d):
    """Rules from prereg.md. A control counts as having no mechanism, as in the LUCKY MILK rule. The prereg did not say what wins when a series
    both 'looks convincing and fails' (MILK) and 'has a plausible mechanism but weak evidence' (UNRESOLVED): mechanism wins here; label_strict shows the other reading."""
    stat = d.session_p_maxT < .05; mech = d.mechanism.isin(["PLAUSIBLE", "DOCUMENTED"]) & (d.is_control == 0); hold = (d.holdout_p < .05) & (d.holdout_hits / d.holdout_onsets > d.holdout_expected); plac = ~(d.placebo_p_maxT < .05); alone = stat & ~((d.trend_p_maxT < .05) & (d.added_p < .05))
    L = np.select([stat & ~mech, alone, stat & mech & plac & hold, mech], ["LUCKY MILK", "SHARED CAUSE", "CREDIBLE LEAD", "UNRESOLVED"], "MILK"); s = np.where((L == "UNRESOLVED") & ~stat & (d.rank_A <= 100), "MILK", L); return L, s
def main():
    d = pd.read_csv(R / "results/board_scores.csv").merge(pd.read_csv(R / "results/series_key.csv")[["id", "name", "family", "is_control"]], on="id"); d = d[d.family != "military"].copy()
    m = pd.read_csv(R / "data/research/mechanisms.csv").set_index("name"); src = [n if n in m.index else f if f in m.index else None for n, f in zip(d.name, d.family)]; d["mechanism"] = [m.rating[s] if s else "NONE" for s in src]; d["mechanism_row"] = src
    d["appeal"] = ((d.share.rank(pct=True) + (-d.mean_gap).rank(pct=True) + d.streak.rank(pct=True)) / 3).where(d.preceded > 0, 0); d["rank_A"] = d.appeal.rank(ascending=False, method="first").astype(int); d["rank_B"] = d.rank_B.rank(method="first").astype(int)
    d["label"], d["label_strict"] = label(d); T = pd.read_csv(R / "results/reach.csv").set_index("id"); d["detectable"] = d.id.map(T.detectable_any_lag); d["detectable_1_14"] = d.id.map(T.detectable_1_14); d.to_csv(R / "results/scorecards.csv", index=False)
    show = "rank_A rank_B name preceded onsets expected_hits mean_gap streak base_coverage session_best_lag best_hits best_eligible best_expected session_p_raw session_p_maxT session_p_minP placebo_p_raw holdout_hits holdout_onsets added_OR added_p mechanism label label_strict".split()
    A = d[d.rank_A <= 100]; ex = [d[d.family.isin(f)].sort_values("rank_A").head(1) for f in (["control_dairy"], ["ctl_mcdonalds_launch"], ["epstein"])]; pd.concat([A.sort_values("rank_A"), *[e for e in ex if e.rank_A.iloc[0] > 100]])[show].to_csv(R / "results/leaderboard_A.csv", index=False); d.sort_values("rank_B")[show].head(100).to_csv(R / "results/leaderboard_B.csv", index=False)
    print(d.label.value_counts().to_string(), "\nstrict:", d.label_strict.value_counts().to_dict()); c = "rank_A rank_B name preceded onsets expected_hits mean_gap streak session_p_raw session_p_minP label".split()
    print(d.sort_values("rank_A")[c].head(12).to_string()); print(d.sort_values("rank_B")[c].head(12).to_string()); print(d[d.name.str.contains("epstein|dairy|mcdonald|full_moon|post_office$")][c].sort_values("rank_A").to_string())
if __name__ == "__main__": main()
