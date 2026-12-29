"""Stage 6: root cause review for the top 50 series by evidence, every CREDIBLE LEAD, and all Epstein series. Mechanism text comes from the blind review (mechanisms.csv); test facts from the scorecards."""
import pathlib, pandas as pd
R = pathlib.Path(__file__).resolve().parents[1]; D = pd.read_csv(R / "results/scorecards.csv").sort_values("rank_B"); M = pd.read_csv(R / "data/research/mechanisms.csv").set_index("name").fillna(""); L = pd.read_csv(R / "results/leave_one_out.csv"); L.index = L.id + L.lag
S = pd.read_csv(R / "results/spec_curve.csv"); S = S[S.window == "core"].groupby("id").agg(n=("p_raw", "size"), sig=("p_raw", lambda p: (p <= .05).mean()), up=("lift", lambda v: (v > 1).mean())); pick = D[(D.rank_B <= 50) | (D.label == "CREDIBLE LEAD") | (D.family == "epstein") | (D.family == "news_epstein")]
out = ["# Root cause review", "", f"{len(pick)} series: the 50 with the strongest evidence, every Epstein series, and every CREDIBLE LEAD (there are {int((D.label == 'CREDIBLE LEAD').sum())}).", "", "Timing alone never shows cause. No row below claims it does. The hand-written review of Epstein document releases, the strongest real-world pattern, is in `report.md`.", ""]
def rival(r):
    if r.family == "ctl_random": return "None needed: this series is made up. It shows what luck alone produces."
    if r.is_control: return "Chance; a shared calendar (weekdays, recess, season)."
    if r.best_hits <= 3: return f"Chance on very few cases: the whole result rests on {int(r.best_hits)} match{'es' * (r.best_hits != 1)}."
    return "Chance after searching thousands of combinations; shared busy periods; clustering of the December 2025 strikes."
def settle(r):
    if r.is_control: return "Nothing more is needed; it should fade as new events arrive."
    if r.family in ("epstein", "news_epstein"): return "Dated decision records (National Security Council and Pentagon planning papers, call logs) showing when each strike was approved, and whether release dates were discussed; more strikes, tested with this rule unchanged."
    return "More new military actions tested with this rule unchanged; dated decision records."
for _, r in pick.iterrows():
    m = M.loc[r.mechanism_row] if isinstance(r.mechanism_row, str) and r.mechanism_row in M.index else None; lo = L.loc[r.id + r.session_best_lag] if r.id + str(r.session_best_lag) in L.index else None; s = S.loc[r.id] if r.id in S.index else None; url = [] if m is None else m.source_urls.split()
    fact = f"Best lag {r.session_best_lag} days: {int(r.best_hits)} of {int(r.best_eligible)} against {r.best_expected:.1f} expected by chance, raw p {r.session_p_raw:.2g}, corrected p {r.session_p_minP:.2g} (minP) or {r.session_p_maxT:.2g} (maxT)."
    ag = []
    if r.session_p_maxT > .05: ag.append("fails correction for multiple tests")
    if not r.holdout_p < .05: ag.append(f"is not confirmed in the last 40% of days ({'no data' if pd.isna(r.holdout_hits) else f'{int(r.holdout_hits)} of {int(r.holdout_onsets)}'})")
    if r.placebo_p_raw < .05: ag.append(f"also appears with time reversed (p {r.placebo_p_raw:.2g})")
    if r.added_p < .05: ag.append(f"does add to buildups, failed talks and attacks on U.S. forces inside the sample (odds ratio {r.added_OR:.1f}, uncorrected p {r.added_p:.2g}), but that is one of thousands of fits")
    else: ag.append("adds nothing clear beyond buildups, failed talks and attacks on U.S. forces")
    if lo is not None: ag.append(f"dropping one event moves p to as much as {lo.p_max:.2g}")
    if s is not None: ag.append(f"only {s.sig:.0%} of {int(s.n)} analysis versions reach p<=.05")
    out += [f"## {int(r.rank_B)}. {r['name']} ({r.label})", "", f"- **Result:** {fact}", f"- **Mechanism ({r.mechanism}):** {'none: a made-up control series' if r.family == 'ctl_random' else m.mechanism if m is not None else 'none identified'}"]
    if m is not None and r.family != "ctl_random": out += [f"- **Evidence for a mechanism:** {m.evidence_for or 'none found'}", f"- **Evidence against:** {m.evidence_against or 'none found'}", f"- **Possible shared cause:** {m.shared_cause or 'none identified'}"]
    out += [f"- **Statistical notes:** {'; '.join(ag)}.", f"- **Rival explanations:** {rival(r)}", f"- **What would settle it:** {settle(r)}"] + ([f"- **Sources (read as search excerpts):** {' '.join('<' + u + '>' for u in url[:6])}"] if url and r.family != "ctl_random" else []) + [""]
(R / "root_cause_review.md").write_text("\n".join(out)); print(len(pick), "series reviewed")
