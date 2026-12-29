# Pre-registration: federal action correlation study
Saved: 2026-12-29T02:24:43Z, before any event data was collected. Later changes go in deviations.md.

## Windows
- Core: 2025-01-20 to 2026-12-29. Last 12 months: 2025-12-29 to 2026-12-29, reported separately.
- Extended: 2017-01-20 onward. Trump I, Biden and Trump II reported separately and pooled.

## Outcomes already known to the analyst (from background knowledge, NOT yet verified)
The analyst is not blind. Known in advance: the 2017 and 2018 Syria strikes; the January 2020 Soleimani strike;
the 2024 Yemen strikes; the March-May 2025 Yemen campaign; the June 2025 strikes on Iranian nuclear sites; the boat
strikes from September 2025; the December 2025 Nigeria strikes; the January 2026 Venezuela operation; and the 2026
Iran war. The popular claim that military action follows Epstein news is also known. Dates enter the
database only with a source. This knowledge could bias design choices, so the rules below are mechanical.

## Definitions
- Event: a dated, sourced public act or occurrence. Allegations are recorded as allegations.
- Outcome A: new campaign, new country or major escalation after 30+ days without a strike in that theater. An ongoing war counts once.
- Outcome B: each distinct calendar day with at least one reported U.S. strike.
- Outcome C: every other event type.
- Date variants: occurred (primary), announced, first reported, earliest reported decision.
- MISSING is not zero. Office-months without a source are masked, not counted as inactivity.

## Taxonomy
branch > department > type > subtype, coded from text with dates and military outcomes hidden.
Random 10% double-coded. Codebook revised if Cohen's kappa < 0.7.

## Controls, defined by rule
- Every national McDonald's launch found; every bill or action whose title matches dairy|milk|cheese|butter|yogurt;
  every bill titled to designate a postal facility; championship-deciding games; top-grossing wide releases;
  all full moons; 200 random series with event counts and spacing resampled from real series (seed 20250120).
- Control tags are hidden from scoring code and joined after scoring.

## Tests
- Event coincidence analysis, all ordered pairs, lags 0-1, 1-3, 1-7, 1-14, 1-30, 1-60, 1-90 days.
  Primary lag: 1-14 days. n < 5 flagged sparse, never dropped.
- Null: 100,000 simulated calendars preserving count, spacing, weekday mix and in-session/recess status.
- Multiplicity: Westfall-Young maxT for outcome A (FWER 5%); Benjamini-Yekutieli 5% for the full search.
- Placebo: time reversal. Holdout: first 60% of days discover, last 40% test; leave-one-event-out if sparse.
- Hazard model: daily logistic with Firth penalty: buildup, failed talks, attacks on U.S. forces, recess, weekday,
  trend, days since last strike; then add Epstein news and compare out-of-sample log loss.
- Hawkes with sparse penalty against Poisson with time-varying baseline.
- Power at true lifts 1.5, 2, 3, 5; smallest lift detectable at 80% power.
- Specification curve over date type, outcome definition and lag.

## Label rules (applied identically to every series)
- "Passes statistics": adjusted p < 0.05. "Passes holdout": lift > 1 and raw p < 0.05 in holdout.
- "Passes placebo": the time-reversed association is not also significant at the same threshold.
- "Looks convincing": top 100 by meme appeal (mean rank of share preceded, short mean gap, longest streak).
- MILK: looks convincing, fails statistics. LUCKY MILK: passes, but control or mechanism NONE.
- SHARED CAUSE: passes alone, loses significance after covariates or trend. UNRESOLVED: mechanism at least
  PLAUSIBLE, evidence weak, unstable or underpowered. CREDIBLE LEAD: passes statistics, placebo and holdout with a
  PLAUSIBLE or DOCUMENTED mechanism.

## Calibration stop rule
If controls survive correction above the nominal rate (binomial test, p < 0.05), fix the pipeline and rerun first.
Low power is reported as "not detected". Results that flip across specifications are called unstable.
