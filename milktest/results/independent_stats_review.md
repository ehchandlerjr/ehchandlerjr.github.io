# Independent statistics review

Reviewed: the 03:29-03:33Z core build (frozen_v1), with scan.py, outcome_scan.py, pairs.py, merge.py and power.py as they stood then. Later edits to merge.py and new files (hawkes.py, patterns.py and others) were not reviewed. Code: `code/review/` (set `MILK_ROOT` to run on a frozen copy). The counting code in `indep_eca.py` imports no project code.

## Verdict
The arithmetic is right: counts, p-values and maxT reproduce. "No real series survives correction for outcome A" holds under all three of my nulls. But that result is weak evidence, because maxT could not have detected most effects at the primary lag. The null also has a flaw that makes false positives somewhat too common. No finding reverses the current conclusion; several would matter for any positive claim.

## 1. Recount: 87 series x 4 lags = 348 comparisons
- Hits or eligible-count mismatches: **0**.
- My own version of the project's null (shuffled gaps, nearest free day): p differs by more than 2x in **0** of 348.
- Weekday x recess permutation (each onset gets an even draw in its stratum): **6** of 348 differ by more than 2x.
- Circular shift of the whole onset calendar (708 shifts, so p cannot go below about 0.0014; keeps spacing, not weekday or recess): **22** of 348.
- Every permutation difference is a series with 3 hits, and five of the six are one-off control series (post-office became_law and signed, dairy passed_house). Full list: run `indep_eca.py`; all values are in `code/review/indep_series.csv`.

| Series, lag | hits | project p | permutation | circular |
|---|---|---|---|---|
| epstein:document_release 0-1 | 5/12 | 0.0017 | 0.0012 | 0.0042 |
| post_office:became_law 1-7 (one event) | 3/12 | 0.00081 | 0.0001 | 0.0028 |
| post_office:presented 1-14 (control) | 4/11 | 0.00012 | 0.0001 | 0.0071 |

## 2. maxT, OUTCOME_A_primary (10,000 simulations; 708 shifts for circular)
| Null | smallest p, series with 5+ days | smallest p, all series |
|---|---|---|
| Project file (session, 100,000) | 0.149 (random_097) | 0.091 |
| My version of the same null | 0.134 (random_097) | 0.056 |
| Permutation | 0.081 (random_097) | **0.031 (a post-office signing, one event)** |
| Circular | 0.371 (document_release) | 0.309 |

In the all-series column one-event series dominate, so it depends on the null and on simulation noise. Under permutation a silly control "survives". Use the 5+ day column.

## 3. Problems, by importance

**A. maxT cannot detect most effects at the primary lag. (High: changes what the null result means.)** maxT needs z of about 5.9. A frequent series cannot reach that even if it precedes every onset. At 1-14 days this is true of **343 of 460** testable series, including the all-Epstein series (window filled 90% of the time; best possible z 1.07), Epstein congress, court, document_release, executive_statement, personnel and media_report. Only epstein:other and major_day_3plus could have passed. Say "not detected", and say it was not detectable. A minP correction reduces the count to 222 of 460. On this data minP also finds nothing (smallest corrected p 0.37, random_097; document_release 0.63).

**B. power.py is too optimistic for maxT.** It turns corrected significance into one raw p cutoff (about 1e-4), but maxT works on z. At 20% coverage it says 9 hits of 12 are needed; z of 5.9 needs 11. At 30% it reports 66% power at 3x; the true value is zero. It also uses 12 onsets where 11 are eligible at 1-14 days and 10 at 1-60 and 1-90.

**C. The December 2025 onsets are counted as three independent hits. (High for the Epstein lead.)** Dec 19, 24 and 25 fall in one week. Gap shuffling usually separates them, so one earlier event can score three times. With one onset per 14-day cluster (9 left), document_release changes as follows (project-type null):

| Lag | all 12 onsets | one per cluster | December week removed |
|---|---|---|---|
| 0-1 days | 5/12, p 0.001 | 3/9, p 0.026 | 3/9, p 0.030 |
| 1-3 days | 5/12, p 0.004 | 2/9, p 0.23 | 2/9, p 0.20 |
| day before only | 3/12, p 0.014 | 1/9, p 0.34 | 1/9, p 0.35 |

The 14-day merge was my choice after seeing the data. Show it beside the preregistered result, not in place of it.

**D. Same-day events count as "preceding" at lag 0-1.** Two of the five document_release hits (2025-09-02, 2026-07-28) are same-day only. After merging clusters, what remains is mostly same-day. Order within a day is unknown, so this lag cannot support "precedes". Same-day hits also enter the reversed placebo, so a purely same-day link would fail it. Label the lag "same or previous day" and add a 1-1 day lag.

**E. The null draws days unevenly inside strata. (Moderate.)** Each event moves to the *nearest* free day of its stratum, so days beside long stretches of the other recess status collect extra events: 0.22x to 3.9x the even rate. Expected rates at 0-1 days move by -17% to +35% for the middle 90% of series, less at longer lags. This is the fault already fixed at quarter edges. An even draw within the stratum, or shifts that match weekday and recess, would remove it.

**F. False alarms run above 5% when onsets are truly unrelated.** Fake onset calendars, real precursors, project code at 2,000 simulations:

| How fake onsets were made | calendars | false alarm, 5+ days | false alarm, all series |
|---|---|---|---|
| Project's own null | 200 | 7% | 5% |
| Even draw in stratum | 300 | 8% | 13% |
| Circular shift | 300 | 10% | 22% |
| Rising trend | 100 | 12% | 16% |

Errors run toward false positives, so they do not explain the null result. Raw p<=.05 rates at 1-14 days were 2-4% everywhere: conservative, because few hit counts are possible.

**G. The random controls are a weak calibration test.** (1) They were made by the same shuffle-and-snap method as the null, so they share its flaw. (2) They drift less over time than real series (quarterly unevenness, median chi-square 3.0 against 4.4; 90th percentile 9.1 against 15.6). (3) All are scored against one onset calendar, so they are not independent: the pass rate varies between calendars with SD 1.5-1.8%, not the binomial 1.1-1.2%. (4) Discreteness puts the expected rate near 2.5%, not 5%, so the stop rule is slow to notice trouble. Use many fake onset calendars instead (`calib_reps.py`).

**H. A silly control survives in the trend null:** random_097, 0-1 days, corrected p 0.0175. One in the 24 outcome x null x direction tables is not alarming, but it must be reported, and "nothing survives" should read "nothing real survives".

**I. Do not use the normal approximation for Benjamini-Yekutieli on sparse pairs.** A one-event series here has z = 8.5 and a simulated p between 0.0001 and 0.003; the normal tail gives about 1e-17. It would create false discoveries. Limit it to pairs with a large expected count, or use more simulations.

**J. Smaller points**
- `C[X > 0] = 1` in merge.py marks a masked day as observed when an event is known there. In October 2026 this keeps 6 days for OUTCOME_B, all of them strike days, which leans toward hits. Mask the whole month.
- October 2026 is masked for outcome B but not for outcome A, although an undated strike there could affect a 30-day quiet period.
- control_dairy has no event in the last 187 days, all counted as observed. Check that this is real and not a collection gap.
- Buildup, failed-talks and evacuation rows came from collectors who were looking for strikes, so they may be found more often near strikes. This could inflate their apparent predictive value in the hazard model. I did not measure it.
- "Recess" is a day when *either* chamber is off, including 4-6 day breaks: 60% of weekdays. It is a weak control for whether Congress is working.
- 17 series are exact duplicates of another. Harmless for maxT, but count them once in "how many passed".
- outcome_scan.py tests only for *more* hits than expected. Series that precede onsets unusually rarely are never reported.
- Its docstring says it sees opaque ids only; it also reads names and families.

## Checked and found correct
- Left-edge exclusion, and exclusion of windows that touch a missing day.
- Exact counts and stratum totals in simulated calendars.
- The reversal of outcome, precursors, masks and segments. Reversal is a direction check, not a true placebo: strikes really do cause later events.
- **Which side to simulate.** Redrawing the outcome is right for maxT, since it keeps overlap among precursors. Redrawing the precursor in pairs.py is acceptable, but gives different p-values for the same pair: 28 of 244 differ by more than 2x with identical counts (document_release 0-1: 0.0017 against 0.0052). Name one as official. The pairs.py block sizes for series of 60-200 days were tuned only on outcome B.

## 4. Planted effect (project code, 40 copies of a 26-day series, 10,000 simulations)
| Planted window | onsets preceded by design | lift | raw p<=.05 | maxT<=.05, same lag |
|---|---|---|---|---|
| 1-3 days | 0 of 11 | 1.1 | 10% | 0% |
| 1-3 days | 7 of 11 | 6.0 | 100% | 62% |
| 1-3 days | 9 of 11 | 7.4 | 100% | 100% |
| 1-7 days | 11 of 11 | 4.2 | 100% | 32% |
| 1-14 days | 0 of 11 | 1.0 | 5% | 0% |
| 1-14 days | 11 of 11 | 2.5 | 100% | **0%** |

Moving 10 onsets to follow an existing random series gave corrected p 0.03; restoring the real onsets gave 1.0. The code finds strong short-lag effects and finds nothing when they are removed. The 10% in row one is 4 of 40 copies.

## Not checked
Event dates and sources; the trend null, outcome B and other outcome-A definitions beyond reading the published tables; the full pairs output; holdout, hazard, Hawkes and Benjamini-Yekutieli code; anything built after frozen_v1. I had seen the project's results before choosing the cluster analysis. The project's 18 tests passed when I ran them.
