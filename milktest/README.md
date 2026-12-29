# The milk test
What comes before new U.S. military action, tested against dairy bills, McDonald's launches and 200 made-up random series.

- Start with **report.md** (plain English). The dashboard source is in `site/`.
- Plan: `prereg.md` (checksum in `prereg.md.sha256`). Every change to it: `deviations.md`.

## What is where
| Item | File |
|---|---|
| Event database, 2017 to 2026 | `results/database/*.csv.gz` |
| Coverage by office and month | `results/coverage_matrix.csv`, `results/coverage_thin_periods.csv` |
| Codebook, agreement check | `codebook.md`, `results/kappa_detail.csv` |
| Every pair tested, all windows | `results/all_pairs/*.parquet` |
| Strongest pairs with trigger rates | `results/pairs_top.csv.gz` |
| Outcome tests, raw and corrected | `results/outcome_scan.csv` |
| Leaderboards and scorecards | `results/leaderboard_A.csv`, `leaderboard_B.csv`, `scorecards.csv` |
| Spurious timelines with their misses | `results/spurious_timelines.md` |
| Root cause review | `root_cause_review.md` |
| Independent checks | `results/independent_stats_review.md`, `results/audit_report.md` |

## Rebuild
`sh run_all.sh CACHE` where CACHE holds the raw downloads made by `code/collect.py` and `code/collect_ofac.py`. Seeds are fixed. Add `secondary` to skip the merge and the two long searches. Tests: `python3 -m pytest tests`. They plant a real effect and check that the pipeline finds it.

## Reading the numbers
Zero in the coverage matrix means the source was checked and nothing was found. MISSING means it was not checked or could not be reached. It never means nothing happened.
