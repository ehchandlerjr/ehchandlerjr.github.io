# The milk test: what comes before new U.S. military action?
Data: January 20, 2025 to December 28, 2026, with checks back to 2017. Written December 29, 2026.

## The short answer
**Nothing in the real world passed.** We scored 696 event series, from Epstein news to dairy bills. No real series came before new military actions more often than luck allows once we corrected for how many things we tried.

**Epstein news looks perfect and means little.** It came within two weeks before all 11 new actions we could score. But it came within two weeks before 89% of *all* days. Chance alone predicts 9.8 of 11. Naming post offices scored 10 of 11.

**Epstein document releases are different. They are the strongest real-world pattern we found, and they are still not shown.** Five of 12 new actions came on the day of a release or the day after, against 0.9 expected. After correction, the chance of a result this strong somewhere in the search is 43%. We label it UNRESOLVED: not a lead, not disproved.

**The test is weak.** There were only 12 days with a new action. For common events, "not detected" is all anyone can say with this data.

## What counts as a new military action
A new campaign, a new country or a major escalation after at least 30 quiet days in that place. There were 13, on 12 days:

| Date | Where |
|---|---|
| Feb 1, 2025 | Somalia |
| Mar 15, 2025 | Yemen |
| Jun 21, 2025 | Iran |
| Sep 2, 2025 | Boats off Venezuela |
| Dec 19, 2025 | Syria |
| Dec 24, 2025 | Venezuela (date is "on or about") |
| Dec 25, 2025 | Nigeria |
| Feb 28, 2026 | Iran and Iraq |
| Mar 3, 2026 | Ecuador (joint operation; the U.S. role was reported as advisory) |
| May 15, 2026 | Nigeria |
| Jul 28, 2026 | Iraq |
| Dec 28, 2026 | Cuba |

The January 3, 2026 raid that captured Nicolás Maduro counts as part of the Venezuela campaign. Using it as the start date instead does not change the result.

## Where Epstein landed
| | All Epstein news | Document releases | Post office naming |
|---|---|---|---|
| New actions preceded within 14 days | 11 of 11 | 7 of 11 | 10 of 11 |
| Expected by chance | 9.8 | 4.2 | 9.7 |
| Rank for looks (of 696) | 68 | 189 | 106 |
| Rank for evidence | 223 | 4 | 192 |
| Best result, raw p | 0.10 | 0.0008 | 0.08 |
| Best result, corrected p | 1.0 | 0.43 | 1.0 |
| Label | UNRESOLVED (MILK if the rules are read the other way) | UNRESOLVED | MILK |

### Document releases: the case for taking it seriously
- Within 0 to 3 days, 7 of 12 actions followed a release, against 1.6 expected. We looked at that window after seeing results.
- Dropping any one action still leaves the 0 to 1 day result at p = 0.0075 or lower before correction.
- It adds to military buildups, failed talks and attacks on U.S. forces inside the sample.
- Only about 2% to 4% of control series do as well across our different analysis versions.
- Pooled back to 2017 under the broadest definition of a new action, it passes one correction (p = 0.03) and fails the other (p = 0.08).

### The case against
- Three of the matches are Syria, Venezuela and Nigeria in one December week. Those days were packed with releases because a law set a December 19 deadline. Counting one action per cluster leaves 3 of 9 at 0 to 1 days (p = 0.02 before correction) and 2 of 9 at 1 to 3 days (p = 0.27).
- Releases also came unusually often just *after* new actions. A one-way trigger would not do that. Shared busy periods would.
- Pooled back to 2017 and counted from the first day of each release wave, 1 of 31 actions followed within 1 to 3 days. Chance predicts 1.
- It was not confirmed in the last 40% of days: 1 of 3.
- It did not clearly improve predictions on days the model had not seen.
- For the six actions with a reported planning date, none was preceded by a release within 3 days of planning. About half a match was expected, so this says little.
- Two made-up random series and a stream of personnel-board paperwork had stronger evidence.

### Is there a mechanism?
A president could be tempted to change the subject, so we rate it PLAUSIBLE. We found no document, testimony or insider account linking a release to a strike decision. Critics have alleged it. Reported accounts point elsewhere:
- **Venezuela:** the Maduro raid was reported as approved in late December, then delayed by weather and the Nigeria strike.
- **Iran:** accounts credit Israeli pressure, intelligence and failed talks.

We read these reports as search excerpts, not full articles. Links are in `root_cause_review.md`.

## How the possible causes fit together
```mermaid
graph LR
  P[Political pressure] -.alleged.-> S[New military action]
  P --> E[Epstein news]
  L[Release deadlines and court dates] --> E
  E -.unproven.-> P
  T[Failed talks] --> S
  A[Attacks on U.S. forces] --> S
  I[Intelligence and allies] --> S
  D[Decision, weeks earlier] --> B[Buildup] --> S
  S --> A
  C[Busy periods and the calendar] --> E
  C --> S
```
Dotted lines have no documentary support. Timing alone cannot tell these paths apart.

## What survived
- **For new military actions:** no real series. One made-up random series passed one version of the correction, which shows how easily that can happen.
- **In two side definitions:** Cabinet confirmations came just before 4 of 21 "first strike after 30 quiet days" events, and 4 of 16 under a looser definition of a new action. Each passed one of four corrections and failed three. It failed for the main definition. We call it unstable.
- **For ongoing strikes:** attacks on U.S. forces cluster with strike days (72 of 202 strike days had an attack the same day or the next, against 44 expected). This passed in one direction only, attacks *after* strikes. That is what a fight looks like.
- **Across all pairs of events:** we tested 3,210,342 pair-and-window combinations, each under two chance models (6,420,684 tests). Between different kinds of events, 25 links passed correction under both. None involves a control and none involves new military action. They are Senate votes with bills, House passage with House votes, stock moves with market volatility, Iran talks with failed talks, presidential trips with leader meetings, and Epstein events with Epstein headlines. Another 135 links passed inside the same family, such as one kind of bill action with another.

## What didn't survive
- **Military buildups:** 9 of 11 within 14 days, 6.3 expected.
- **Failed talks:** 3 of 11, 2.7 expected.
- **McDonald's launches:** 8 of 11, 7.8 expected.
- **Dairy bills:** 5 of 11, 4.2 expected.
- **Full moons:** 5 of 11, 5.3 expected.
- **Three-step sequences and self-exciting models:** nothing real passed. An early version gave Epstein news a large boost. It gave full moons one too, so we fixed the model and both vanished.

Buildups and attacks have documented mechanisms. Failing here shows how weak this test is, not that they don't matter.

## Strangest correlations
- Federal health department notices came before 11 of 11 new actions, on average 1.7 days ahead. They also come before every other day.
- Post office naming ran 9 actions in a row.
- Post office bill, then an attack on U.S. forces, then a buildup: 6 of 11 actions, against about 1 expected. It fails correction.
- **One milk vote, three strikes.** The House passed the [Whole Milk for Healthy Kids Act](https://www.congress.gov/bill/119th-congress/senate-bill/222) on December 15, 2025. New military action followed in Syria, Venezuela and Nigeria within 10 days. It happened once, and the strikes came in a cluster, so one coincidence counts three times. The same cluster drives part of the Epstein document result.
- Merit Systems Protection Board rules had stronger evidence than any Epstein series.

All 25 joke timelines, with their misses, are in `results/spurious_timelines.md`.

## By administration
| | Days with a new action | Real series that pass |
|---|---|---|
| Trump, first term | 8 | none |
| Biden | 11 | none |
| Trump, second term | 12 | none |
| All together | 31 | none |

In the last 12 months, 2 of 5 actions followed a document release by 0 to 1 days. That is too few to test well.

## How far to trust this
- **Source check:** an independent reviewer checked 100 events and found an error in 6. It was 4 of 37 for hand-collected events and 2 of 63 for official feeds.
- **Statistics check:** a second reviewer recomputed 348 counts with no mismatches and found real flaws in our chance model. We fixed them and reran everything.
- **Controls:** made-up series pass the raw test 2% to 7% of the time for new actions, close to the 5% they should.
- **All pairs:** our first version let 173 links with made-up series through, because evenly spaced events like full moons fooled it. We added a second test, and no control passes now.
- **Planted effects:** the pipeline finds a strong planted signal at 1 to 3 days and misses one at 1 to 14 days.
- **Size of effect we could see:** an event that covers 10% of days would need to come before new actions about 6.6 times as often as chance. At 30% of days, about 3 times. At 50% or more, no effect is large enough to pass.
- **We were not blind.** We knew many of the strike dates when writing the plan, and the document-release finding was singled out after seeing results.

## What the data can't tell us
- **Why any strike was ordered.** That takes dated decision records.
- **What was on private calendars.** Official schedules and State, Pentagon and combatant command releases are missing, and marked MISSING.
- **Exact Iran strike dates in October 2026.** Sources gave none, so that month is left out of the strike-day tests.
- **Anything about polls or Federal Reserve meetings.** We could not collect them.

## What you could unlock
1. **Dated planning records or good reporting on when each strike was approved.** This would do the most to settle the Epstein question.
2. **An ACLED account, and access to airwars.org, longwarjournal.org, newamerica.org and thebureauinvestigates.com,** for fuller strike lists.
3. **Strike lists saved by hand from the AFRICOM, CENTCOM and SOUTHCOM sites,** which refuse automated requests.
4. **White House, State and Pentagon schedules, and FOIA calendars.**
5. **A congress.gov API key and access to api.govinfo.gov,** for hearings.
6. **Access to federalreserve.gov and a polling source.**
7. **Access to oversight.house.gov, presidency.ucsb.edu, history.state.gov and general news sites,** to read full articles instead of excerpts.

The best test needs no access at all: keep the document-release rule exactly as it is, and see whether it holds for the next ten new actions.
