# Deviations from prereg.md

- 2026-12-29T02:37:38Z Null model implementation: gaps are shuffled and wrapped at a random offset, then each event moves to the nearest free day in its weekday-by-session stratum. Count and stratum margins are exact; spacing is approximate. Decided on synthetic data before any real outcome was scanned.
- 2026-12-29T02:37:38Z White House, Pentagon, CENTCOM, SOUTHCOM, AFRICOM, State, McDonald's corporate and USNI refuse automated requests. News reports and published timelines replace them; affected office-months will be marked MISSING.
- 2026-12-29T02:37:38Z Iran and other strike collectors know what they are collecting; the Epstein, controls and context collectors were told not to look up strike dates.

- 2026-12-29T02:39:11Z News archive gaps are NOT random with respect to the question: missing 2025-07-19..26 and 07-29..30 and 2026-01-31..02-02 (heavy Epstein coverage), 2026-02-27..28 (start of the Iran war), and everything after 2026-11-24. News-volume tests will mask these days, and will be repeated with GDELT volume and with the gaps bounded at low and high values.

- 2026-12-29T02:48:43Z Outcome A date variants, set before any scan: Ecuador onset is 2026-03-03 (operation begins) in the primary definition and 2026-03-06 (first reported strike) in a sensitivity run. Venezuela onset is 2025-12-24 (CIA strike, "on or about") in the primary definition and 2026-01-03 in a sensitivity run. Honduras is excluded from outcome A: undated and unconfirmed. Cuba 2026-12-28 is included, but the last day of data gives it no follow-up, so it can only be used as an outcome, never as a precursor.
- 2026-12-29T02:48:43Z Yemen 2025: 15 of 53 campaign days have no specific source and are masked, not counted as days without strikes. Somalia is incomplete against AFRICOM's own totals (176 dated days), so outcome B is also run without Somalia.

- 2026-12-29T02:57:22Z CBS headlines dated 2025-05-28 to 2025-06-14 dropped: verified re-publication of old stories (up to 319 items a day against about 100 normally). This window precedes the June 2025 Iran strikes, so keeping it would have biased news-volume tests.
- 2026-12-29T02:57:22Z Epstein event density differs by source before and after 2025 (web search only before). Epstein tests run within 2025-2026 only; earlier years are a separate, labelled sensitivity run.
- 2026-12-29T02:57:22Z Added before any scan, because Epstein events are so frequent that long windows are nearly always filled: Epstein is also tested by subtype and as "major days" (days with 3 or more separate rows), and in reverse as a count of events in the window. The preregistered any-event test stays primary.

- 2026-12-29T02:58:14Z controls.csv: McDonald's launches are PARTIAL, not "every" launch: menu items were found by item search, so publicized launches are over-represented. Happy Meals (near complete, by rule) are scored as their own series beside all launches. No control row is rated high confidence and pages were not opened, so controls join the source audit. 2026 movie ranks are provisional.
- 2026-12-29T02:58:14Z Process error: the controls collector kept retrying Wikipedia after repeated rate-limit refusals, against our own rules. It has stopped; Wikipedia is not queried again in this project.
- 2026-12-29T02:58:14Z Added before any scan: every series on the leaderboards is shown beside its base coverage (share of all days that fall in its look-back window), since pooling frequent series fills long windows by itself.

- 2026-12-29T03:01:16Z GDELT has no files for 2025-06-14 to 2025-07-01 (404 at the source), which spans the June 2025 Iran strikes. Masked. The headline archive covers those days (without CBS through 06-14), so it is the only news-volume source for that onset; GDELT is the only one after 2026-11-24. Neither alone covers every onset, so news-volume results are reported per source and never spliced.
- 2026-12-29T03:01:16Z DOJ releases are downloading newest first. Until complete, DOJ days before the oldest fetched page are masked.

- 2026-12-29T03:02:28Z Outcome A is now computed by code/outcomes.py. A first draft counted "continuing" strikes after a quiet spell, which the prereg does not allow and which reporting gaps in Syria would inflate; corrected before any scan. A_primary follows the prereg; A_loose and A_quiet30 are sensitivity versions.
- 2026-12-29T03:02:28Z Open item: Somalia 2025-02-01 and other first-in-window strikes need the 2017-2024 file to show 30 quiet days before them. Iraq 2026-02-28 shares its day with the Iran war, so outcome A has fewer distinct days than onsets, and days are what is tested.
- 2026-12-29T03:02:28Z October 2026: U.S. strikes on Iran reported (WSJ, Washington Post) without dates. The month is masked for outcome B, so the 2026-11-02 "resumption" may not follow a real quiet period.
