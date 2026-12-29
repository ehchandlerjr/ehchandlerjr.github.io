# epstein_scandals.csv: collection notes (2026-12-29)

451 rows: 314 type=epstein, 137 type=scandal. Four rows have no date_occurred because the day was not verified.
Collected blind: no military-action dates were looked up for this file. Unavoidable exposure: the headline corpus and
some search results mention military events in passing. No row was selected or dropped because of them.

## Inclusion rules
**type=epstein**: any dated event about the Epstein/Maxwell case or its fallout: releases, filings, rulings, arrests, deaths,
subpoenas, depositions, votes, bills, vetoes, official statements, major first-report stories, resignations tied to it.
Includes foreign fallout (country column) and private-sector fallout. Reaction and opinion pieces are excluded.

**type=scandal**: executive-branch officials of the administration in office (president, VP, Cabinet, senior White House staff,
agency heads, sub-cabinet, U.S. attorneys, ambassadors), when the event is: a first major report; a resignation, firing or
withdrawal tied to misconduct, ethics or a public controversy; an indictment, plea or conviction; an inspector general, GAO or
OSC finding; an impeachment or special-counsel milestone. Same rule for all administrations.
- Included and labelled in the description, so they can be filtered: "(former official)" = finding published after the
  official left; "(prosecution of Trump critic)" (Comey, James, Bolton) and "(prosecution of president's political opponent)"
  (Trump under Biden's DOJ).
- Excluded: members of Congress, routine departures, policy-protest resignations, state-court cases.
- Epstein-only items (Acosta 2019, Bondi's removal 2026) are in type=epstein, not duplicated as scandal.

## Subtypes
document_release, court, congress, executive_statement, media_report, personnel, ig_finding (scandal only), other.
"other" holds deaths, special-counsel appointments and reports, watchdog reviews opened, compensation funds.
"court" includes arrests, investigations opened and searches. The 2023 DOJ OIG report on Epstein's death is epstein/other.

## Sources and method
- 2017-2024: web search plus the text of Wikipedia articles. **2017-2024 is a list of landmark events, not a census.**
- 2025-01 to 2026-11-24: RSS headline corpus (CBS, The Hill, NPR, Politico, BBC), publication time converted to Eastern, plus Wikipedia, House Oversight and Senate Finance pages.
- 2026-11-25 to 2026-12-29: web search only.
- Most rows rest on a headline or search snippet; most articles were not opened in full. For live-event headlines,
  date_occurred is the publication date, which may be a day late for evening or overseas events.
- "cited article not opened" in source_type: date and URL come from Wikipedia text citing that article.
- "high: two outlets" means two different news domains. It does not rule out a shared AP story.

## Uneven coverage (matters for any rate comparison)
Counts by year reflect source density as well as real activity. 2025-2026 had a headline corpus, 2017-2024 did not.
Do not read the 2025 jump as a pure change in event rate. Use within-2025/26 analysis or a sensitivity test.

## Gaps
- 2017: no Epstein row. Two 2017 civil-case events (Ransome suit filed, Giuffre v. Maxwell settled) are known only by year.
- Known events left out because the day was not confirmed: OPR probe opened (Feb 2019), 11th Circuit panel (Apr 2020) and
  en banc (Apr 2021) rulings, victims' bank suits (Nov 2022), Deutsche Bank $75M settlement (about 2023-05-17/18),
  Maria Farmer suit (May 2025), Speaker Johnson's "FBI informant" remark (early Sep 2025), survivors' privacy ruling (2026).
- Dershowitz: outcome of the interview requested for 2026-09-02 not found.
- Biden-era and first-Trump-term scandals are under-collected, especially IG findings and sub-cabinet departures.
- IG and GAO findings were not taken from the oversight.gov or GAO databases, so ig_finding is far from complete.
- Thin months for Epstein: Aug 2026 (3), Sep 2026 (3), Nov 2026 (4), Dec 3-15 2026 (2). Scandal: Jul 2026 (0), Dec 2026 (0). Zero here means none found, not none happened.
- RSS corpus holes: 2025-07-19 to 26, 2025-10-22 to 28, 2025-11-25 to 12-02 (partial), 2026-02-27 to 03-02, some days in Sep 2026.
  Rows in those windows come from Wikipedia or official pages.

## RSS corpus contamination (affects other users of it)
CBS items stamped about 2025-05-28 to 06-13 include old stories re-published with new dates (2019-20 impeachment, Mueller,
Epstein autopsy, Prince Andrew's office). Excluded here. Anyone counting headlines in that window should drop or flag them.

## Date conflicts
- Epstein death ruled suicide: news says 2019-08-16, Wikipedia 08-15. Used 08-16.
- Tom Price jet story: Sep 19 or 20, 2017. Used 19.
- Atkinson firing: notified 2020-04-03; some lists use 04-07.
- Clintons agree to testify: BBC/Hill timestamps are the night of 2026-02-02 Eastern; others say 02-03.
- Clinton deposition video: 2026-03-02 or 03-03.
- New Mexico ranch inquiry reopened: BBC item 2026-02-19 Eastern; Wikipedia says 03-12. Used 02-19.
- Staley interview: committee list 2026-07-23, another report 07-24. Used 07-23.
- Garcia records demand: 2026-12-17 or 18. Used 18.
- First Epstein files bill House vote: 427-1 in contemporaneous reports; one Wikipedia article says 421-1.
- DOJ Dec 2025 releases: outlets differ on Dec 22 or 23 for the 11,000-document batch.

## Sites that failed or refused (not worked around)
Fetch blocked: pbs.org, oversight.house.gov, congress.gov, api.govinfo.gov, archived White House sites (search snippets used instead).
Wikipedia returned 429 for: Virginia Giuffre, Jean-Luc Brunel, United States v. Ghislaine Maxwell, Epstein client list,
2025-2026 Epstein files releases. filmdaily.co judged unreliable and not used.

## Checks run
Automated: 15 columns, dates in range, description under 300 characters, every source URL present in saved search results or
downloaded text. Directly fetched and confirmed: Senate vote 316 of 2026-12-17 (veto override, 98 yeas).
Not done: opening every cited article to confirm its date.
