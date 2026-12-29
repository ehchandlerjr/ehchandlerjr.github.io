# strikes_other.csv: collection notes

Window: 2025-01-20 to 2026-12-29. Scope: U.S. strikes, raids and new operations outside Iran and outside the boat-strike campaign, plus related buildup, attacks on U.S. forces, evacuations and negotiations.

## How to read the rows
- `us_strike` is one row per country per day, not one row per strike.
- Two-day ranges get a row for each day. Ranges of three or more days get a row for the first and last day only, flagged in the description. This undercounts strike days.
- Rows with an empty `date_occurred` are events whose day was not found. Do not use them in date-based tests.
- Dates should be U.S. Eastern. Many Yemen, Iraq and Somalia sources give local dates, so a night strike can be one day late. Rows say so where it was visible.
- Some buildup and evacuation rows use the report date because the event date was not given. The description says so.
- `date_earliest_planning` is the earliest reported planning or authorization step found, not the true start of planning.
- `us_buildup` includes some non-movement events: threats, authorizations, blockade steps, tanker seizures, withdrawals. Filter on `subtype`.
- Most dates come from search-result text, not from opening the page. Search results sometimes carry unrelated sidebar text.

## Completeness by country
- Somalia: 176 dated strike days. AFRICOM counts 124 strikes in 2025 and at least 107 in 2026 through December 9; New America counts 126 and 113. Several strikes a day and shortened ranges explain part of the difference, but the remainder was not reconciled. Thin: late February 2025, August 2025 (an undated two-week Puntland operation), September 2026.
- Yemen: 38 strike days out of a 53-day campaign (March 15 to May 6, 2025). Officials and the press said strikes were daily. Days with no specific source: March 18, 21, 26, 27, 31; April 3, 4, 10, 11, 18, 21, 23, 25, 26; May 6. Treat these as missing, not as zero. A campaign-level variable is safer than day rows.
- Iraq: 2026 militia strikes (February 28 to April 7) are mostly unclaimed. Iraq counted 138 attacks attributed to the U.S. by April 7; this file has 29 days for that period. Some may have been Israeli or Saudi. No source found for March 5-8, 11, 17, 20, 26, 30 and April 3.
- Syria: CENTCOM cited about 80 operations in the six months before December 2025. Only named or announced ones are here.
- Nigeria, Ecuador, Venezuela, Cuba: announced strikes look complete; joint ground operations are not.
- Attacks on U.S. forces: very incomplete. CENTCOM reported more than 600 attempted attacks in February-April 2026; this file has 9 Iraq rows for that period. Attacks tied to the Iran war are left to the Iran file.
- Evacuations: only posts that searches surfaced. Not a full list of ordered departures. Gulf and Israel departures belong with the Iran file.

## Searched, no confirmed U.S. strike found
Mexico, Colombia, Guatemala, Panama, Jamaica, Pakistan, Afghanistan, Libya, Mali, Lebanon. Honduras has one reported, unacknowledged operation with no date. No U.S. strike in Yemen was found after May 2025.

## Conflicts between sources
- Nigeria raid: May 15 Eastern, May 16 local. Wikipedia adds a May 20 strike not found elsewhere. The May 30 strike has no AFRICOM release.
- Ras Isa, Yemen: April 17 or 18, 2025. Sanaa market, April 20: U.S. blamed a Houthi missile.
- U.S.-UK strike in Yemen: April 29 or 30, 2025.
- Syria raid: September 18 or 19, 2025; raid or airstrike.
- Akashat, Iraq: March 11 or 12, 2026. Habbaniyah: March 24 or 25, 2026.
- Joint U.S.-Saudi strikes in Iraq: July 28 or 29, 2026.
- Jurf al-Sakhr explosion, December 24, 2026: U.S. denied a strike, so it is not recorded.
- Venezuela dock strike: "on or about" December 24, 2025.
- Nigeria troop arrival: February 13 or 16, 2026.
- Ecuador raid, September 23, 2026: Ecuador said joint; the Pentagon said no U.S. forces took part. Not recorded as a strike.
- Cuba: officials said no more strikes were planned; Trump said "Phase 1" was not the end.
- Somalia: day disputes for May 3/4 and April 24, 2025; July 5/8, August 7, September 24/25 and November 12-15, 2026. AFRICOM denied strikes alleged on May 21 and September 3, 2026.
- Countries struck in 2026: Reuters/Military.com list eight; other outlets list nine, one including Yemen.

## Sites that failed
- africom.mil refuses automated requests; not fetched.
- Blocked by this session's network policy: airwars.org, newamerica.org, longwarjournal.org, criticalthreats.org, defconlevel.com, stripes.com. Used through search-result text only.
- en.wikipedia.org returned HTTP 429 three times; stopped. Used through search-result text only.
- FDD, Critical Threats and New America were not read as full lists.
