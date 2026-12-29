# iran.csv: collection notes (2026-12-29)

## Rule used
- us_strike = U.S. fire on Iranian territory, or on Iranian forces, vessels or advisers anywhere. One row per Eastern-time day.
- Disabling commercial or blockade-running ships is a separate type, `blockade_enforcement`. Tankers hit on 2026-09-05 and 09-08 are coded us_strike, with a note that they could be moved.
- The 2026-02-03 shootdown of an Iranian drone is coded attack_on_us_forces, not us_strike.
- date_earliest_planning is filled on two rows only (2025-06-21, 2026-02-28). It is the earliest reported stage found, not proof of when planning began.

## Sources
- Main sources: CFR Global Conflict Tracker alerts (40 pages, downloaded); Just Security Early Edition digests, 2025-01-20 to 2026-12-22, searched for Iran items; RSS headline archives (CBS, NPR, BBC, Politico, The Hill), 2025 and Jan-Nov 24, 2026, keyword-searched. 2025 RSS was still downloading when used. About 30 web searches for the rest.
- CFR page numbers (`?page=N`) drift as new alerts are added. Match on date and title.
- CFR and Just Security are digests and can rest on the same wire story. "high" means two digests or outlets agree, not that two original reports were checked.

## Periods and gaps
- 2025-06-22 to 2026-02-27: no U.S. strike on Iran found.
- 2026-03-01 to 04-06: 22 of 37 days rest on the Pentagon's "38 days of combat operations" only. They are not independent observations.
- 2026-04-08 to 05-03: no U.S. strike found.
- 2026-10: WSJ, via Iran International, reported a series of unacknowledged strikes before Nov 2. No dates were found. One undated row; October strike days are missing, not zero.
- After 2026-11-24 no RSS; after 2026-12-22 no Just Security. Late December rests on web search and is thin.
- No Just Security edition on weekends, holidays, or 2025-12-22 to 2026-01-02. Seven 2025 editions with unusual URLs were not parsed.
- attack_on_us_forces is incomplete for March 2026 (militias claimed 27-29 attacks a day; only named events are listed), for July's daily exchanges, and for militia drone attacks before 2026-07-28. Houthi attacks on U.S. ships in 2025 are NOT included.
- us_buildup is a list of reported moves, several dated by report, not by movement. Withdrawals are included with subtype `withdrawal`.

## Sites that failed
- Blocked by network policy: globalsecurity.org, understandingwar.org, criticalthreats.org, armedconflicts.org, aljazeera.com, longwarjournal.org, iranprimer.usip.org, crisisgroup.org, congress.gov, commonslibrary.parliament.uk. HTTP 429: en.wikipedia.org. HTTP 403: one news.usni.org article, Just Security's API. Al Jazeera and similar rows rest on search-result text, not the full page.

## Source conflicts
- Midnight Hammer: June 21 (ET) vs June 22 (local), 2025.
- First 2026 ceasefire: April 7 (ET) vs April 8 (Iran).
- June memorandum: digital signing June 14 vs remote signing the evening of June 17.
- End of the July campaign: last nightly strike July 23; one more wave July 29 ET (July 30 local). NYT dates a Qeshm house hit to Thursday July 30, which fits local time. Wikipedia's range runs to July 31; no support found for July 31.
- 2026-05-04 boats sunk: 6 (CENTCOM) vs 7 (Trump). 2026-06-05 strikes: some say June 6.
- 2026-11-06/07 Qeshm: unclear whether Trump confirmed these or the Nov 2 strikes.
- 2026-11-08, 11-12, 11-20: Iranian claims only.
- 2026-11-29 sea drone: a Fox report says Oct 29; CENTCOM says Nov 29.
- Last strikes before Nov 2: AP says early September; WSJ says others followed. A NewsLantern page headlined a "September offensive"; not corroborated, not used.
- 2026-12-21 Iraq strike: three or four killed. IRGC also claimed a failed U.S. incursion near Jask about then; unconfirmed, not a row.
- 2026-11-21 Bahrain attack: Saturday (Just Security) vs Nov 22 (CFR). 2026-12-24 Kuwait attack: one summary says Dec 25.
- April Islamabad talks: 21 hours (Vance, via CFR) vs 16 (Just Security).
