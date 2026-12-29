# Notes for executive_context.csv

Window: 2017-01-20 to 2026-12-29. 5,493 rows. Collected without looking up U.S. strike dates. The official digest and headline archive do mention U.S. military action, and some of those lines were seen incidentally; none was used to choose a row.

## Sources and what ends when
| Type | Main source | Covers |
|---|---|---|
| Presidential trips, leader calls and meetings | GovInfo DCPD "Digest of Other White House Announcements" and individual document titles | to 2026-12-18 |
| Nominations, bill signings | GovInfo DCPD lists | to 2026-12-18 |
| Confirmations, recess | Senate vote menus, Senate and House floor records | to mid-December 2026 |
| Secretary of State trips | Office of the Historian travel file (to Feb 2025), then state.gov pages seen only in search results | to 2026-12-02 |
| Pardons | Justice Department lists | per lists |
| Vetoes | senate.gov (Trump 2019-2021), DCPD messages (others) | to 2025-12-30 |
| Foreign attacks 2025-26, military firings, shutdowns, elections | headline archive plus web search | archive ends about 2026-11-24 |

GovInfo is one publisher, so most rows are "low: single source" although the source is official. "High: two sources" means two different publishers, or an official record plus a headline of the same event matched by name and date.

## Rules used
- Trip: leaves the Washington area until return. About 250 Washington-area outings are excluded. Residence and Camp David trips have their own subtype.
- Leader contact: one sentence must have the President (or he, they, the Vice President) as subject, a contact verb, and the leader as object. Purpose clauses, negations and planned or cancelled contacts are excluded.
- Leader rows with subtype "in-person greeting, ceremony or photo only" (250) are not evidence of talks. Drop them for a strict "meeting" series.
- "During the day" in the digest means the time of day is not given; the date is still the heading date.
- Recess: four or more full days between working sessions. Pro forma sessions do not count as work. Long weekends of 4 to 6 days have a separate subtype.
- Foreign attack: at least 25 reported killed in one attack or clash, not by the U.S., plus war starts, ceasefires, coups and governments falling. Strikes below 25 deaths that crossed into another state are kept under their own subtype.
- U.S. Eastern dates. Shifted only when a source gave the local time (for example India's strikes, Israel's strikes on Iran, Russia's invasion, Christchurch). Other foreign rows keep the local date.

## Corrections requested by the coordinator
1. Leader parser rewritten to the rule above. Digest rows went from 1,507 to 1,793. 14 old rows were removed or reclassified, including Maduro 2025-02-26 (an oil concession notice, not a meeting). About 300 were added, mostly greetings and ceremonies that the old pattern missed.
2. Entries without a specific day: none exist; every digest entry sits under a day heading. The relative-time phrases found describe the topic, not the contact. Maduro call 2025-11-21: the date is the digest heading. Press reports of 2025-11-28 say only "last week", and Maduro on 2025-12-03 said "about 10 days ago". The day therefore rests on the digest alone.
3. Hand check of 60 random leader rows (seed 20261229) against the quoted text: 0 false contacts; 1 of the first 30 had a labelling problem, since fixed. The same agent wrote the parser and did the check. Rows taken from document titles after that check (2021-2024) were sampled separately: at least 25 of a random 30 were read, 0 false.
4. Other digest types: all 57 departure rows read, 0 false, 2 labelling errors fixed. 153 travel sentences without a direct presidential subject read, none had created a trip. Two trip errors found and fixed (2021-01-20 attributed to the wrong President; announcement dates later than the trip).

## Coverage gaps by office
- President: strong for 2017-01-20 to 2026-12-18. Nothing after that.
- Vice President: thin. 20 foreign trips in total, not complete for any holder. No domestic trips are recorded for any Vice President; this is not zero (Wikipedia counts 47 for Vance by 2026-02-08).
- Secretary of State: complete to January 2025. From February 2025, dates come from state.gov search results; Rubio's trips accompanying the President in 2026 were not verified as separate trips. Two trips have only a month.
- Secretary of Defense: thin. 21 trips. 2022 has none and 2024 has none; both had travel. Announced or partly dated trips left out: Hegseth June, October and November 2025, and June and August 2026; Austin 2022 and 2024; Mattis October 2017 to January 2018; Esper August 2020.
- Personnel: Biden's nominations of 2021-01-20 are missing from the official list and are not in the file; their confirmations are. Departures not dated by the digest were added only where a source was found. Senior military firings 2017-2024 were searched only case by case.
- Foreign attacks 2017-2024: partial. The searches named events already known to be large, so this part is a convenience sample, not collected by rule. Do not compare its rate with 2025-26 or use it as a control series.
- Foreign attacks 2025-26: found in English-language headlines, so attacks in less covered countries are missed. Many dates are publication dates; the description says so. The war with Iran in 2026 was not coded because the U.S. took part. None after 2026-11-08.
- Elections: 2017 California 34th, 2018 Texas 27th and the Mississippi Senate runoff could not be dated from sources seen. Regular state governor races held in November 2018, 2020, 2022, 2024 and 2026 are covered only by the general-election row.
- Domestic Cabinet travel other than State and Defense was not in scope.

## Conflicts between sources
- 2019 shutdown end: 2019-01-25 here; one press item says the 19th.
- 2025 shutdown end: signed late 2025-11-12, offices reopened 2025-11-13.
- Noem: resignation announced 2026-03-05, last day 2026-03-31. Gabbard: announced 2026-05-22; effective date given as June 19 or June 30.
- Kabul ambulance bombing: 2018-01-27 or 28. Tigray war: 2020-11-03 or 04.
- Kabul hospital strike 2026-03-16: Afghan authorities say 400 killed, the UN over 100.
- Rubio to Israel 2026-03-02: announced, but absent from the official mileage list, so not recorded.

## Sites that failed
presidency.ucsb.edu, history.state.gov, history.defense.gov, api.govinfo.gov, congress.gov, rollcall.com, crisisgroup.org, apnews.com, state.gov and web.archive.org refused requests. Wikipedia rate-limited and was stopped. Pages from these sites are cited only where search results showed the text. One dataset file (huggingface.co, Mastung 2018) is a weak source.
