# Source audit of 100 events

Checked 2026-12-29 against evidence gathered by the auditor. The sample is stratified equally by source, so the overall rates below are **not** database-wide rates; the weighted table is the estimate for the database.

## Overall
| Question | Yes | Wrong: k/n = rate [95% Wilson] | Could not verify [95% Wilson] |
|---|---|---|---|
| event_ok | 99 | 1/100 = 1.0% [0.2, 5.4] | 0/100 = 0.0% [0.0, 3.7] |
| date_ok | 97 | 3/100 = 3.0% [1.0, 8.5] | 0/100 = 0.0% [0.0, 3.7] |
| url_supports | 98 | 0/100 = 0.0% [0.0, 3.7] | 2/100 = 2.0% [0.6, 7.0] |
| type_ok | 97 | 3/100 = 3.0% [1.0, 8.5] | 0/100 = 0.0% [0.0, 3.7] |
| any of the four wrong | | 6/100 = 6.0% [2.8, 12.5] | |

"Could not verify" is counted separately and never as correct. No cited URL was found to contradict its row.

Collected by hand or search (boats, iran, strikes_other, context, epstein_scandals, controls): any error 4/37 = 10.8% [4.3, 24.7]. Bulk official feeds: any error 2/63 = 3.2% [0.9, 10.9]; date errors 0/63 = 0.0% [0.0, 5.7].

## By source
| Source | n | event wrong | date wrong | URL wrong | type wrong | could not verify |
|---|---|---|---|---|---|---|
| bill | 7 | 0/7 = 0.0% [0.0, 35.4] | 0/7 = 0.0% [0.0, 35.4] | 0/7 = 0.0% [0.0, 35.4] | 0/7 = 0.0% [0.0, 35.4] | 0/7 = 0.0% [0.0, 35.4] (URL only) |
| boats | 5 | 1/5 = 20.0% [3.6, 62.4] | 0/5 = 0.0% [0.0, 43.4] | 0/5 = 0.0% [0.0, 43.4] | 0/5 = 0.0% [0.0, 43.4] | 0/5 = 0.0% [0.0, 43.4] (URL only) |
| context | 7 | 0/7 = 0.0% [0.0, 35.4] | 1/7 = 14.3% [2.6, 51.3] | 0/7 = 0.0% [0.0, 35.4] | 1/7 = 14.3% [2.6, 51.3] | 2/7 = 28.6% [8.2, 64.1] (URL only) |
| control_dairy | 6 | 0/6 = 0.0% [0.0, 39.0] | 0/6 = 0.0% [0.0, 39.0] | 0/6 = 0.0% [0.0, 39.0] | 1/6 = 16.7% [3.0, 56.4] | 0/6 = 0.0% [0.0, 39.0] (URL only) |
| control_post_office | 7 | 0/7 = 0.0% [0.0, 35.4] | 0/7 = 0.0% [0.0, 35.4] | 0/7 = 0.0% [0.0, 35.4] | 0/7 = 0.0% [0.0, 35.4] | 0/7 = 0.0% [0.0, 35.4] (URL only) |
| controls | 7 | 0/7 = 0.0% [0.0, 35.4] | 0/7 = 0.0% [0.0, 35.4] | 0/7 = 0.0% [0.0, 35.4] | 0/7 = 0.0% [0.0, 35.4] | 0/7 = 0.0% [0.0, 35.4] (URL only) |
| disaster_declaration | 6 | 0/6 = 0.0% [0.0, 39.0] | 0/6 = 0.0% [0.0, 39.0] | 0/6 = 0.0% [0.0, 39.0] | 0/6 = 0.0% [0.0, 39.0] | 0/6 = 0.0% [0.0, 39.0] (URL only) |
| doj_release | 7 | 0/7 = 0.0% [0.0, 35.4] | 0/7 = 0.0% [0.0, 35.4] | 0/7 = 0.0% [0.0, 35.4] | 0/7 = 0.0% [0.0, 35.4] | 0/7 = 0.0% [0.0, 35.4] (URL only) |
| epstein_scandals | 6 | 0/6 = 0.0% [0.0, 39.0] | 1/6 = 16.7% [3.0, 56.4] | 0/6 = 0.0% [0.0, 39.0] | 0/6 = 0.0% [0.0, 39.0] | 0/6 = 0.0% [0.0, 39.0] (URL only) |
| fr | 6 | 0/6 = 0.0% [0.0, 39.0] | 0/6 = 0.0% [0.0, 39.0] | 0/6 = 0.0% [0.0, 39.0] | 0/6 = 0.0% [0.0, 39.0] | 0/6 = 0.0% [0.0, 39.0] (URL only) |
| iran | 6 | 0/6 = 0.0% [0.0, 39.0] | 1/6 = 16.7% [3.0, 56.4] | 0/6 = 0.0% [0.0, 39.0] | 0/6 = 0.0% [0.0, 39.0] | 0/6 = 0.0% [0.0, 39.0] (URL only) |
| presidential_document | 6 | 0/6 = 0.0% [0.0, 39.0] | 0/6 = 0.0% [0.0, 39.0] | 0/6 = 0.0% [0.0, 39.0] | 0/6 = 0.0% [0.0, 39.0] | 0/6 = 0.0% [0.0, 39.0] (URL only) |
| rollcall_house | 6 | 0/6 = 0.0% [0.0, 39.0] | 0/6 = 0.0% [0.0, 39.0] | 0/6 = 0.0% [0.0, 39.0] | 0/6 = 0.0% [0.0, 39.0] | 0/6 = 0.0% [0.0, 39.0] (URL only) |
| rollcall_senate | 6 | 0/6 = 0.0% [0.0, 39.0] | 0/6 = 0.0% [0.0, 39.0] | 0/6 = 0.0% [0.0, 39.0] | 0/6 = 0.0% [0.0, 39.0] | 0/6 = 0.0% [0.0, 39.0] (URL only) |
| sanctions_action | 6 | 0/6 = 0.0% [0.0, 39.0] | 0/6 = 0.0% [0.0, 39.0] | 0/6 = 0.0% [0.0, 39.0] | 1/6 = 16.7% [3.0, 56.4] | 0/6 = 0.0% [0.0, 39.0] (URL only) |
| strikes_other | 6 | 0/6 = 0.0% [0.0, 39.0] | 0/6 = 0.0% [0.0, 39.0] | 0/6 = 0.0% [0.0, 39.0] | 0/6 = 0.0% [0.0, 39.0] | 0/6 = 0.0% [0.0, 39.0] (URL only) |

With about six rows per source, zero errors still allows a true rate near 40%.

## Weighted by source size
| Question | Weighted wrong rate | 95% interval | Weighted could-not-verify |
|---|---|---|---|
| event_ok | 0.011% | [0.83%, 18.87%] | 0.00% |
| date_ok | 0.181% | [0.97%, 19.10%] | 0.00% |
| url_supports | 0.000% | [0.81%, 18.72%] | 0.21% |
| type_ok | 0.156% | [0.95%, 18.96%] | 0.00% |
| any of the four wrong | 0.241% | [0.97%, 18.88%] |  |

Intervals are from 20,000 draws of a Jeffreys posterior in each source (seed 20261229), because a Wilson interval does not apply to a weighted sum. Three feeds (fr, doj_release, bill) hold 95% of the weight and had no errors in the sample, so the point estimate (which can sit below the interval, because zero errors in six or seven rows does not prove a zero rate) says little about the small military, Epstein and control series that drive the analysis.

## Every error
- **31** (sanctions_action, 2026-03-04): type_ok. OFAC page opened; release date matches. Content: Issuance of Venezuela-related FAQs. TYPE WRONG: guidance only, no sanction imposed or lifted. Evidence: https://ofac.treasury.gov/recent-actions/20260304
- **59** (iran, 2026-06-10): date_ok; correct date 2026-06-09. M/T Settebello was hit on Tuesday June 9 (Military Times page opened; USNI headline says "Tuesday Strike"). The cited digest says "yesterday" on June 11, so the row faithfully copies an error in its source. Evidence: https://www.militarytimes.com/news/your-navy/2026/06/10/us-aircraft-fires-at-disables-another-oil-tanker-in-gulf-of-oman/
- **66** (context, 2026-05-14): date_ok, type_ok; correct date 2026-05-13. Digest opened: greeting on the morning of May 14 in Beijing, which is the evening of May 13 U.S. Eastern, the project's stated date rule. Label "photo_only" is wrong: the leaders then held about 2 h of talks, which the digest omits (evidence: search excerpts from several outlets). Evidence: https://www.taipeitimes.com/News/front/archives/2026/05/15/2003857363
- **71** (epstein_scandals, 2026-07-16): date_ok; correct date 2026-07-09. Judgment call. The cited CBS interview appears to be from July 16 (date from a repost), but Torrez first made this accusation publicly in a letter released July 9. The row does not say it is a later interview, and no July 7-10 row for it was found in the research files. Evidence: https://www.aljazeera.com/news/2026/7/9/new-mexico-accuses-us-justice-department-of-impeding-epstein-investigation
- **80** (boats, 2025-10-27): event_ok. Date, toll and survivor correct. Vessel count wrong: CBS and USNI report four boats in three strikes, not three. The cited Military Times list (opened) contains the same error. Evidence: https://www.cbsnews.com/news/us-boat-strikes-pacific-ocean-hegseth
- **96** (control_dairy, 2026-05-21): type_ok. BILLSTATUS XML opened. Action that day: introduced. Row does not state the action. congress.gov page itself not reachable; same bill confirmed. TYPE WRONG: the bill concerns pasteurized donor human milk (text at govinfo BILLS-119hr8964ih), not dairy; the pre-registered title rule matched "milk", so the rule was followed but the label misleads. Evidence: https://www.govinfo.gov/bulkdata/BILLSTATUS/119/hr/BILLSTATUS-119hr8964.xml

## Could not verify
- **3** (context): AP story of Sat July 12 confirms event and day. The cited NPR page could not be opened and did not appear in an npr.org search. Row says its date is the publication date, but the cited URL is dated July 13.
- **35** (context): Event and date confirmed by several outlets. BBC blocks both access routes used here, so the cited page is unchecked.

## Patterns
1. **"Yesterday" in digests (59).** The date was derived from a news digest that was itself a day off. Other rows dated only from Just Security digests share this risk; check them against CENTCOM or USNI.
2. **Local dates abroad (66).** Presidential digest entries use local dates. Morning events in East Asia fall on the previous day in U.S. Eastern, contrary to the project's rule. All leader meetings during Asian travel need checking.
3. **"photo_only" is inferred from digest wording (66).** The digest omitted a two-hour bilateral meeting. The 2026-05-15 Xi row in the research file has the same subtype, although the digest for that day records a working lunch.
4. **Labels wider than their names.** `sanctions_action` is every OFAC page: of 6 sampled, 1 was FAQs only and 2 were removals only. `control_dairy` matches "milk" in titles and caught a human-milk bill (96).
5. **Repeat statements dated as events (71).** A follow-up interview stands in for the first public accusation a week earlier.
6. **Confidence overstated for boats.** All 5 sampled rows say "high: two sources" but give one URL, the same Military Times list. That list also passed on a wrong vessel count (80).
7. **Bill rows do not name the action.** One bill yields several rows with identical text (S 222 appears three times here), so a reader cannot tell introduction from passage, and dairy events are not independent.
8. **Dates mean different things by source.** DOJ and Federal Register rows use publication dates; presidential documents use signing dates. The two are not interchangeable in lag tests.
9. **Unstable links.** CFR `?page=N` addresses are rolling lists and will stop showing the cited entry.

## Limits of this audit
- For 20 rows the cited news or tracker page was read only as a search-index excerpt, and rows 3 and 35 were confirmed from excerpts of other outlets, because the session's network does not allow most news sites. Several more rows (including the corrections to 66, 71 and 80) use excerpts as corroboration. Excerpts are weaker than opening the page.
- The project's research files were read only to look for sibling rows (59, 66, 71), never as evidence that an event happened.
- FEMA pages refused a browser-style client but answered plain curl, which was used.
- justice.gov returned a bot check, which was not bypassed; the 7 DOJ rows were checked against DOJ's public API, not the page text.
- congress.gov was unreachable; bills were checked in govinfo BILLSTATUS.
- Judgment calls: 71 (date) and 80 (vessel count only). Without them, date errors are 2/100 and event errors 0/100.
- An audit of listed rows cannot detect events missing from the database.
