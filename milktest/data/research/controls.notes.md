# Notes for controls.csv

Window: 2017-01-20 to 2026-12-29. Collected blind to political and military dates (search results sometimes showed unrelated headlines; none were used).

## How dates were verified
- Almost all evidence is the text of web search results. Pages were not opened. No row is rated "high" for that reason.
- "medium" with two URLs means both were returned for the item. Independence was not checked, and for some rows only one of the two may state the date.
- For 2017-2022 sports and 2017-2021 Eurovision, dates come from Wikipedia lead sections fetched through its API.
- Automated check: every dated row not from those Wikipedia sections has its date inside a search result that also returned one of its URLs. This shows co-occurrence, not that the page itself was read.
- scheduled_in_advance is "yes" on every row by judgement: all these event types are planned.

## Coverage
- sports_final: complete for the listed events. 2020 NCAA men's and women's finals were cancelled. The January 2017 college final predates the window.
- awards_show: complete. No Tonys or Eurovision final in 2020. No Primetime Emmys in calendar 2023 (held January 2024). The January 2017 Golden Globes predate the window.
- movie_release: 20 per year. 2026 is provisional because late-December films are still earning. Ranks come from cumulative-by-release-year charts and may shift near places 18-20. For 2019 it was not checked whether "1917" belongs in the top 20. Hamilton (2020) was a streaming release.
- product_launch: iPhone models complete against the lists found; colour variants excluded. Taylor Swift: 11 albums. A reported September 2026 expanded edition of The Life of a Showgirl is excluded (no exact date).
- mcdonalds_launch: PARTIAL. Happy Meals are near complete from fan wikis. Menu items were found by item-by-item search, so well-covered launches are over-represented. Thinnest: menu items 2017-2019. A year with few rows is not evidence of few launches.
- Undated rows (month or week only) have an empty date_occurred and the known period in the description.

## McDonald's exclusions
- Regional or select-location runs: McRib 2017, 2023, 2025, 2026; Holiday Pie 2024 and 2026; Pumpkin & Creme Pie 2023; Szechuan Sauce one-day test, Oct 7, 2017.
- McNugget Caviar 2026: online giveaway.
- Grand Mac/Mac Jr.: launched the week of Jan 16-20, 2017, probably before the window; no exact date found.
- Borderline rows kept and described: McRib 2018 (over 9,000 restaurants) and 2019 (over 10,000), Oreo Frappe 2023, app-only offers, and three promotions (subtype promotion).

## Source conflicts
- Happy Meals 2020-2022: fan wiki pages disagree by days to weeks; each affected row states the alternative. The April 2021 Star Wars/Princess row rests on a list that often conflicts with others.
- Shamrock Shake 2026: Feb 17 vs Feb 20. Blueberry & Creme Pie 2025: Jun 30 vs Jun 27. Cheesy Jalapeno Bacon Quarter Pounder 2023: Jul 10 vs Jul 5. McValue 2025: Jan 7 vs Jan 5.
- The Batman: The Numbers Mar 1, Box Office Mojo Mar 4 (used). Wicked: For Good: Nov 21 used; one Box Office Mojo view showed Nov 17.
- Oscars 2026: Mar 15 used; one TV listing says Mar 16. iPhone 12 Pro Max and 14 Plus: lists disagree.
- 2025 World Series Game 7 began Nov 1 ET and ended around midnight.

## Sites that failed
- Wikipedia returned repeated 429s. My script kept retrying (at least 7 refusals, 60 s apart) and then started a second Wikipedia job before I stopped it. That broke the stop-after-repeated-429s rule. No direct requests were made afterwards; later Wikipedia URLs were seen only in search results.
- Blocked by the network proxy on direct access: boxofficemojo.com, the-numbers.com, basketball-reference.com, espn.com, thefastfoodpost.com, chewboom.com, wikidata.org, musicbrainz.org, allrecipes.com, prnewswire.com.
- McDonald's corporate pages were seen only as search result text.
