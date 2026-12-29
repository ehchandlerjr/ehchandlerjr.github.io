# Codebook
Every row is a dated, sourced public act or occurrence. Coding uses the row's text only; dates and military outcomes are hidden from the second coder.

## Level 1: branch
legislative | executive | judicial | military | context | control

## Level 2 and 3: department and type
| Type | Branch | Counts as |
|---|---|---|
| bill | legislative | Any recorded action on a bill or resolution (introduced, reported, passed, sent to the President, signed, became law, vetoed) |
| rollcall_house, rollcall_senate | legislative | A recorded vote |
| presidential_document | executive | Executive order, proclamation, memorandum or determination |
| fr_document | executive | Any other Federal Register document (rule, proposed rule, notice) |
| doj_release | executive | A Justice Department or U.S. attorney press release |
| sanctions_action | executive | A Treasury sanctions page: designation, removal, license or guidance |
| arms_sale_notice | executive | Published notice of a proposed foreign arms sale |
| disaster_declaration | executive | A federal disaster or emergency declaration |
| leader_meeting | executive | President or senior official meets a foreign leader in person |
| leader_call | executive | Announced call with a foreign leader |
| foreign_trip, domestic_trip | executive | Official travel |
| personnel | executive | Nomination, confirmation, firing, resignation, appointment |
| pardon | executive | Pardon or commutation |
| negotiation, ceasefire | executive | Talks or a truce involving the U.S. |
| evacuation | executive | Departure order or drawdown at an embassy or base |
| supreme_court | judicial | Opinion or emergency ruling |
| us_strike | military | U.S. strike, raid or other use of force |
| us_buildup | military | Deployment, carrier move, alert or public threat of force |
| blockade_enforcement | military | Ship boarded, seized or disabled in a blockade |
| attack_on_us_forces | military | Attack on U.S. personnel, bases or ships |
| foreign_attack | context | Attack between other parties |
| epstein | context | Anything about the Epstein case: court, document_release, media_revelation, executive_statement, congress |
| scandal | context | Other scandal or investigation about a senior official |
| recess | context | House or Senate recess period |
| election, shutdown, economic_release | context | As named |
| control_dairy | control | Bill action whose title matches dairy, milk, cheese, butter or yogurt (title rule, so "human milk" is included) |
| control_post_office | control | Bill action naming a post office |
| mcdonalds_launch, movie_release, sports_final, awards_show, product_launch, full_moon | control | As named |

## Level 4: subtype
Taken from the source's own fields (for example rule, notice, designation) or the collector's note. The full list is in `results/series_key.csv`.

## Dates
Dates are U.S. Eastern. Federal Register and Justice Department rows carry publication dates; presidential documents carry signing dates. Arms sale notices carry publication dates, which come after Congress was told. `date_earliest_planning` is the earliest stage found in reports, not the true start.
