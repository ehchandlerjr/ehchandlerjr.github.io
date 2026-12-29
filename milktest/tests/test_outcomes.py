import json, pathlib
O = json.loads((pathlib.Path(__file__).parents[1] / "data/clean/outcomes.json").read_text())
def test_primary_obeys_prereg():
    assert all(x[3] in {"new_country", "campaign_start", "major_escalation"} for x in O["A_primary"])
    assert all(x[2] is None or x[2] > 30 for x in O["A_primary"])
def test_iran_war_counted_once():
    assert [x[0] for x in O["A_primary"] if x[1] == "Iran"] == ["2025-06-21", "2026-02-28"]
def test_nested(): assert {tuple(x) for x in O["A_primary"]} <= {tuple(x) for x in O["A_loose"]} <= {tuple(x) for x in O["A_quiet30"]}
