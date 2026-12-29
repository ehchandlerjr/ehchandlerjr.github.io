#!/bin/sh
# Rebuild every result from the saved data. CACHE = folder with raw downloads (see code/collect.py). Seeds are fixed in the scripts.
set -e; cd "$(dirname "$0")"; CACHE=${1:?usage: run_all.sh CACHE}
if [ "$2" != secondary ]; then
python3 code/build_extras.py "$CACHE"; python3 code/apply_corrections.py; python3 code/outcomes.py > /dev/null; python3 code/merge.py "$CACHE"; python3 code/daily_series.py "$CACHE"
python3 code/outcome_scan.py 100000; python3 code/calibration.py > results/calibration.txt
python3 code/pairs.py 20000
fi
python3 code/power.py > results/power.txt
python3 code/holdout.py > results/holdout.txt
python3 code/added_value.py > results/added_value.log 2>&1
python3 code/hazard.py > results/hazard.txt
python3 code/hawkes.py > results/hawkes.txt
python3 code/xcorr.py > results/xcorr.txt
python3 code/patterns.py > results/patterns.txt
for i in 0 1 2; do python3 code/robust.py $i 3; done
(echo outcome,null,window,id,name,is_control,n_days,lag,hits,eligible,expected_rate,lift,p_raw,p_maxT; cat results/spec_[012].csv) > results/spec_curve.csv; rm results/spec_[012].csv
python3 code/extended.py 20000 > results/extended.txt
python3 code/strict_lags.py > results/strict_lags.txt
python3 code/epstein_pooled_check.py > results/epstein_pooled_check.txt
if [ -f results/pairs_session.npz ]; then python3 code/pairs_table.py 20000 > results/pairs_table.txt && python3 code/network.py > results/network.txt; fi
python3 code/board_score.py; python3 code/board_label.py > results/boards.txt; python3 code/timelines.py; python3 code/root_cause.py; python3 code/build_database.py; python3 code/page_data.py
echo COMPLETE
