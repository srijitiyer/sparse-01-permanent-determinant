#!/bin/bash
# Re-runs every proof-critical check for the ABW permanent theorem from the stored enumeration data.
# (Regenerating the enumerations themselves: explore18.py 18, grow4.py 16, grow6.py 14 -- about 45 minutes.)
PY="python3"
set -e
run() { echo "=== $1"; "$PY" "${@:2}" 2>&1 | grep -v -i "warn\|node_labels" | tail -${TAILN:-6}; }
run "subcubic seeds (exact)" seeds.py
run "subcubic closure" closure2.py seeds16.pkl
run "subcubic margins (50 digits)" margins.py
run "cubic equality case" equality.py
run "high-degree seeds" seeds_general.py deg6_graphs.pkl deg4_graphs.pkl
run "general closure" closure_general.py
run "parallel-thread frames" closure_p6.py
TAILN=3 run "thread table incl. two-level" cert1.py
run "class C2 factors" cert2.py
TAILN=14 run "loops / cuts (generic)" cert3.py
run "parallel threads (rule P6, Lean route)" cert_p6_route.py
(cd t1gap && TAILN=6 run "T1: two exceptional grandchildren of one child" enum_ta.py)
TAILN=4 run "split children" multicomp.py
run "far-end splits" farend.py
TAILN=16 run "cut rule P4* (exceptional other side)" cutgadget_full1.py E_general.pkl 2
TAILN=14 run "cut rule P4*, corrected gadget (adjacent endpoints, 30 Nov)" cutgadget_fix.py perm 2
run "three-patch configurations" triple.py
run "C6 joined by three edges" c6triple.py
run "T1/T2 tolerance" t12_thresh.py
run "final structural checks" final_checks.py
run "Theorem A on all enumerated graphs" strong_all.py
echo "=== independent audit scripts: see audit_independent/ (p6frames.py, m8gap.py, pairjoin.py, ...)"
