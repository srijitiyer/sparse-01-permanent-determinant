#!/bin/sh
# Re-run every check of the determinant T1 two-member-grandchild analysis, sequentially (single core).
PY="python3"
cd "$(dirname "$0")"
"$PY" -W ignore attach_k_det.py  > attach_k_det.out
"$PY" -W ignore halves_det.py    > halves_det.out
"$PY" -W ignore cd_pairs.py      > cd_pairs.out
"$PY" -W ignore cd_verify.py     > cd_verify.out
"$PY" -W ignore enum_ta_det.py   > enum_ta_det.out
"$PY" -W ignore example_ta_det.py > example_ta_det.out
"$PY" -W ignore enum_td_det.py   > enum_td_det.out
# the (C,D), M = ∅ survivor scan (about 15 min) is run separately:
#   "$PY" -W ignore cd_survivors.py 0 12500 > cd_survivors_part1.out; "$PY" -W ignore cd_survivors.py 12500 99999 > cd_survivors_part2.out
