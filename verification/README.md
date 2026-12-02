# Ancillary files

These are the verification programs for "Permanents and determinants of sparse 0-1 matrices".

## Requirements
- Python 3 with `networkx`.
- Lean 4.19.0 with Mathlib v4.19.0, only for `lean/`.

## Layout
- `data/`: the exceptional sets, as graph6 text.
  - `E_general.g6` has the 15 graphs for the permanent theorem.
  - `E_det.g6` has the 14 graphs for the determinant theorem.
  - The `.pkl` files in `perm/` and `det/` hold the same graphs as networkx pickles, which the scripts load.
- `perm/`: checks for Theorem A, the permanent of C4-free matrices. Run `bash run_all_checks.sh` from inside `perm/`.
  - Before that, regenerate the enumeration data (about 45 minutes): `python3 explore18.py 18`, `python3 grow4.py 16`, `python3 grow6.py 14`.
  - Main scripts:

    | Script | Checks |
    |---|---|
    | `closure_general.py`, `closure_p6.py` | closure of E under all frames |
    | `cert1.py` | threads, including the T1/T2 two-level certificates |
    | `cert2.py` | class 𝒞2 |
    | `cert3.py` | loops and cuts |
    | `cert_p6_route.py` | parallel threads (rule P6: thread rule on one length-2 thread, exact K2 costs; worst 0.96578) |
    | `t1gap/` | T1: two grandchildren of one child never both have exceptional components (worst 0.92658 without P6) |
    | `multicomp.py`, `farend.py` | split children |
    | `cutgadget_fix.py perm 2` | the cut rule P4\*, including adjacent outside endpoints |
    | `triple.py`, `c6triple.py`, `audit_independent/pairjoin.py` | exact finite families |
    | `final_checks.py`, `strong_all.py` | structural checks, and Theorem A on all enumerated graphs |
- `det/`: checks for the determinant theorem. Run each script from inside `det/`; it imports shared code from `../perm`.

  | Script | Checks |
  |---|---|
  | `spectral_regular.py` | the spectral lemma for regular matrices |
  | `containment.py` | the containment rule |
  | `c4rule.py`, `c4margin.py` | the 4-cycle rule |
  | `vcut_c2.py` | Rule V in class 𝒞2 |
  | `c4fin_c2.py` | finite member-only children |
  | `multicomp_det_cont.py` | split children (only containment pre-empts) |
  | `t12comp_det_cont_pre.py`, `t2comp_det_cont_pre.py`, `t1c6_det_pre.py`, `t2c6_det_pre.py`, `t12_surv_pre.py` | T1/T2 grandchildren |
  | `cutgadget_det_cont.py`, `../perm/cutgadget_fix.py det 2` | the cut rule |
  | `closure_det2.py` | closure of E_det |
  | `triple_det.py`, `pairjoin_det.py`, `p6frames_det.py` | exact finite families |
  | `detexh.py` | exhaustive seeds |
- `det/lean_support/`: Python scripts that mirror the `native_decide` checks of the determinant formalization and reproduce their counts (frames, cut gadgets, joins, T1/T2 grandchild frames). Run them from inside `det/lean_support/`.
- `lean/`: a complete Lean 4 formalization of both theorems (Lean v4.19.0, Mathlib v4.19.0).
  - `lean/` itself, library `ABWPermanent` (49 modules): Theorem A and Conjecture 2 of Araújo–Balogh–Wang (`ABW.theoremA`, `ABW.abwConjecture2` in `ABWStepT1.lean`). See `lean/SUMMARY.md`.
  - `lean/det/`, library `ABWDeterminant` (40 modules; imports `ABWPermanent`): the determinant theorem and the Bruhn–Rautenbach conjecture (`ABW.theoremDet`, `ABW.brConjecture`, `ABW.brConjecture_abs` in `ABWDetFinal.lean`). See `lean/det/SUMMARY.md`.
  - There is no `sorry`. `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` and `Lean.ofReduceBool`. The last comes from `native_decide`, used only for finite checks over the exceptional sets: 207 for the permanent and 136 more for the determinant.
  - To build, run `lake build ABWPermanent` and `lake build ABWDeterminant` from inside `lean/`. Checking takes about 10–12 and about 9 minutes on a laptop, plus Mathlib (`lake exe cache get` fetches its prebuilt files).

## Arithmetic
- Exceptional tests use exact integer arithmetic, through 42nd powers.
- Local factors use 40–60 digit decimal arithmetic. Every margin is far larger than the rounding error.
- The tightest entries are re-proved exactly in `lean/ABWArith.lean`.
