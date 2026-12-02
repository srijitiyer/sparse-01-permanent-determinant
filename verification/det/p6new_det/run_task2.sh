#!/bin/bash
# Re-run, with the NARROWED P5/P6 pre-emption (p6pred.new_pred), every determinant check that pre-empts with
# has_parallel_or_loop.  Sequential, single core.  Outputs: p6new_det/<script>.new.out (+ .new.pkl with survivors).
PY="python3"
HERE="$(cd "$(dirname "$0")" && pwd)"
cd "$HERE"
for f in t2comp_det_cont_pre t2comp_det_cont t1c6_det_pre t2c6_det_pre t1c6_det t2c6_det \
         t12comp_det_cont_pre t12comp_det_cont t12_surv_pre t12_surv multicomp_det_cont; do
  echo "=== $f $(date)"
  "$PY" -W ignore run_patched.py $f.py > $f.new.out 2>&1
  tail -6 $f.new.out
done
echo "=== t12c6_thread (non-pre survivors, as in the original) $(date)"
"$PY" -W ignore run_patched.py t12c6_thread.py > t12c6_thread.new.out 2>&1; tail -6 t12c6_thread.new.out
echo "=== t12c6_thread on the _pre survivor scripts $(date)"
"$PY" -W ignore run_patched.py t12c6_thread.py t1c6_det_pre.py t2c6_det_pre.py > t12c6_thread_pre.new.out 2>&1; tail -6 t12c6_thread_pre.new.out
echo "=== done $(date)"
