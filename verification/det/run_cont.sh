#!/bin/bash
PY="python3"
cd "."
for f in t12comp_det_cont t2comp_det_cont cutgadget_det_cont multicomp_det_cont; do
  echo "=== $f $(date)"; "$PY" $f.py 2>&1 | grep -v -i "warn\|node_labels" | tail -25
done
echo "=== done $(date)"
