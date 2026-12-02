#!/bin/bash
PY="python3"
cd "."
while pgrep -f multicomp_det_cont.py > /dev/null; do sleep 20; done
for nb in 2 3; do echo "=== cutgadget_det_cont NBLK=$nb $(date)"; "$PY" cutgadget_det_cont.py E_det.pkl $nb 2>&1 | grep -v -i "warn\|node_labels" | tail -20; done
echo "=== done $(date)"
