#!/bin/zsh
# Times `lake env lean <module>` for every module of the ABWDeterminant library, one at a time
# (no parallel jobs), and counts the `native_decide` checks per module.
# Run from anywhere; writes det_check_times.txt next to this script.
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/../../../lean" && pwd)"   # the Lake package (lean/), with ABWDeterminant in lean/det/
OUT="$HERE/det_check_times.txt"
cd "$ROOT"
MODS=$(python3 -c "
import re
s = open('lakefile.toml').read()
blk = s[s.index('name = \"ABWDeterminant\"'):]
roots = re.search(r'roots = \[(.*?)\]', blk, re.S).group(1)
print(' '.join(x.strip().strip('\"') for x in roots.split(',')))")
echo "module seconds native_decide" > "$OUT"
total=0
for m in ${=MODS}; do
  f="det/$m.lean"
  nd=$(grep -cE '^\s*native_decide\s*$|by native_decide' "$f")
  t0=$(python3 -c 'import time; print(time.time())')
  lake env lean "$f" > /dev/null 2>&1 || echo "FAILED $m" >> "$OUT"
  t1=$(python3 -c 'import time; print(time.time())')
  dt=$(python3 -c "print(round($t1 - $t0, 1))")
  echo "$m $dt $nd" >> "$OUT"
done
python3 - "$OUT" <<'PY'
import sys
rows = [l.split() for l in open(sys.argv[1]).read().splitlines()[1:] if not l.startswith("FAILED")]
tot = sum(float(r[1]) for r in rows); nd = sum(int(r[2]) for r in rows)
cl = sum(float(r[1]) for r in rows if int(r[2]) > 0)
with open(sys.argv[1], "a") as f:
    f.write(f"TOTAL {tot:.1f} s over {len(rows)} modules; native_decide checks {nd} in "
            f"{sum(1 for r in rows if int(r[2]) > 0)} files, those files {cl:.1f} s\n")
PY
