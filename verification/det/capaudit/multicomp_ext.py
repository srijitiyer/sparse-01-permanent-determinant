"""Cap audit: P7 split children (multicomp_det_cont.py) beyond its caps.
Original caps: thread interior length L in {1,2,3,4}; end degrees a, b in {3..6}.
Here the ORIGINAL source is exec'd with only these ranges patched (L in LMIN..LMAX, a, b in 3..DMAX) and with the
CURRENT narrowed P5/P6 pre-emption (p6pred.new_pred: a loop thread, or >= 2 threads of interior length exactly 2),
as in p6new_det/run_patched.py.  The worst factor is recorded per (L, a, b).

usage: multicomp_ext.py LMIN LMAX DMAX [old]"""
import sys, os, collections, time
HERE = os.path.dirname(os.path.abspath(__file__))
RUNS = os.path.dirname(HERE)
PERM = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "perm")
sys.path.insert(0, PERM); sys.path.insert(0, RUNS); sys.path.insert(0, os.path.join(RUNS, "p6new_det"))
from p6pred import new_pred
LMIN, LMAX, DMAX = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
OLD = len(sys.argv) > 4 and sys.argv[4] == "old"
src = open(os.path.join(RUNS, "multicomp_det_cont.py")).read()
for a, b in (("for L in (1, 2, 3, 4):", "for L in range(%d, %d):" % (LMIN, LMAX + 1)),
             ("for a in range(3, 7):", "for a in range(3, %d):" % (DMAX + 1)),
             ("for b in range(3, 7):", "for b in range(3, %d):" % (DMAX + 1)),
             ("worst = max(worst, val)", "worst = max(worst, val); __WB__[(L, a, b)] = max(__WB__.get((L, a, b), 0), val)")):
    assert src.count(a) == 1, a
    src = src.replace(a, b)
m = "worst = D(0); fails = []; preempted = 0; checked = 0"
assert src.count(m) == 1
if not OLD:
    src = src.replace(m, "has_parallel_or_loop = __NEWPRED__\n" + m)
WB = {}
g = {"__name__": "__main__", "__NEWPRED__": new_pred, "__WB__": WB}
t0 = time.time()
os.chdir(RUNS)
exec(compile(src, os.path.join(RUNS, "multicomp_det_cont.py"), "exec"), g)
print(f"[capaudit] L in {LMIN}..{LMAX}, a, b in 3..{DMAX}, predicate {'old' if OLD else 'narrowed (current)'}; {time.time()-t0:.0f}s")
byL = collections.defaultdict(float)
for (L, a, b), v in WB.items(): byL[(L, max(a, b) > 6)] = max(byL[(L, max(a, b) > 6)], float(v))
for (L, big), v in sorted(byL.items()):
    print(f"   L={L} {'max(a,b) >= 7' if big else 'a,b <= 6   '}: worst {v:.5f}")
print("   worst per (L, a, b) with max(a, b) >= 7, top 8:",
      [(k, round(float(v), 5)) for k, v in sorted(WB.items(), key=lambda kv: -kv[1]) if max(k[1], k[2]) >= 7][:8])
if LMIN <= 3 and LMAX >= 5:
    rat = [float(WB[(L + 2, a, b)] / WB[(L, a, b)]) for (L, a, b) in WB if L >= 3 and (L + 2, a, b) in WB and WB[(L, a, b)] > 0]
    print(f"   ratio worst(L+2,a,b)/worst(L,a,b) for L >= 3: min {min(rat):.5f} max {max(rat):.5f}  (mu theta)^-2 = 0.82009")
