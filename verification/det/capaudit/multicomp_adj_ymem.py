"""Cap audit: two implicit restrictions in the L-even branch of multicomp_det_cont.py.
(A) ADJ: the thread ends p0, q are never adjacent in the local graph.  For even L they lie on opposite sides and may be
    adjacent once 4-cycles are allowed (for L = 2 this is a 4-cycle p0 i1 i2 q and R-subset pre-empts, N(i1) <= N(q)).
    With p0 ~ q the edge is internal to the removed set of C2 = H - P - p0 - q, so only (a-2) + (b-2) neighbours lose an
    edge (factor theta0^-2 larger), and m0 <= a-2, m1 <= b-2.
(B) YMEM: the remainder Y of C2 (outside Z) is bounded by 1 with every attachment vertex high (theta0 each).  A member
    component W of Y with attachment vertices of degree <= 3 gives h(W) theta^k instead of theta0^k:
      K2 (k = 2, one edge from each end; only if L != 2, else new P6):  h(K2) (theta/theta0)^2 = 1.02495
      C6 (k >= 4; with <= 3 edges P4* applies):                         h(C6) (theta/theta0)^4 = 1.03329
    every other member gives <= 1 (theta(3,3,3) with k >= 4: 0.984; the rest have h <= 0.9423).  At most one K2
    (two would be two length-2 threads: new P6).  f2 is multiplied by the largest product that fits in the Y-edges.
The ORIGINAL source is exec'd with only these lines patched; narrowed P5/P6 predicate as in p6new_det.
usage: multicomp_adj_ymem.py ADJ(0/1) YMEM(0/1) DMAX"""
import sys, os, collections, time
HERE = os.path.dirname(os.path.abspath(__file__))
RUNS = os.path.dirname(HERE)
PERM = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "perm")
sys.path.insert(0, PERM); sys.path.insert(0, RUNS); sys.path.insert(0, os.path.join(RUNS, "p6new_det"))
from p6pred import new_pred
from decimal import Decimal as D
ADJ, YMEM, DMAX = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
GK2, GC6 = D("1.02495"), D("1.03329")      # rounded up: 1.0590*(0.88/0.894510)^2 = 1.024945, 1.10310*(...)^4 = 1.033282
def ymult(n0, n1, L):
    if not YMEM: return D(1)
    best = D(1)
    for j in ((0, 1) if (L != 2 and n0 >= 1 and n1 >= 1) else (0,)):
        c = max(0, (n0 + n1 - 2 * j)) // 4
        best = max(best, GK2 ** j * GC6 ** c)
    return best
e = 2 if ADJ else 1
src = open(os.path.join(RUNS, "multicomp_det_cont.py")).read()
patches = [("for L in (1, 2, 3, 4):", "for L in (2, 4, 6):"),
           ("for a in range(3, 7):", "for a in range(3, %d):" % (DMAX + 1)),
           ("for b in range(3, 7):", "for b in range(3, %d):" % (DMAX + 1)),
           ("ranges = [(m0, m1) for m0 in range(0, a) for m1 in range(0, b)] if L % 2 == 0 else [(m0, 0) for m0 in range(1, a)]",
            "ranges = [(m0, m1) for m0 in range(0, a + 1 - %d) for m1 in range(0, b + 1 - %d)] if L %% 2 == 0 else []" % (e, e)),
           ("if L % 2 == 0 and (m0 + m1 < 2 or (a - 1 - m0) + (b - 1 - m1) < 2): continue",
            "if L %% 2 == 0 and (m0 + m1 < 2 or (a - %d - m0) + (b - %d - m1) < 2): continue" % (e, e)),
           ("H.add_edges_from(zip(path, path[1:]))", "H.add_edges_from(zip(path, path[1:]))" + ("; H.add_edge(p0, q)" if ADJ else "")),
           ("nY0 = a - 1 - m0;", "nY0 = a - %d - m0;" % e),
           ("f2 *= th0 ** (nY0 + (b - 1 - m1))", "f2 *= th0 ** (nY0 + (b - %d - m1)) * __YM__(nY0, b - %d - m1, L)" % (e, e)),
           ("worst = max(worst, val)", "worst = max(worst, val); __WB__[(L, a, b)] = max(__WB__.get((L, a, b), 0), val)")]
for a_, b_ in patches:
    assert src.count(a_) == 1, a_
    src = src.replace(a_, b_)
m = "worst = D(0); fails = []; preempted = 0; checked = 0"
src = src.replace(m, "has_parallel_or_loop = __NEWPRED__\n" + m)
WB = {}
g = {"__name__": "__main__", "__NEWPRED__": new_pred, "__WB__": WB, "__YM__": ymult}
t0 = time.time(); os.chdir(RUNS)
exec(compile(src, os.path.join(RUNS, "multicomp_det_cont.py"), "exec"), g)
print(f"[capaudit] L-even branch, ADJ={ADJ} YMEM={YMEM}, a, b <= {DMAX}: {time.time()-t0:.0f}s")
byL = collections.defaultdict(float)
for (L, a, b), v in WB.items(): byL[L] = max(byL[L], float(v))
print("   worst by L:", {L: round(v, 5) for L, v in sorted(byL.items())})
print("   top (L, a, b):", [(k, round(float(v), 5)) for k, v in sorted(WB.items(), key=lambda kv: -kv[1])[:6]])
