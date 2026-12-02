"""Cap audit: T1/T2 grandchildren with two exceptional components (t12_surv_pre.py = t12comp_det_cont_pre.py + survivor
analysis, and t2comp_det_cont_pre.py).  The originals let w1 attach to k in {1..4} vertices of Z1 u Z2 ("range(1, 5)").
Without C4-freeness w1 may attach to every vertex of the B-side, so here k runs over 1..|Bvert| (|Bvert| <= 8 for
theta+theta).  The original source is exec'd with ONLY that range patched (plus output redirection and an optional
narrowed P5/P6 predicate, exactly as p6new_det/run_patched.py does), so the logic is unchanged.

usage: t12_kext.py t12_surv_pre.py|t2comp_det_cont_pre.py old|new
Every survivor is analysed: finite (no padding) -> exact |det|/class-bound of the whole graph; otherwise the set of
vertices that carry the outside (padding) is printed -- a single carrier is a cut vertex / bridge (C1 / P3 first)."""
import sys, os, collections, pickle
HERE = os.path.dirname(os.path.abspath(__file__))
RUNS = os.path.dirname(HERE)
PERM = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "perm")
sys.path.insert(0, PERM); sys.path.insert(0, RUNS); sys.path.insert(0, os.path.join(RUNS, "p6new_det"))
from p6pred import new_pred
script, pred = sys.argv[1], sys.argv[2]
src = open(os.path.join(RUNS, script)).read()
a = "for k in range(1, 5):"
assert src.count(a) == 1, "k-range line not found"
src = src.replace(a, "for k in range(1, len(Bvert) + 1):")
b = 'has_par = ns["has_parallel_or_loop"]'
assert src.count(b) == 1
if pred == "new":
    src = src.replace(b, 'has_par = __NEWPRED__')
if "SURVH = []" not in src:
    src = src.replace("survivors = []; tried = 0", "survivors = []; tried = 0; SURVH = []")
    src = src.replace("survivors.append((", "SURVH.append(H.copy()); survivors.append((")
src = src.replace('open("t12_survivors.pkl", "wb")', "open(%r, 'wb')" % os.path.join(HERE, script.replace(".py", "") + "_kext_" + pred + "_survivors.pkl"))
g = {"__name__": "__main__", "__NEWPRED__": new_pred}
os.chdir(RUNS)
exec(compile(src, os.path.join(RUNS, script), "exec"), g)
# ---- extra analysis of the survivors, split by k = number of w1-attachments into Z1 u Z2
SURVH = g["SURVH"]; survivors = g["survivors"]
from detcol import det_any
from decimal import Decimal as D
NS = g["ns"]; mu, th0, cs, psi = NS["mu"], NS["th0"], NS["cs"], NS["psi"]
W1i = 5 if script.startswith("t12") else 4                    # position of W1 in the survivor tuple
byk = collections.Counter(len(s[W1i]) for s in survivors)
print(f"\n[capaudit] predicate={pred}; survivors by k = |W1|: {dict(sorted(byk.items()))}")
worst = D(0); nfin = 0; carriers = collections.Counter()
for s, H in zip(survivors, SURVH):
    hosts = {u for v in H if v >= 2000 for u in H[v]}
    if not hosts:
        nfin += 1
        d = abs(det_any(H)); P = mu ** H.number_of_nodes()
        for v in H: P *= psi(H.degree(v))
        low = min(dd for _, dd in H.degree()) <= 2
        worst = max(worst, D(d) / P / (cs if low else D(1)))
    else:
        carriers[(len(s[W1i]), tuple(sorted(hosts)))] += 1
print(f"[capaudit] finite survivors (whole graph = local picture): {nfin}; worst exact |det|/(class bound * Psi) = {float(worst):.5f}")
print(f"[capaudit] non-finite survivors by (k, carriers of the outside): {dict(carriers)}")
