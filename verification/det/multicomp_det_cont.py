"""Determinant version of the split-child checks (multicomp + farend): thread children that split off an exceptional
component Z (from E_det), with 4-cycles allowed.  The local graph (Z, thread ends, thread) is built explicitly; if it
contains a good 4-cycle the configuration is preempted by the 4-cycle rule.  Otherwise the margin is computed with
exact degrees inside Z and worst-case (high-degree) neighbours outside."""
import itertools, pickle, sys
import networkx as nx
sys.path.insert(0, "../perm")
from decimal import Decimal as D, getcontext
from detexh import det_bip
from containment import has_containment as _hc
has_good_c4 = lambda H: _hc(H, 10000)   # PATCHED: only the containment rule pre-empts
getcontext().prec = 40
mu = D(24) ** (D(1) / D(14)); th = D(22) / D(25); th0 = D(108) ** (D(-1) / D(42)); cs = mu ** 2 / (3 * th ** 4)
def psi(d): return th ** (3 - d) if d <= 3 else th0 ** (3 - d)
def r(d): return th if d <= 3 else th0
def hv(X):
    n = X.number_of_nodes() // 2; P = mu ** (2 * n)
    for _, d in X.degree(): P *= psi(d)
    return D(det_bip(X)) / P
E = pickle.load(open("E_det.pkl", "rb"))
def has_parallel_or_loop(H):
    deg = dict(H.degree()); seen = set(); ends = {}
    for v in H:
        if deg[v] != 2 or v in seen: continue
        endpoints = []
        seen.add(v)
        for nb in H[v]:
            prev, cur = v, nb
            while deg[cur] == 2 and cur not in seen:
                seen.add(cur); nxt = [w for w in H[cur] if w != prev][0]; prev, cur = cur, nxt
            endpoints.append(cur)
        if endpoints[0] == endpoints[1] and deg[endpoints[0]] >= 3: return True
        key = tuple(sorted(endpoints)); ends[key] = ends.get(key, 0) + 1
    return any(c >= 2 for c in ends.values())
worst = D(0); fails = []; preempted = 0; checked = 0
for Z in E:
    Z = nx.convert_node_labels_to_integers(Z); hZ = hv(Z); N = Z.number_of_nodes(); col = nx.bipartite.color(Z)
    for L in (1, 2, 3, 4):
        for a in range(3, 7):
            for b in range(3, 7):
                if L % 2 == 0 and b < a: continue
                # removed end e = p0 (degree a); other end q (degree b).  L odd: child H - P - p0 ; L even: child C2 = H - P - p0 - q
                for c in (0, 1):
                    A0 = [v for v in Z if col[v] == c and Z.degree(v) < 6]          # possible p0-attachment vertices
                    A1 = [v for v in Z if col[v] != c and Z.degree(v) < 6]
                    ranges = [(m0, m1) for m0 in range(0, a) for m1 in range(0, b)] if L % 2 == 0 else [(m0, 0) for m0 in range(1, a)]
                    for (m0, m1) in ranges:
                        if L % 2 == 0 and (m0 + m1 < 2 or (a - 1 - m0) + (b - 1 - m1) < 2): continue
                        if L % 2 == 1 and a - 1 - m0 < 2 and True: pass
                        for S0 in itertools.combinations(A0, m0):
                            for S1 in itertools.combinations(A1, m1):
                                far_options = [None]
                                if L % 2 == 1: far_options += [v for v in Z if col[v] == (1 - c) and Z.degree(v) == b - 1]
                                for fq in far_options:
                                    if L % 2 == 1 and a - 1 - m0 < 2: continue      # the other component would hang on a bridge (P3)
                                    H = Z.copy(); p0, q = N, N + 1
                                    H.add_edges_from([(p0, s) for s in S0])
                                    interior = [N + 2 + i for i in range(L)]
                                    if L % 2 == 0 or fq is None:
                                        H.add_edges_from([(q, s) for s in S1])
                                        path = [p0] + interior + [q]
                                    else:
                                        path = [p0] + interior + [fq]
                                    H.add_edges_from(zip(path, path[1:]))
                                    if not nx.is_bipartite(H): continue
                                    # pad the thread ends with pendant dummies up to their true degrees (a for p0, b for q)
                                    dm = 10000
                                    for (v, dv) in ((p0, a), (q, b)):
                                        if v in H:
                                            while H.degree(v) < dv: H.add_edge(v, dm); dm += 1
                                    checked += 1
                                    if has_good_c4(H): preempted += 1; continue
                                    if any(H.degree(v) == 1 for v in Z): preempted += 1; continue          # P1: a leaf
                                    nattZ = sum(1 for s in S0) + (sum(1 for s in S1) if (L % 2 == 0 or fq is None) else 0) + (1 if fq is not None else 0)
                                    if nattZ < 2: preempted += 1; continue                                   # P3: a bridge
                                    if has_parallel_or_loop(H): preempted += 1; continue                     # P5 / P6
                                    isK2M8 = Z.number_of_nodes() == 2 or sorted(d for _, d in Z.degree()) == [1, 2, 2, 2, 2, 2, 2, 3]
                                    natt = len(S0) + (len(S1) if (L % 2 == 0 or fq is None) else 0) + (1 if fq is not None else 0)
                                    if fq is None and natt <= 3 and not isK2M8: preempted += 1; continue
                                    dH = dict(H.degree())
                                    # outside (Y) neighbours of the ends: worst case high
                                    nY0 = a - 1 - m0; qdeg = b if (L % 2 == 0 or fq is None) else dH[fq]
                                    if L % 2 == 1:
                                        far = fq if fq is not None else q
                                        # child removing p0 (contains Z as a component): ratio
                                        f_rem = mu ** (-(L + 1)) * th ** (-L) / psi(a) * r(b)
                                        for s in S0: f_rem *= r(dH[s])
                                        f_rem *= th0 ** nY0
                                        if fq is not None:
                                            # other child removes the thread and the far end fq (inside Z): exact neighbours
                                            f_oth = mu ** (-(L + 1)) * th ** (-L) / psi(dH[fq]) * r(a)
                                            aff = [a]
                                            for w in Z[fq]: f_oth *= r(dH[w]); aff.append(dH[w])
                                            b_oth = cs if any(x <= 3 for x in aff) else D(1)
                                        else:
                                            f_oth = mu ** (-(L + 1)) * th ** (-L) / psi(b) * r(a) * th0 ** (b - 1); b_oth = cs if a <= 3 else D(1)
                                        val = (f_rem * hZ + f_oth * b_oth) / cs
                                    else:
                                        f1 = mu ** (-L) * th ** (-L) * r(a) * r(b)
                                        f2 = mu ** (-L - 2) * th ** (-L) / psi(a) / psi(b)
                                        for s in list(S0) + list(S1): f2 *= r(dH[s])
                                        f2 *= th0 ** (nY0 + (b - 1 - m1))
                                        b1 = cs if (min(a, b) <= 3 or any(dH[z] <= 2 for z in Z)) else D(1)   # C1 = H - P keeps Z's own degree-2 vertices; ends drop to a-1, b-1
                                        val = (f1 * b1 + f2 * hZ) / cs
                                    worst = max(worst, val)
                                    if val > 1: fails.append((Z.number_of_nodes(), float(hZ), L, a, b, m0, m1, fq is not None, float(val)))
print(f"checked {checked} local configurations, {preempted} preempted by a good 4-cycle; worst factor {float(worst):.5f}")
import collections
cc = collections.Counter((x[0], round(x[1], 4), x[2], x[3], x[4], x[7]) for x in fails)
for k, v in sorted(cc.items()): print("  fail", k, v, "max", max(y[-1] for y in fails if (y[0], round(y[1], 4), y[2], y[3], y[4], y[7]) == k))
