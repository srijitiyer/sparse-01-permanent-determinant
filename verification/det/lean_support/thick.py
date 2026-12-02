"""Even thread L = 2 (p0 column, q row, p0 !~ q), X2 = H - P - p0 - q has a member component Z attached only to p0, q.
Enumerate, for every member Z of E_det with h(Z) > 1 (C6, theta333; K2 -> P6), every attachment (S0 = Z-rows ~ p0,
S1 = Z-cols ~ q) with |S0|+|S1| >= 4 (<= 3: P4*), no leaf, and no containment among Z u {p0, q} vertices whose
neighbourhoods are fully known (Z-vertices; p0, q are padded).  Report the margin of the L = 2 thread rule:
   val = (B1 F1 + h(Z) hE^kY F2) / c*,  F1 = mu^-2 th^-2 r(a) r(b),  F2 = mu^-4 th^-2/(psi a psi b) prod r(nbrs)
with Y-neighbours at theta0 (worst), kY <= (#Y-edges)//2 components of Y, B1 = c* if X1 = H - P keeps a vertex of
degree <= 2 (an unattached Z-vertex of degree 2, or a = 3 or b = 3), else 1."""
import itertools, pickle
import networkx as nx
from decimal import Decimal as D, getcontext
getcontext().prec = 30
mu = D(24) ** (D(1) / D(14)); th = D(22) / D(25); th0 = D(108) ** (D(-1) / D(42)); cs = mu ** 2 / (3 * th ** 4)
hE = D("1.10310")
def psi(d): return th ** (3 - d) if d <= 3 else th0 ** (3 - d)
def r(d): return th if d <= 3 else th0
import os as _os; _LS = _os.path.dirname(_os.path.abspath(__file__))  # this folder: det/lean_support
E = [nx.convert_node_labels_to_integers(X) for X in pickle.load(open(_os.path.join(_LS, "..", "E_det.pkl"), "rb"))]
def hval(X):
    import fractions
    col = nx.bipartite.color(X); R_ = [v for v in X if col[v] == 0]; C_ = [v for v in X if col[v] == 1]
    import sys
    sys.path.insert(0, _os.path.join(_LS, "..", "t1gap_det"))
    from common_det import det_abs
    P = mu ** X.number_of_nodes()
    for v in X: P *= psi(X.degree(v))
    return D(det_abs(X)) / P
worst = D(0); arg = None; cnt = 0
for zi, Z in enumerate(E):
    h = hval(Z)
    if h <= 1 or Z.number_of_nodes() == 2: continue
    col = nx.bipartite.color(Z)
    for orient in (0, 1):
        rows = [v for v in Z if col[v] == orient]; cols = [v for v in Z if col[v] != orient]
        for k0 in range(0, len(rows) + 1):
            for S0 in itertools.combinations(rows, k0):
                for k1 in range(0, len(cols) + 1):
                    for S1 in itertools.combinations(cols, k1):
                        if k0 + k1 < 4 or k0 == 0 or k1 == 0: continue
                        N = {v: set(Z[v]) for v in Z}
                        for s in S0: N[s] = N[s] | {"p"}
                        for s in S1: N[s] = N[s] | {"q"}
                        if any(len(N[v]) < 2 for v in Z): continue
                        bad = False
                        for grp in (rows, cols):
                            for u in grp:
                                for v in grp:
                                    if u != v and N[u] <= N[v]: bad = True
                        # containment N(z) <= N(p0): z a Z-column (same side as p0) with N(z) <= S0 (z !~ q)
                        for z in cols:
                            if "q" not in N[z] and N[z] <= set(S0): bad = True
                        for z in rows:
                            if "p" not in N[z] and N[z] <= set(S1): bad = True
                        if bad: continue
                        unatt2 = any(len(N[v]) == 2 for v in Z)
                        for a in range(k0 + 1, 15):
                            for b in range(k1 + 1, 15):
                                if a < 3 or b < 3: continue
                                yE = (a - 1 - k0) + (b - 1 - k1)
                                if yE == 0 and True: continue          # X2 = Z connected: frame
                                if (a - 1 - k0) == 0 or (b - 1 - k1) == 0: continue   # Y on one end only: bridge/cut vertex
                                kY = yE // 2
                                B1 = cs if (unatt2 or a == 3 or b == 3) else D(1)
                                F1 = mu ** -2 * th ** -2 * r(a) * r(b)
                                F2 = mu ** -4 * th ** -2 / psi(a) / psi(b)
                                for s in S0 + S1: F2 *= r(len(N[s]))
                                F2 *= th0 ** yE
                                val = (B1 * F1 + h * hE ** kY * F2) / cs
                                cnt += 1
                                if val > worst: worst, arg = val, (zi, float(h), orient, S0, S1, a, b, float(B1))
print("configurations", cnt, "worst", float(worst), arg)
