"""Rule V (2-vertex cut {r, c}, r a row, c a column) for the determinant induction.
Setting: G connected, no leaf, no bridge, no cut vertex (rules P1, P3, C1 first), and G - r - c has a component Z in E_det.
Every component of G - r - c touches both r and c (2-connectivity).  Group G - r - c = Z + Y (Y = all other components).
Exact identity (Z balanced):  det G = det Z * det G_Y + det(G_Z^0) * det Y,
   G_Y = Y + r + c (with the r-c entry eps),  G_Z^0 = Z + r + c without the r-c entry.
Bounds: |det G_Y| <= beta1 Psi(G_Y) (G_Y connected, smaller; beta1 = class bound unless G_Y in E_det -> finite case),
        |det Y| <= beta2 Psi(Y), beta2 <= max(class bound, hmax^m) with m <= (k_r + k_c)/2 member components in Y.
ratio = (D_Z/P_Z) beta1 psi(k_r+eps) psi(k_c+eps)/(psi(deg r) psi(deg c)) + (T_Z/P_Z) beta2 rho_Y/(mu^2 psi(deg r) psi(deg c))
P_Z = mu^|Z| prod psi(deg_G v) over Z.  rho_Y = prod over Y's attachment vertices of psi(d-1)/psi(d) (d = G-degree).
Target: c* if G has a vertex of degree <= 2, else 1.  Report the worst ratio/target for each member."""
import itertools, pickle, sys
from fractions import Fraction as F
from decimal import Decimal as D, getcontext
import networkx as nx
getcontext().prec = 40
mu = D(24) ** (D(1) / D(14)); th = D(22) / D(25); th0 = D(108) ** (D(-1) / D(42)); cs = mu ** 2 / (3 * th ** 4)
def psi(d): return th ** (3 - d) if d <= 3 else th0 ** (3 - d)
def rr(d): return psi(d - 1) / psi(d)          # cost when a vertex of G-degree d loses one edge
E = pickle.load(open("E_det.pkl", "rb")); E = [nx.convert_node_labels_to_integers(X) for X in E]
def det_int(M):
    n = len(M)
    if n == 0: return 1
    A = [row[:] for row in M]; sign = 1; prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            sw = next((i for i in range(k + 1, n) if A[i][k] != 0), None)
            if sw is None: return 0
            A[k], A[sw] = A[sw], A[k]; sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return sign * A[n - 1][n - 1]
def h_of(X):
    col = nx.bipartite.color(X); R = [v for v in X if col[v] == 0]; C = [v for v in X if col[v] == 1]
    M = [[1 if X.has_edge(a, b) else 0 for b in C] for a in R]; d = abs(det_int(M))
    P = mu ** X.number_of_nodes()
    for v in X: P *= psi(X.degree(v))
    return D(d) / P
hs = [h_of(X) for X in E]; hmax = max(hs)
print("members:", len(E), "hmax =", float(hmax))
HMAXY = hmax
def y_profiles(sr, sc, eps, zlow, kmax=7, c4ctx=True):
    """all Y-profiles -> list of (F1, F2, target)"""
    out = []
    for kr in range(1, kmax + 1):
        for kc in range(1, kmax + 1):
            degr, degc = sr + kr + eps, sc + kc + eps
            if c4ctx and not (3 <= degr <= 6 and (sr >= 2 or kr >= 2)): continue   # r = r2 lies on a good 4-cycle
            k = kr + kc
            for n2 in range(0, k + 1):
                for n3 in range(0, k - n2 + 1):
                    n4 = k - n2 - n3
                    for yl in (0, 1):
                        glow = zlow or degr <= 2 or degc <= 2 or n2 > 0 or yl
                        target = cs if glow else D(1)
                        gylow = (kr + eps) <= 2 or (kc + eps) <= 2 or n2 > 0 or yl
                        b1 = cs if gylow else D(1)
                        ylow = (n2 + n3) > 0 or yl
                        b2 = max(cs if ylow else D(1), HMAXY ** (k // 2))
                        rho = th ** (n2 + n3) * th0 ** n4
                        den = psi(degr) * psi(degc)
                        F1 = b1 * psi(kr + eps) * psi(kc + eps) / den
                        F2 = b2 * rho / (mu ** 2 * den)
                        out.append((F1, F2, target))
    return out
cache = {}
worst_by = []
ONLY = [int(x) for x in sys.argv[1].split(',')] if len(sys.argv) > 1 else range(len(E))
for zi, Z in enumerate(E):
    if zi not in ONLY: continue
    col = nx.bipartite.color(Z)
    worst = (D(0), None)
    for orient in (0, 1):
        rows = [v for v in Z if col[v] == orient]; cols = [v for v in Z if col[v] != orient]
        M = [[1 if Z.has_edge(a, b) else 0 for b in cols] for a in rows]
        n = len(rows); dZ = det_int(M)
        # adjugate: adj[j][i] = (-1)^(i+j) det(M minus row i, col j)
        adj = [[(-1) ** (i + j) * det_int([[M[a][b] for b in range(n) if b != j] for a in range(n) if a != i]) for i in range(n)] for j in range(n)]
        forced_c = [i for i, a in enumerate(rows) if Z.degree(a) == 1]     # rows of degree 1 must attach to c
        forced_r = [j for j, b in enumerate(cols) if Z.degree(b) == 1]     # cols of degree 1 must attach to r
        for ksr in range(1, n + 1):
            for Sr in itertools.combinations(range(n), ksr):
                if not set(forced_r) <= set(Sr): continue
                for ksc in range(1, n + 1):
                    for Sc in itertools.combinations(range(n), ksc):
                        if not set(forced_c) <= set(Sc): continue
                        T = abs(sum(adj[j][i] for j in Sr for i in Sc))
                        P = mu ** Z.number_of_nodes()
                        zl = False
                        for i, a in enumerate(rows):
                            dg = Z.degree(a) + (1 if i in Sc else 0); P *= psi(dg); zl |= dg <= 2
                        for j, b in enumerate(cols):
                            dg = Z.degree(b) + (1 if j in Sr else 0); P *= psi(dg); zl |= dg <= 2
                        A = D(abs(dZ)) / P; B = D(T) / P
                        for eps in (0, 1):
                            key = (ksr, ksc, eps, zl)
                            if key not in cache: cache[key] = y_profiles(ksr, ksc, eps, zl)
                            for F1, F2, tg in cache[key]:
                                v = (A * F1 + B * F2) / tg
                                if v > worst[0]: worst = (v, (orient, Sr, Sc, eps))
    worst_by.append((Z.number_of_nodes(), sorted(d for _, d in Z.degree()), float(hs[zi]), float(worst[0]), worst[1]))
    print(f"Z#{zi} |Z|={Z.number_of_nodes()} h={float(hs[zi]):.4f}: worst ratio/target {float(worst[0]):.5f} {'OK' if worst[0] <= 1 else 'FAIL'} at {worst[1]}", flush=True)
