"""Thick lemma data: for each member Z of E_det (both orientations), the attachment patterns
(S0 = Z-rows adjacent to an outside column p, S1 = Z-columns adjacent to an outside row q, p !~ q)
with no containment among Z-vertices (Z-internal pairs, N(z) <= N(p), N(z) <= N(q)) and no
vertex of degree < 2.  Also h_det(Z).  Mirrors the Lean check `ThickOK` (ABWDetThick)."""
import itertools
from fractions import Fraction
from decimal import Decimal as D, getcontext
getcontext().prec = 40
mu = D(24) ** (D(1) / D(14)); th = D(22) / D(25); th0 = D(108) ** (D(-1) / D(42))
cs = mu ** 2 / (3 * th ** 4)
def psi(d): return th ** (3 - d) if d <= 3 else th0 ** (3 - d)
M = {
 "E01": [[1]],
 "E02": [[1,1,0],[1,0,1],[0,1,1]],
 "E03": [[1,1,0,0],[1,0,1,0],[1,0,0,1],[0,1,1,1]],
 "E05": [[1,1,0,0],[1,0,1,0],[1,0,0,1],[0,1,0,1]],
 "E06": [[1,1,0,0,0],[1,0,1,0,0],[1,0,0,1,0],[1,0,0,0,1],[0,1,1,1,1]],
 "E07": [[1,1,0,0,0],[1,0,1,1,0],[1,0,0,0,1],[0,1,1,0,1],[0,1,0,1,0]],
 "E08": [[1,1,0,0,0],[1,0,1,0,0],[1,0,0,1,0],[1,0,0,0,1],[0,1,0,1,1]],
 "E16": [[1,1,1,0,0],[1,0,0,1,0],[0,1,0,0,1],[0,0,1,1,0],[1,0,1,0,1]],
 "E09": [[1,1,1,0,0,0],[1,0,0,1,0,0],[1,0,0,0,1,0],[0,1,0,0,0,1],[0,0,1,0,0,1],[0,0,0,1,1,0]],
 "E11": [[1,1,1,0,0,0],[1,0,0,1,1,0],[1,0,0,0,0,1],[0,1,0,1,0,0],[0,1,0,0,1,0],[0,0,1,0,0,1]],
 "E12": [[1,1,1,0,0,0,0],[1,0,0,1,1,0,0],[1,0,0,0,0,1,1],[0,1,0,1,0,0,0],[0,1,0,0,1,0,0],[0,0,1,0,0,1,0],[0,0,1,0,0,0,1]],
 "E13": [[1,1,1,0,0,0,0],[1,0,0,1,0,0,0],[1,0,0,0,1,0,0],[1,0,0,0,0,1,0],[0,1,0,0,0,0,1],[0,0,1,0,0,0,1],[0,0,0,1,1,1,0]],
 "E14": [[1,1,1,0,0,0,0],[1,0,0,1,0,0,0],[1,0,0,0,1,0,0],[0,1,0,0,0,1,0],[0,1,0,0,0,0,1],[0,0,1,0,0,1,1],[0,0,0,1,1,0,0]],
 "E15": [[1,1,1,1,0,0,0,0],[1,0,0,0,1,0,0,0],[1,0,0,0,0,1,0,0],[1,0,0,0,0,0,1,0],[0,1,0,0,0,0,0,1],[0,0,1,0,0,0,0,1],[0,0,0,1,0,0,0,1],[0,0,0,0,1,1,1,0]],
}
def det(A):
    n = len(A); A = [[Fraction(x) for x in r] for r in A]; d = Fraction(1)
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c] != 0), None)
        if p is None: return 0
        if p != c: A[c], A[p] = A[p], A[c]; d = -d
        d *= A[c][c]
        for r in range(c + 1, n):
            f = A[r][c] / A[c][c]
            for k in range(c, n): A[r][k] -= f * A[c][k]
    return abs(int(d))
def hval(G):
    n = len(G); P = mu ** (2 * n)
    for i in range(n): P *= psi(sum(G[i]))
    for j in range(n): P *= psi(sum(G[i][j] for i in range(n)))
    return D(det(G)) / P
def patterns(G):
    """all (S0, S1) (bitmasks) with no leaf and no containment"""
    n = len(G); out = []
    for s0 in range(2 ** n):
        for s1 in range(2 ** n):
            S0 = [(s0 >> i) & 1 for i in range(n)]; S1 = [(s1 >> j) & 1 for j in range(n)]
            NR = [{("c", j) for j in range(n) if G[i][j]} | ({"p"} if S0[i] else set()) for i in range(n)]
            NC = [{("r", i) for i in range(n) if G[i][j]} | ({"q"} if S1[j] else set()) for j in range(n)]
            if any(len(x) < 2 for x in NR + NC): continue
            bad = any(NR[a] <= NR[b] for a in range(n) for b in range(n) if a != b)
            bad |= any(NC[a] <= NC[b] for a in range(n) for b in range(n) if a != b)
            # N(z) <= N(p): z a Z-column, q not in N(z), Z-rows of z all in S0
            bad |= any(not S1[j] and all(S0[i] for i in range(n) if G[i][j]) for j in range(n))
            bad |= any(not S0[i] and all(S1[j] for j in range(n) if G[i][j]) for i in range(n))
            if bad: continue
            out.append((S0, S1))
    return out
for name, G in M.items():
    for tr in (False, True):
        GG = [list(r) for r in zip(*G)] if tr else G
        h = hval(GG)
        pats = patterns(GG)
        sizes = sorted({(sum(a), sum(b)) for a, b in pats})
        big = sorted({(sum(a), sum(b)) for a, b in pats if sum(a) + sum(b) >= 4})
        print(f"{name}{'T' if tr else ' '} n={len(G)} h={float(h):.5f} pats={len(pats)} sizes>=4: {big}")
        if name in ("E02", "E03") :
            for a, b in pats:
                if sum(a) + sum(b) >= 4:
                    unatt_low = [("r", i) for i in range(len(GG)) if not a[i] and sum(GG[i]) <= 2] + \
                        [("c", j) for j in range(len(GG)) if not b[j] and sum(GG[i][j] for i in range(len(GG))) <= 2]
                    print("   ", a, b, "unattached low:", len(unatt_low))
