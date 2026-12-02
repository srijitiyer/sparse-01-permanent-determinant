"""The T2 frames for |det| (hypothesis `C1T2FrameD`, ABWDetStepT2): H = Z + {x1, y, p0, u}, Z a member of
E_det (either orientation) equal to the inner grandchild G_u = H - x1 - y - p0 - u.  Thread p0 - x1 - y - q
(q a Z-row of Z-degree 2, so deg q = 3), p0 ~ x1, u, u' (u' a Z-row, deg u' = 1 + deg_Z u' >= 4), u ~ p0 and
a set S of Z-columns (deg u = 1 + |S| >= 4), the two Z-neighbours w of q have deg_Z w + [w in S] >= 4.
Filter: minimum degree >= 2, no containment.  Report counts and the exceptional ones (|det| > c* Psi)."""
import itertools, sys
from fractions import Fraction
from decimal import Decimal as D, getcontext
getcontext().prec = 40
import os as _os; _LS = _os.path.dirname(_os.path.abspath(__file__))  # this folder: det/lean_support
sys.path.insert(0, _LS)
import importlib.util
spec = importlib.util.spec_from_file_location("tp", _os.path.join(_LS, "thick_patterns.py"))
mu = D(24) ** (D(1) / D(14)); th = D(22) / D(25); th0 = D(108) ** (D(-1) / D(42)); cs = mu ** 2 / (3 * th ** 4)
def psi(d): return th ** (3 - d) if d <= 3 else th0 ** (3 - d)
src = open(_os.path.join(_LS, "thick_patterns.py")).read()
M = eval(src[src.index("M = {") + 4: src.index("}\n", src.index("M = {")) + 1])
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
def ratio(F):
    n = len(F); P = mu ** (2 * n)
    for i in range(n): P *= psi(sum(F[i]))
    for j in range(n): P *= psi(sum(F[i][j] for i in range(n)))
    return D(det(F)) / P / cs
def nocont(F):
    n = len(F)
    R = [frozenset(j for j in range(n) if F[i][j]) for i in range(n)]
    Cc = [frozenset(i for i in range(n) if F[i][j]) for j in range(n)]
    for X in (R, Cc):
        for a in range(n):
            if len(X[a]) < 2: continue
            for b in range(n):
                if a != b and X[a] <= X[b]: return False
    return True
tot = ok = exc = 0; worst = D(0)
for name, G in M.items():
    for tr in (False, True):
        Z = [list(r) for r in zip(*G)] if tr else [list(r) for r in G]
        n = len(Z)
        rdeg = [sum(Z[i]) for i in range(n)]; cdeg = [sum(Z[i][j] for i in range(n)) for j in range(n)]
        for q in range(n):
            if rdeg[q] != 2: continue
            ws = [j for j in range(n) if Z[q][j]]
            for up in range(n):
                if up == q or rdeg[up] < 3: continue
                for k in range(3, n + 1):
                    for S in itertools.combinations(range(n), k):
                        if any(cdeg[w] + (w in S) < 4 for w in ws): continue
                        # H: rows Z(0..n-1), x1 = n, u = n+1 ; cols Z(0..n-1), p0 = n, y = n+1
                        N = n + 2
                        F = [[0] * N for _ in range(N)]
                        for i in range(n):
                            for j in range(n): F[i][j] = Z[i][j]
                        x1, u, p0, y = n, n + 1, n, n + 1
                        F[x1][p0] = F[x1][y] = 1
                        F[q][y] = 1
                        F[up][p0] = 1; F[u][p0] = 1
                        for j in S: F[u][j] = 1
                        tot += 1
                        if min(min(sum(r) for r in F), min(sum(F[i][j] for i in range(N)) for j in range(N))) < 2: continue
                        if not nocont(F): continue
                        ok += 1
                        v = ratio(F); worst = max(worst, v) if v <= 1 else worst
                        if v > 1: exc += 1; print("exceptional", name, "T" if tr else "", q, up, S, float(v))
print("T2 frames:", tot, "| min degree 2 and no containment:", ok, "| exceptional:", exc, "| worst other:", float(worst))
