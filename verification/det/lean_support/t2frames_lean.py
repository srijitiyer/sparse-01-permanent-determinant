"""The T2 frame check exactly as the Lean definition `T2ClosedD` (ABWDetClosure4.lean).

For a member X of E_det (either orientation, m = order) the frame is the permanent's
`t12Frame X (oneAt q) u' W`: new rows x (index m) and w (m+1), new columns p (m) and q' (m+1),
x ~ p, q'; w ~ q'; the column p is adjacent to the single row q of X, the column q' to the row u',
and w to the columns W of X.  In the T2 configuration x = x1, p = y, q' = p0, w = u, q = the thread
end, u' = the other neighbour of p0, W = N(u) - p0.

Pre-filters (all on X and W, as in Lean): rowDeg X q = 2, rowDeg X u' >= 3, |W| >= 3, and every
column j of X adjacent to q has colDeg X j + [j in W] >= 4.  Filter: no containment (NoContainM).
No minimum-degree filter.  Exceptional test: the exact integer ExcTest (as detframes.py).
Prints per-member counts and the worst non-exceptional ratio |det| / (c* Psi)."""
import sys
import os as _os; _LS = _os.path.dirname(_os.path.abspath(__file__))  # this folder: det/lean_support
sys.path.insert(0, _LS)
from detframes import M, ORDER, T, t12Frame, noContain, excTest, ratio, cert, isC4Free

tot = dict(frames=0, nc=0, exc=0, mindeg1=0); worst = 0.0
for name in ORDER:
    for orient in ("", "T"):
        X = M[name] if orient == "" else T(M[name]); m = len(X)
        rd = [sum(X[i]) for i in range(m)]; cd = [sum(X[i][j] for i in range(m)) for j in range(m)]
        cnt = dict(frames=0, nc=0, exc=0, mindeg1=0)
        for q in range(m):
            if rd[q] != 2: continue
            for up in range(m):
                if rd[up] < 3: continue
                for s in range(2 ** m):
                    W = [(s >> j) & 1 == 1 for j in range(m)]
                    if sum(W) < 3: continue
                    if any(X[q][j] and cd[j] + (1 if W[j] else 0) < 4 for j in range(m)): continue
                    Sp = [i == q for i in range(m)]
                    F = t12Frame(X, Sp, up, W)
                    cnt["frames"] += 1
                    if not noContain(F): continue
                    cnt["nc"] += 1
                    n = len(F)
                    if min(min(sum(r) for r in F), min(sum(F[i][j] for i in range(n)) for j in range(n))) < 2:
                        cnt["mindeg1"] += 1
                    if excTest(F):
                        cnt["exc"] += 1
                        print("  exceptional", name + orient, q, up, W, cert(F))
                    else:
                        worst = max(worst, ratio(F))
        for k in tot: tot[k] += cnt[k]
        print(f"{name}{orient}: {cnt}")
print("TOTAL", tot, "worst non-exceptional |det|/(c* Psi) =", round(worst, 5))
