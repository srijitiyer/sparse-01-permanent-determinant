"""The 4-cycle rule for determinants.  Rows r1, r2 (same class) with t >= 2 common neighbours.
det A = det(A with r2 -> r2 - r1); expanding along that row,
|det A| <= sum_{c in N2\\N1} |det(A - r2 - c)| + sum_{c in N1\\N2} |det(A - r2 - c)|.
Factor relative to the parent's target with the general potential (psi, class bounds c* / 1).
Unknowns: degrees of all involved vertices (2..6) and of their other neighbours (low/high).
Worst case over: d1, d2, t, degrees of the columns in N2 (common and private), N1-private columns, and neighbour types."""
import itertools
from decimal import Decimal as D, getcontext
getcontext().prec = 40
mu = D(24) ** (D(1) / D(14)); th = D(22) / D(25); th0 = D(108) ** (D(-1) / D(42)); cs = mu ** 2 / (3 * th ** 4)
def psi(d): return th ** (3 - d) if d <= 3 else th0 ** (3 - d)
def r(d): return th if d <= 3 else th0
def worst_col(dc, adjacent, d1):
    """max over the column's other neighbours of psi(dc)^-1 * prod r(other nbrs) and whether a drop to <=2 is forced.
    adjacent: column is a neighbour of r2 (then its other dc-1 neighbours lose an edge; r1 may be among them only if common);
    for a non-adjacent column (in N1 only) all dc neighbours lose an edge, one of them is r1 (degree d1)."""
    best = []
    others = dc - 1
    for lows in range(others + 1):
        f = 1 / psi(dc)
        aff = []
        if adjacent:
            f *= th ** lows * th0 ** (others - lows); aff = [3] * lows + [4] * (others - lows)
        else:
            f *= r(d1) * th ** lows * th0 ** (others - lows); aff = [d1] + [3] * lows + [4] * (others - lows)
        best.append((f, any(d <= 3 for d in aff)))
    return best
res = []
for d1 in range(2, 7):
    for d2 in range(2, 7):
        for t in range(2, min(d1, d2) + 1):
            if d1 == d2 == t: continue          # equal rows: det = 0
            worst = D(0)
            # degrees of r2's neighbours: t common (degree >= 2 each), d2 - t private (>= 2); private N1 columns (>= 2)
            for cdeg in itertools.product((2, 3, 4), repeat=1):
                pass
            # enumerate homogeneous worst cases: every column of a given kind has the same degree in {2,3,4}
            for dcom in (2, 3, 4):
                for dp2 in (2, 3, 4):
                    for dp1 in (2, 3, 4):
                        # r2's neighbour factor product when r2 is removed: each neighbour y != c loses an edge
                        rc = {2: th, 3: th, 4: th0}
                        tot_pairs = []
                        # parent target: worst case parent class c* if some vertex has degree <= 2 else 1
                        parent_low = min(d1, d2, dcom, dp2, dp1) <= 2
                        target = cs if parent_low else D(1)
                        tot = D(0)
                        # children adjacent: c ranges over N2 \\ N1 (count d2 - t, degree dp2)
                        for (fc, forced) in [max(worst_col(dp2, True, d1), key=lambda z: z[0])]:
                            prodN2 = rc[dcom] ** t * rc[dp2] ** (d2 - t - 1)
                            f = mu ** -2 / psi(d2) * prodN2 * fc
                            low = forced or dcom <= 3 or (d2 - t - 1 > 0 and dp2 <= 3)
                            tot += (d2 - t) * f * (cs if low else D(1))
                        for (fc, forced) in [max(worst_col(dp1, False, d1), key=lambda z: z[0])]:
                            prodN2 = rc[dcom] ** t * rc[dp2] ** (d2 - t)
                            f = mu ** -2 / psi(d2) * prodN2 * fc
                            low = forced or dcom <= 3 or (d2 - t > 0 and dp2 <= 3) or d1 <= 3
                            tot += (d1 - t) * f * (cs if low else D(1))
                        worst = max(worst, tot / target)
            res.append((d1, d2, t, worst))
for d1, d2, t, w in res:
    if d1 <= d2: print(f"rows of degree ({d1},{d2}) sharing {t}: worst factor {float(w):.4f} {'OK' if w <= 1 else 'BAD'}")
