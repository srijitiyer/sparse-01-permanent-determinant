"""Local certificate factors for the general (any degree) potential
   Psi(G) = mu^{2n} prod_v psi(deg v),  psi(d) = theta^{3-d} (d<=3), theta0^{3-d} (d>=4),
   class bounds: c* for graphs with a vertex of degree <= 2, 1 for min degree >= 3.
A child gets bound c* only when some affected vertex is forced down to degree <= 2; otherwise bound 1 (worst case).
Prints the worst single-level factor (relative to the parent's target) for every site type."""
import itertools
from decimal import Decimal as D, getcontext
getcontext().prec = 40
mu = D(24) ** (D(1) / D(14)); th = D(22) / D(25); th0 = (D(2) / mu ** 6) ** (D(1) / D(6))
cs = mu ** 2 / (3 * th ** 4)
def psi(d): return th ** (3 - d) if d <= 3 else th0 ** (3 - d)
def r(d): return th if d <= 3 else th0          # factor when a vertex of degree d loses one edge (d >= 2)
TYPES = [2, 3, 4, 5]                             # possible degrees of 'N' vertices (degree 1 removed first by R1)
def cls(affected):                               # child bound given degrees of affected (dropping) vertices
    return cs if any(d <= 3 for d in affected) else D(1)
res = []
# ---- parent with a vertex of degree <= 2 (target c*): maximal threads
for L in range(1, 7):
    for a in (3, 4, 5):
        for b in (3, 4, 5):
            if a > b: continue
            worst = D(0); wconf = None
            for N0 in itertools.combinations_with_replacement(TYPES, a - 1):
                for Nq in itertools.combinations_with_replacement(TYPES, b - 1):
                    if L % 2:
                        fa = mu ** (-(L + 1)) * th ** (-L) / psi(a) * r(b)
                        for d in N0: fa *= r(d)
                        fa *= cls(list(N0) + [b])
                        fb = mu ** (-(L + 1)) * th ** (-L) / psi(b) * r(a)
                        for d in Nq: fb *= r(d)
                        fb *= cls(list(Nq) + [a])
                        tot = (fa + fb) / cs
                    else:
                        f1 = mu ** (-L) * th ** (-L) * r(a) * r(b) * cls([a, b])
                        f2 = mu ** (-L - 2) * th ** (-L) / psi(a) / psi(b)
                        for d in list(N0) + list(Nq): f2 *= r(d)
                        f2 *= cls(list(N0) + list(Nq))
                        tot = (f1 + f2) / cs
                    if tot > worst: worst, wconf = tot, (N0, Nq)
            res.append((f"thread L={L} ends ({a},{b})", worst, wconf))
# ---- leaf x with neighbour y
for dy in (2, 3, 4, 5):
    worst = D(0)
    for Ny in itertools.combinations_with_replacement(TYPES, dy - 1):
        f = mu ** -2 / (psi(1) * psi(dy))
        for d in Ny: f *= r(d)
        f *= cls(list(Ny)); worst = max(worst, f / cs)
    res.append((f"leaf, neighbour degree {dy}", worst, None))
for name, w, conf in res:
    flag = "OK " if w <= 1 else "BAD"
    print(f"{flag} {name}: worst factor/c* = {float(w):.5f}  {'' if conf is None else 'at N0,Nq=' + str(conf)}")
