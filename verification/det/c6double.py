"""P4* special case for determinants: C6 with three cut edges, where one outside vertex o is adjacent to two C6 vertices
z1, z2 (their common C6 neighbour w carries the third cut edge, to o1).  Absorb o: X = C6 + o, with |X| = 7 (one extra
vertex on w's side), so every nonzero term of det G uses exactly one cut edge out of {w, o}:
   |det G| <= |det(X - w)| sum_{y in N_Y(w)} |det(Y - y)| + |det(X - o)| sum_{y in N_Y(o)} |det(Y - y)|,
with X - w and X - o both 6-cycles (|det| = 2).  Y - y is connected (else o1 or the removed vertex is a cut vertex: C1),
so |det(Y - y)| <= beta Psi(Y - y) with beta <= hmax = 1.1031 (a member) or the class bound.
Worst case over: deg o = dx in 3..7, deg o1, deg of o's outside neighbours d_j in 3..7, and each Y-neighbour of a removed
vertex of degree 3 (factor theta) or >= 4 (theta0).  Target c* (the three unattached C6 vertices have degree 2)."""
import itertools
from decimal import Decimal as D, getcontext
getcontext().prec = 40
mu = D(24) ** (D(1) / D(14)); th = D(22) / D(25); th0 = D(108) ** (D(-1) / D(42)); cs = mu ** 2 / (3 * th ** 4)
def psi(d): return th ** (3 - d) if d <= 3 else th0 ** (3 - d)
def rr(d): return psi(d - 1) / psi(d)
rmax = max(th, th0)
hmax = D("1.10310")
worst = D(0); arg = None
for dx in range(3, 8):
    nd = dx - 2                                   # o's outside neighbours
    PX = mu ** 7 * psi(3) ** 3 * psi(2) ** 3 * psi(dx)
    for do1 in range(3, 8):
        for dds in itertools.combinations_with_replacement(range(3, 8), nd):
            for lowY in (0, 1):                   # lowY = 1: Y has a vertex of degree <= 2 of its own (forces c* everywhere)
                # child Y - o1: the d_j lose their o-edge; o1's Y-neighbours lose one (degree 3 -> theta, else theta0)
                b_o1 = cs if (lowY or any(dj == 3 for dj in dds)) else D(1)
                t_o1 = mu ** -1 / psi(do1) * rmax ** (do1 - 1)
                for dj in dds: t_o1 *= rr(dj)
                t_d = D(0)
                for j, dj in enumerate(dds):
                    b_d = cs if (lowY or do1 == 3 or any(dk == 3 for k, dk in enumerate(dds) if k != j)) else D(1)
                    t = mu ** -1 / psi(dj) * rmax ** (dj - 1) * rr(do1)
                    for k, dk in enumerate(dds):
                        if k != j: t *= rr(dk)
                    t_d += t * b_d
                R = 2 * (t_o1 * b_o1 + t_d) / PX
                if R / cs > worst: worst, arg = R / cs, (dx, do1, dds, lowY)
print(f"absorbed C6 + o gadget: worst ratio/target = {float(worst):.5f} at (deg o, deg o1, deg d_j) = {arg}")
