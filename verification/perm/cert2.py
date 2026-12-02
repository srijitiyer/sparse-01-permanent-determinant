"""Rigorous local factors for connected graphs of minimum degree >= 3 that are not cubic (class C2, target 1).
psi as before; children bound c* if an affected vertex drops to degree 2, else 1.
S1: degree-3 vertex v with a neighbour of degree >= 4 (vertex expansion at v).
S3: min degree >= 4, degree-4 vertex adjacent to a degree-5 vertex (vertex expansion).
S4: 5-regular.   S5: 4-regular, depth-3 certificate.   E6: max degree >= 6, edge-averaging at a max-degree vertex.
'type' of a second neighbour: L (degree 3: drops to 2) or H (degree >= 4)."""
import itertools
from decimal import Decimal as D, getcontext
getcontext().prec = 50
mu = D(24) ** (D(1) / D(14)); th = D(22) / D(25); th0 = D(108) ** (D(-1) / D(42)); cs = mu ** 2 / (3 * th ** 4)
def psi(d): return th ** (3 - d) if d <= 3 else th0 ** (3 - d)
def r(d): return th if d <= 3 else th0
def bnd(aff): return cs if any(d <= 3 for d in aff) else D(1)
out = []
# S1
worstS1 = D(0); arg = None
for degs in itertools.product((3, 4, 5), repeat=3):
    if max(degs) < 4 or list(degs) != sorted(degs, reverse=True): continue
    # for each neighbour w_i, its other neighbours: all H is worst (checked by enumerating counts of L)
    tot_worst = D(0)
    choices = [range(0, degs[i]) for i in range(3)]      # number of L among the d_i - 1 other neighbours of w_i
    for Ls in itertools.product(*choices):
        tot = D(0)
        for i in range(3):
            di = degs[i]; nl = Ls[i]
            others_v = [degs[j] for j in range(3) if j != i]
            aff = others_v + [3] * nl + [4] * (di - 1 - nl)
            f = mu ** -2 / (psi(3) * psi(di))
            for d in aff: f *= r(d)
            tot += f * bnd(aff)
        if tot > tot_worst: tot_worst = tot
    out.append((f"S1 degree-3 vertex with neighbour degrees {degs}", tot_worst))
# S3: delta >= 4, u degree 4 with j neighbours of degree 5 (j >= 1), the rest degree 4; second neighbours degree >= 4
for j in range(1, 5):
    nb = [5] * j + [4] * (4 - j)
    tot = D(0)
    for i, dw in enumerate(nb):
        aff = [nb[k] for k in range(4) if k != i] + [4] * (dw - 1)   # all affected have degree >= 4 (min degree >= 4)
        f = mu ** -2 / (psi(4) * psi(dw))
        for d in aff: f *= r(d)
        tot += f * bnd(aff)
    out.append((f"S3 degree-4 vertex, {j} neighbours of degree 5 (min degree >= 4)", tot))
# S4: 5-regular
f = mu ** -2 / (psi(5) ** 2) * th0 ** 8
out.append(("S4 5-regular vertex expansion", 5 * f))
# S5: 4-regular depth 3: level1 4 * mu^-2 th0^8, then two levels at fresh degree-3 vertices (worst S1 factor)
lvl1 = 4 * mu ** -2 * th0 ** 8
worst_deg3 = max(v for name, v in out if name.startswith("S1"))
out.append(("S5 4-regular: level-1 factor (supercritical)", lvl1))
out.append(("S5 4-regular depth-3 certificate = lvl1 * (worst S1)^2", lvl1 * worst_deg3 ** 2))
# E6: edge averaging at u of degree d >= 6 (children G - uv: u drops (theta0), v drops (r(d_v)); bound c* if d_v = 3)
for d in range(6, 10):
    worst = D(0)
    for k3 in range(0, d + 1):        # number of degree-3 neighbours
        tot = (th0 / (d - 1)) * (k3 * th * cs + (d - k3) * th0 * 1)
        worst = max(worst, tot)
    out.append((f"E6 edge-averaging at degree {d}", worst))
# edge-averaging at degree 5 with >= 1 degree-3 neighbour (alternative to vertex expansion)
for k3 in range(1, 6):
    tot = (th0 / 4) * (k3 * th * cs + (5 - k3) * th0)
    out.append((f"E5 edge-averaging at degree 5 with {k3} degree-3 neighbours", tot))
for name, v in out:
    print(f"{'OK ' if v <= 1 else 'BAD'} {name}: {float(v):.5f}")
