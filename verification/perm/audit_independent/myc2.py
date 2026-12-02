"""Independent class-C2 factors: vertex expansion at a degree-3 vertex (Q4), 4/5 mixed (Q5), 5-regular,
4-regular one level and depth 3 (explicit, with exact bookkeeping of which vertices dropped)."""
import itertools
from decimal import Decimal as D
from myfactors import Local, CS, bound, MU, TH, TH0, psi


def expansion_value(dv, nbr_degs, second):
    """v of degree dv with nbrs of degrees nbr_degs; second[i] = degrees of nbr i's other nbrs.
    returns sum over children H - v - w_i of ratio * bound (target 1)."""
    G = Local(); G.v("v", dv)
    for i, d in enumerate(nbr_degs):
        G.v(f"w{i}", d); G.e("v", f"w{i}")
        for j, s in enumerate(second[i]):
            G.v(f"w{i}_{j}", s); G.e(f"w{i}", f"w{i}_{j}")
    tot = D(0)
    for i in range(len(nbr_degs)):
        r, low, _ = G.ratio(["v", f"w{i}"])
        tot += r * bound(low)
    return tot


def worst_S1():
    res = {}
    for nb in itertools.combinations_with_replacement((3, 4, 5), 3):
        if max(nb) < 4: continue
        w = D(0)
        opts = [list(itertools.combinations_with_replacement((3, 4, 5), d - 1)) for d in nb]
        for sec in itertools.product(*opts):
            w = max(w, expansion_value(3, nb, sec))
        res[nb] = w
    return res


if __name__ == "__main__":
    S1 = worst_S1()
    for k, v in sorted(S1.items()): print("S1", k, float(v))
    print("S1 overall worst", float(max(S1.values())))
    # Q5 mixed: u degree 4, j nbrs of degree 5, min degree >= 4 everywhere
    for j in range(1, 5):
        nb = (5,) * j + (4,) * (4 - j)
        opts = [list(itertools.combinations_with_replacement((4, 5), d - 1)) for d in nb]
        w = max(expansion_value(4, nb, sec) for sec in itertools.product(*opts))
        print("Q5 deg-4 vertex with", j, "deg-5 nbrs:", float(w))
    print("5-regular:", float(expansion_value(5, (5,) * 5, [(5,) * 4] * 5)))
    lvl1 = expansion_value(4, (4,) * 4, [(4,) * 3] * 4)
    print("4-regular level 1:", float(lvl1))
    # explicit depth-3 in a 4-regular graph: level 1 at u, level 2 at a fresh deg-3 vertex a1 (nbr of u),
    # level 3 at another fresh vertex; C4-freeness forces all touched vertices as computed in the audit notes.
    # Level 2 in child C = H-u-v: a1 has degree 3, its three nbrs have degree 4 in C, their other nbrs degree 4 in C.
    lvl2 = expansion_value(3, (4, 4, 4), [(4, 4, 4)] * 3)       # all grandchildren min degree 3 -> bound 1
    print("level-2 factor at fresh vertex:", float(lvl2))
    # level 3: S1 worst at neighbour degrees (4,4,4) over all second-neighbour types
    l3 = S1[(4, 4, 4)]
    print("depth-3 product lvl1*lvl2*S1(4,4,4):", float(lvl1 * lvl2 * l3))
    # careful version: level-2 grandchildren bound = min over (c* if forced, else level-3 bound)
    w = D(0)
    for sec in itertools.product(*[list(itertools.combinations_with_replacement((3, 4), 3))] * 3):
        G = Local(); G.v("v", 3)
        tot = D(0)
        for i in range(3):
            G.v(f"w{i}", 4); G.e("v", f"w{i}")
            for j, s in enumerate(sec[i]): G.v(f"w{i}_{j}", s); G.e(f"w{i}", f"w{i}_{j}")
        for i in range(3):
            r, low, _ = G.ratio(["v", f"w{i}"])
            tot += r * (CS if low else l3)
        w = max(w, tot)
    print("depth-3 careful (level-3 only applied to C2 grandchildren):", float(lvl1 * w))
    # Q3 edge averaging
    for d in range(6, 10):
        worst = D(0)
        for k3 in range(d + 1):
            tot = (TH0 / (d - 1)) * (k3 * TH * CS + (d - k3) * TH0)
            worst = max(worst, tot)
        print("edge-averaging at degree", d, float(worst))
