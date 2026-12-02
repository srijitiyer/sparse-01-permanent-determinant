"""Independent P6 (parallel even threads) factor with explicit local graph, allowing degree-2 neighbours.
pm(H) = pm(X0) + k pm(X1); X0 = H - interiors; if p0 (or q) is a leaf in X0, pm(X0) = pm(X0 - p0 - w)."""
import itertools
from decimal import Decimal as D
from myfactors import Local, CS, bound

FIRST = (2, 3, 4, 5, 6)
SECOND = (3, 4)


def p6_value(k, Ls, a, b, N0, Nq, s0, sq):
    G = Local(); G.v("p0", a); G.v("q", b)
    ints = []
    for t, L in enumerate(Ls):
        P = [f"t{t}_{i}" for i in range(L)]
        for v in P: G.v(v, 2)
        path = ["p0"] + P + ["q"]
        for x, y in zip(path, path[1:]): G.e(x, y)
        ints += P
    for i, d in enumerate(N0):
        G.v(("u", i), d); G.e("p0", ("u", i))
        for j, s in enumerate(s0[i]): G.v(("u", i, j), s); G.e(("u", i), ("u", i, j))
    for i, d in enumerate(Nq):
        G.v(("w", i), d); G.e("q", ("w", i))
        for j, s in enumerate(sq[i]): G.v(("w", i, j), s); G.e(("w", i), ("w", i, j))
    rX0, lowX0, _ = G.ratio(ints)
    oneX0 = rX0 * bound(lowX0)
    rem = list(ints)
    if a - k == 1: rem += ["p0", ("u", 0)]
    if b - k == 1: rem += ["q", ("w", 0)]
    if len(rem) > len(ints):
        r2, l2, _ = G.ratio(rem)
        vX0 = min(oneX0, r2 * bound(l2))
    else:
        vX0 = oneX0
    rX1, lowX1, _ = G.ratio(ints + ["p0", "q"])
    return (vX0 + k * rX1 * bound(lowX1)) / CS


worst = (D(0), None)
for k in (2, 3):
    for Ls in itertools.combinations_with_replacement((2, 4, 6), k):
        for a in range(k + 1, 8):
            for b in range(a, 8):
                for N0 in itertools.combinations_with_replacement(FIRST, a - k):
                    for Nq in itertools.combinations_with_replacement(FIRST, b - k):
                        s0opts = [list(itertools.combinations_with_replacement(SECOND, d - 1)) if (a - k == 1 and i == 0) else [()]
                                  for i, d in enumerate(N0)]
                        sqopts = [list(itertools.combinations_with_replacement(SECOND, d - 1)) if (b - k == 1 and i == 0) else [()]
                                  for i, d in enumerate(Nq)]
                        # vertices not deleted only need degree >= adjacency count; pad seconds for consistency
                        for s0 in itertools.product(*s0opts):
                            for sq in itertools.product(*sqopts):
                                v = p6_value(k, Ls, a, b, N0, Nq, s0, sq)
                                if v > worst[0]: worst = (v, (k, Ls, a, b, N0, Nq, s0, sq))
print("P6 worst (explicit, degree-2 neighbours allowed):", float(worst[0]), worst[1])
# same restricted to neighbour degrees >= 3 (cert_p6's model)
worst3 = (D(0), None)
for k in (2, 3):
    for Ls in itertools.combinations_with_replacement((2, 4, 6), k):
        for a in range(k + 1, 8):
            for b in range(a, 8):
                for N0 in itertools.combinations_with_replacement((3, 4, 5, 6), a - k):
                    for Nq in itertools.combinations_with_replacement((3, 4, 5, 6), b - k):
                        s0opts = [list(itertools.combinations_with_replacement(SECOND, d - 1)) if (a - k == 1 and i == 0) else [()] for i, d in enumerate(N0)]
                        sqopts = [list(itertools.combinations_with_replacement(SECOND, d - 1)) if (b - k == 1 and i == 0) else [()] for i, d in enumerate(Nq)]
                        for s0 in itertools.product(*s0opts):
                            for sq in itertools.product(*sqopts):
                                v = p6_value(k, Ls, a, b, N0, Nq, s0, sq)
                                if v > worst3[0]: worst3 = (v, (k, Ls, a, b, N0, Nq))
print("P6 worst with neighbour degrees >= 3:", float(worst3[0]), worst3[1])
