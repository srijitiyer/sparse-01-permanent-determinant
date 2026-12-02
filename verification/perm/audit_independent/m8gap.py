"""Thread children with an M8 component (C6 + pendant path of length 2) attached by 2 or 3 edges from the removed
ends: not preempted by P4* (M8 excluded) and not covered by multicomp (m >= 4 only).  Exact h(M8); remaining
component Y bounded by 1 when every vertex touched in Y keeps degree >= 3, else c*.  The other child keeps
M8's degree-2 vertex x (and y), so its true bound is c*; we also report the cert1-style bound for it."""
import itertools
from decimal import Decimal as D
import networkx as nx
from myfactors import Local, CS, MU, TH, TH0, psi, bound

# M8: cycle c0..c5, pendant c0 - x - y.  Classes: A = {c0,c2,c4,y}, B = {c1,c3,c5,x}
M8 = nx.cycle_graph(6); M8.add_edges_from([(0, "x"), ("x", "y")])
hM8 = D(2) / (MU ** 8 * TH ** 8)
print("h(M8) =", float(hM8), " h(M8)/c* =", float(hM8 / CS))
# attachment options (vertex, degree in M8): one outside vertex of class B may take y plus optionally c2 (or c4);
# one outside vertex of class A may take one or two of {x, c3} / single c1,c3,c5.
attA_sets = [("y",), ("y", 2)]                       # edges from the class-B removed end; y must be covered
attB_sets = [(), ("x",), (3,), ("x", 3)]             # edges from the class-A removed end
degM8 = dict(M8.degree())


def value(L, a, b, N0rest, Nqrest, mode):
    """mode 'odd': M8 hangs on p0 only (L odd). mode 'even': on p0 (class B) and q (class A)."""
    best = None
    for SA in attA_sets:
        for SB in (attB_sets if mode == "even" else [()]):
            m = len(SA) + len(SB)
            if m < 2 or m > 3: continue
            if len(SA) + len(N0rest) != a - 1 or len(SB) + len(Nqrest) != b - 1: continue
            G = Local()
            G.v("p0", a); G.v("q", b)
            ts = [f"t{i}" for i in range(1, L + 1)]
            for t in ts: G.v(t, 2)
            path = ["p0"] + ts + ["q"]
            for u, v in zip(path, path[1:]): G.e(u, v)
            for z in SA: G.v(("m", z), degM8[z] + 1); G.e("p0", ("m", z))
            for z in SB: G.v(("m", z), degM8[z] + 1); G.e("q", ("m", z))
            for i, d in enumerate(N0rest): G.v(("u", i), d); G.e("p0", ("u", i))
            for i, d in enumerate(Nqrest): G.v(("w", i), d); G.e("q", ("w", i))
            if L % 2:
                split, other = ts + ["p0"], ts + ["q"]
            else:
                split, other = ts + ["p0", "q"], ts
            r1, _, nd1 = G.ratio(split)
            ylow = any(nd <= 2 for v, nd in nd1.items() if not (isinstance(v, tuple) and v[0] == "m"))
            # Y must receive >= 2 boundary edges (no bridges)
            yedges = len(N0rest) + (len(Nqrest) if mode == "even" else 1)
            if yedges < 2: continue
            b1 = hM8 * (CS if ylow else D(1))
            r2, low2, _ = G.ratio(other)
            true_val = (r1 * b1 + r2 * CS) / CS
            cert_val = (r1 * b1 + r2 * bound(low2)) / CS
            cert1_model = (r1 * CS + r2 * bound(low2)) / CS
            cand = (true_val, cert_val, cert1_model, L, a, b, SA, SB, N0rest, Nqrest)
            if best is None or cand[1] > best[1]: best = cand
    return best


worst = []
for L in range(1, 7):
    mode = "odd" if L % 2 else "even"
    for a in range(3, 8):
        for b in range(3, 8):
            for N0 in itertools.combinations_with_replacement((3, 4), max(0, a - 1 - 1)):
                for N0b in [N0, N0[:-1] if N0 else None]:
                    if N0b is None: continue
                    for Nq in itertools.combinations_with_replacement((3, 4), b - 1):
                        for Nqb in [Nq, Nq[:-1] if Nq else None, Nq[:-2] if len(Nq) >= 2 else None]:
                            if Nqb is None: continue
                            v = value(L, a, b, N0b, Nqb, mode)
                            if v: worst.append(v)
worst.sort(key=lambda x: -x[1])
print("configurations:", len(worst))
for w in worst[:8]:
    print(f"true {float(w[0]):.5f}  (other child at cert bound {float(w[1]):.5f}; cert1 model {float(w[2]):.5f})  L={w[3]} a={w[4]} b={w[5]} M8-att p0:{w[6]} q:{w[7]} rest N0={w[8]} Nq={w[9]}")
print("max true value:", float(max(w[0] for w in worst)))
