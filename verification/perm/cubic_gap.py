"""c** = max h over connected subcubic non-exceptional graphs with D = 4 other than Heawood minus two adjacent
vertices (exhaustive data up to 18 vertices + closure candidates).  Then every connected cubic G other than Heawood has
pm(G) <= max(c**/c*, 0.645) 24^{n/7}."""
import pickle, itertools
import networkx as nx
from bplib import pm
from exact import is_exc, is_eq, h, CSTAR
from closure import stats, bridge_parents
from closure2 import thread_parents, child2_parents
best = []
for f in ("subcubic_upto16.pkl", "subcubic_upto18.pkl"):
    d = pickle.load(open(f, "rb"))
    for v in d:
        for (n, e, D, p, E) in d[v]:
            if D == 4 and not is_exc(p, n, D) and not is_eq(p, n, D): best.append((h(p, n, D), v, p))
E = pickle.load(open("E_closed2.pkl", "rb")); cands = []
for X in E: cands += thread_parents(X)
for L in (2, 4):
    for X in E: cands += child2_parents([X], L)
    for X, Y in itertools.combinations_with_replacement(E, 2): cands += child2_parents([X, Y], L)
for X, Y in itertools.combinations_with_replacement(E, 2): cands += bridge_parents(X, Y) + bridge_parents(Y, X)
for H in cands:
    n, D = stats(H)
    if D == 4:
        p = pm(H)
        if not is_exc(p, n, D) and not is_eq(p, n, D): best.append((h(p, n, D), H.number_of_nodes(), p))
best.sort(reverse=True)
print("top D=4 values (h, vertices, pm):", [(round(x, 5), v, p) for x, v, p in best[:5]], " c* =", round(CSTAR, 5))
print("kappa_c bound = c**/c* =", round(best[0][0] / CSTAR, 5))
