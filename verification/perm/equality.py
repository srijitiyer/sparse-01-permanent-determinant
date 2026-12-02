"""Graphs with h = c* exactly: base (<=16 vertices) and all closure candidates.  Needed for the equality case of Thm C."""
import pickle, itertools
import networkx as nx
from bplib import pm
from exact import is_eq
from closure import stats, Store, bridge_parents
from closure2 import thread_parents, child2_parents
E = pickle.load(open("E_closed2.pkl", "rb")); eq = Store()
data = pickle.load(open("subcubic_upto16.pkl", "rb"))
for v in data:
    for (n, e, D, p, edges) in data[v]:
        if D > 0 and is_eq(p, n, D): eq.add(nx.Graph(edges))
cands = []
for X in E: cands += thread_parents(X)
for L in (2, 4):
    for X in E: cands += child2_parents([X], L)
    for X, Y in itertools.combinations_with_replacement(E, 2): cands += child2_parents([X, Y], L)
for X, Y in itertools.combinations_with_replacement(E, 2): cands += bridge_parents(X, Y) + bridge_parents(Y, X)
for H in cands:
    n, D = stats(H)
    if is_eq(pm(H), n, D): eq.add(H)
for X in eq.all():
    n, D = stats(X)
    print("equality graph: v =", X.number_of_nodes(), "D =", D, "pm =", pm(X), "is Heawood minus an edge's endpoints:",
          any(nx.is_isomorphic(X, nx.heawood_graph().subgraph(set(range(14)) - {a, b})) for a, b in [(0, 1)]))
