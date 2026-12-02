import os
"""Cap audit, step 0: facts about E_det used by the 'natural cap' arguments (sizes, side sizes, max degree, h)."""
import pickle, sys
import networkx as nx
from decimal import Decimal as D, getcontext
RUNS = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "perm")); sys.path.insert(0, RUNS)
from detexh import det_bip
getcontext().prec = 40
mu = D(24) ** (D(1) / D(14)); th = D(22) / D(25); th0 = D(108) ** (D(-1) / D(42)); cs = mu ** 2 / (3 * th ** 4)
def psi(d): return th ** (3 - d) if d <= 3 else th0 ** (3 - d)
E = [nx.convert_node_labels_to_integers(X) for X in pickle.load(open(RUNS + "/E_det.pkl", "rb"))]
print(f"mu={float(mu):.6f} th={float(th)} th0={float(th0):.6f} c*={float(cs):.6f} mu*th={float(mu*th):.6f}")
for i, X in enumerate(E):
    col = nx.bipartite.color(X); s0 = sum(1 for v in X if col[v] == 0); s1 = X.number_of_nodes() - s0
    P = mu ** X.number_of_nodes()
    for _, d in X.degree(): P *= psi(d)
    h = D(det_bip(X)) / P
    ds = sorted(d for _, d in X.degree())
    d2 = [sum(1 for v in X if col[v] == c and X.degree(v) == 2) for c in (0, 1)]
    d3p = [sum(1 for v in X if col[v] == c and X.degree(v) >= 3) for c in (0, 1)]
    c4 = any(len(set(X[a]) & set(X[b])) > 1 for u in X for a in X[u] for b in X[u] if a != b)
    print(f"#{i:2d} |V|={X.number_of_nodes():2d} sides=({s0},{s1}) maxdeg={max(ds)} mindeg={min(ds)} |det|={det_bip(X)} h={float(h):.5f} h/c*={float(h/cs):.5f} "
          f"deg2 per side={d2} deg>=3 per side={d3p} C4={c4} degs={ds}")
