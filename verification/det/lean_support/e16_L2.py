"""Frames H = E16 + thread p0 - x1 - x2 - q (L = 2, child H - P = E16), p0, q in E16 on opposite sides;
also L = 4 (child H - P = E16), and L = 1/odd frames with child H - x - p0 = E16 handled in framecount (rc).
Filter: no containment.  Report count and worst |det|/(c* Psi)."""
import itertools, sys
import networkx as nx
from decimal import Decimal as D
import os as _os; _LS = _os.path.dirname(_os.path.abspath(__file__))  # this folder: det/lean_support
sys.path.insert(0, _os.path.join(_LS, "..", "t1gap_det"))
from common_det import det_abs, Psi, cs, E
def has_cont(H):
    for x in H:
        Nx = set(H[x])
        if len(Nx) < 2: continue
        for y in H:
            if y != x and Nx <= set(H[y]): return True
    return False
X = nx.convert_node_labels_to_integers(E[13]); col = nx.bipartite.color(X); N = X.number_of_nodes()
for L in (2, 4):
    cnt = 0; ok = 0; worst = 0.0
    for p0, q in itertools.permutations(X.nodes(), 2):
        if col[p0] == col[q]: continue
        H = X.copy(); P = [N + i for i in range(L)]
        H.add_edges_from([(p0, P[0])] + list(zip(P, P[1:])) + [(P[-1], q)])
        cnt += 1
        if has_cont(H): continue
        ok += 1
        v = float(D(det_abs(H)) / Psi(H) / cs); worst = max(worst, v)
    print(f"E16 + thread L={L}: {cnt} frames (ordered pairs), {ok} without containment, worst |det|/(c* Psi) = {worst:.5f}")
