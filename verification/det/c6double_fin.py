"""Finite case of the absorbed C6 gadget: the outside piece Y - y is a member M of E_det, so G = C6 + o + y + M.
C6 = w-z1-p-q-r-z2-w (sides A = {w,p,r}, B = {z1,q,z2}); o in A with o ~ z1, z2; o1 in B with w ~ o1; o's other
neighbours d_j in B.  Case A: y = o1 (outside M), o1 ~ w and do1-1 vertices of M on side A, all d_j in M (side B).
Case B: y = d_1 (outside M), o ~ d_1 and the other d_j in M, o1 in M (side B), d_1 ~ dd1-1 vertices of M on side A.
Check |det G| <= c* Psi(G) (G has the degree-2 vertices p, q, r), or G in E_det."""
import itertools, pickle, sys
import networkx as nx
from decimal import Decimal as D
sys.path.insert(0, "../perm")
from detcol import det_any
mu = D(24) ** (D(1) / D(14)); th = D(22) / D(25); th0 = D(108) ** (D(-1) / D(42)); cs = mu ** 2 / (3 * th ** 4)
def psi(d): return th ** (3 - d) if d <= 3 else th0 ** (3 - d)
E = [nx.convert_node_labels_to_integers(X) for X in pickle.load(open("E_det.pkl", "rb"))]
def inE(H):
    return any(X.number_of_nodes() == H.number_of_nodes() and nx.is_isomorphic(H, X) for X in E)
worst = D(0); arg = None; cnt = 0; bad = []
base_edges = [("w", "z1"), ("z1", "p"), ("p", "q"), ("q", "r"), ("r", "z2"), ("z2", "w"), ("o", "z1"), ("o", "z2")]
for mi, M in enumerate(E):
    col = nx.bipartite.color(M)
    for orient in (0, 1):
        MA = [v for v in M if col[v] == orient]; MB = [v for v in M if col[v] != orient]   # MA joins side A, MB side B
        for case in ("A", "B"):
            for dx in range(3, 7):
                for dy in range(3, 7):                # degree of y (o1 in case A, d_1 in case B)
                    if case == "A":
                        nd_in = dx - 2; nyM = dy - 1
                        dsets = itertools.combinations(MB, nd_in); 
                    else:
                        nd_in = dx - 3; nyM = dy - 1
                        dsets = itertools.combinations(MB, nd_in)
                    for Dset in dsets:
                        o1opts = [None] if case == "A" else [v for v in MB if v not in Dset]
                        for o1 in o1opts:
                            for Yset in itertools.combinations(MA, nyM):
                                H = nx.Graph(); H.add_edges_from(base_edges)
                                H.add_edges_from((("M", u), ("M", v)) for u, v in M.edges())
                                if case == "A":
                                    H.add_edge("w", "y"); H.add_edges_from(("y", ("M", v)) for v in Yset)
                                    H.add_edges_from(("o", ("M", v)) for v in Dset)
                                else:
                                    H.add_edge("o", "y"); H.add_edges_from(("y", ("M", v)) for v in Yset)
                                    H.add_edges_from(("o", ("M", v)) for v in Dset); H.add_edge("w", ("M", o1))
                                if max(d for _, d in H.degree()) > 7 or not nx.is_connected(H): continue
                                cnt += 1
                                H = nx.convert_node_labels_to_integers(H)
                                d = abs(det_any(H)); P = mu ** H.number_of_nodes()
                                for v in H: P *= psi(H.degree(v))
                                val = D(d) / P / cs
                                if val > worst: worst, arg = val, (mi, orient, case, dx, dy)
                                if val > 1 and not inE(H): bad.append((mi, case, dx, dy, d, float(val)))
print(f"finite absorbed-C6 graphs: {cnt}; worst |det|/(c* Psi) = {float(worst):.5f} at {arg}; violations not in E_det: {bad[:5]} ({len(bad)})")
