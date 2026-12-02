"""Class C2 (minimum degree >= 3), 4-cycle rule: a child G - r - c that consists only of members of E_det.
Then G = Z1 (+ Z2) + r + c, where every degree-2 column of each Z_i is adjacent to r and every degree-2 row to c
(minimum degree 3), r has degree 3..6 (it lies on a good 4-cycle), optional further attachments, optional edge r-c.
Every such G has minimum degree >= 3, so it cannot be a member; check |det G| <= Psi(G) (target 1)."""
import itertools, pickle, sys
import networkx as nx
from decimal import Decimal as D
sys.path.insert(0, "../perm")
from detcol import det_any
mu = D(24) ** (D(1) / D(14)); th = D(22) / D(25); th0 = D(108) ** (D(-1) / D(42))
def psi(d): return th ** (3 - d) if d <= 3 else th0 ** (3 - d)
E = [nx.convert_node_labels_to_integers(X) for X in pickle.load(open("E_det.pkl", "rb"))]
E2 = [X for X in E if min(d for _, d in X.degree()) >= 2]
cnt = 0; worst = D(0); arg = None; bad = []
def evaluate(H, tag):
    global cnt, worst, arg
    if min(d for _, d in H.degree()) < 3 or not nx.is_connected(H): return
    cnt += 1
    d = abs(det_any(H)); P = mu ** H.number_of_nodes()
    for v in H: P *= psi(H.degree(v))
    val = D(d) / P
    if val > worst: worst, arg = val, tag
    if val > 1: bad.append((tag, d, float(val)))
def sides(Z, orient):
    col = nx.bipartite.color(Z)
    rows = [v for v in Z if col[v] == orient]; cols = [v for v in Z if col[v] != orient]
    return rows, cols
# one member
for zi, Z in enumerate(E2):
    for orient in (0, 1):
        rows, cols = sides(Z, orient)
        fr = [v for v in cols if Z.degree(v) == 2]; fc = [v for v in rows if Z.degree(v) == 2]
        if len(fr) > 6: continue
        optr = [v for v in cols if Z.degree(v) > 2]; optc = [v for v in rows if Z.degree(v) > 2]
        for kr in range(0, 7 - len(fr)):
            for Sr in itertools.combinations(optr, kr):
                for kc in range(0, len(optc) + 1):
                    for Sc in itertools.combinations(optc, kc):
                        for eps in (0, 1):
                            if not (3 <= len(fr) + kr + eps <= 6): continue
                            H = Z.copy(); r, c = "r", "c"
                            H.add_edges_from([(r, v) for v in fr + list(Sr)] + [(c, v) for v in fc + list(Sc)])
                            if eps: H.add_edge(r, c)
                            evaluate(nx.convert_node_labels_to_integers(H), (zi, orient, kr, kc, eps))
# two members (r needs >= 3 forced edges into each, so exactly 6 and no extras)
for (zi, Z1), (zj, Z2) in itertools.combinations_with_replacement(list(enumerate(E2)), 2):
    for o1 in (0, 1):
        for o2 in (0, 1):
            r1s, c1s = sides(Z1, o1); r2s, c2s = sides(Z2, o2)
            fr = [("a", v) for v in c1s if Z1.degree(v) == 2] + [("b", v) for v in c2s if Z2.degree(v) == 2]
            if len(fr) > 6: continue
            fc = [("a", v) for v in r1s if Z1.degree(v) == 2] + [("b", v) for v in r2s if Z2.degree(v) == 2]
            optc = [("a", v) for v in r1s if Z1.degree(v) > 2] + [("b", v) for v in r2s if Z2.degree(v) > 2]
            optr = [("a", v) for v in c1s if Z1.degree(v) > 2] + [("b", v) for v in c2s if Z2.degree(v) > 2]
            for kr in range(0, 7 - len(fr)):
                for Sr in itertools.combinations(optr, kr):
                    for kc in range(0, min(len(optc), 6) + 1):
                        for Sc in itertools.combinations(optc, kc):
                            for eps in (0, 1):
                                if not (3 <= len(fr) + kr + eps <= 6): continue
                                H = nx.Graph()
                                H.add_edges_from((("a", u), ("a", v)) for u, v in Z1.edges())
                                H.add_edges_from((("b", u), ("b", v)) for u, v in Z2.edges())
                                H.add_edges_from([("r", v) for v in fr + list(Sr)] + [("c", v) for v in fc + list(Sc)])
                                if eps: H.add_edge("r", "c")
                                evaluate(nx.convert_node_labels_to_integers(H), (zi, zj, o1, o2, kr, kc, eps))
print(f"C2 graphs made of members + r + c: {cnt}; worst |det|/Psi = {float(worst):.5f} at {arg}; violations: {bad[:5]} ({len(bad)})")
