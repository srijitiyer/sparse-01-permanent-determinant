"""Det frame families after the filter 'H has a 4-cycle and no containment' (R-subset first).
rc   : thread L = 1, child H - x - p0 = X (member): p0 ~ S (rows of X, |S| >= 2) and x; x ~ f (one column of X).
p2   : thread L = 2, child X2 = H - P - p0 - q = X connected member: p0 ~ S0 (rows), q ~ S1 (cols), P = p0-x1-x2-q.
For each frame: 4-cycle? containment? det-exceptional (|det| > c* Psi)?"""
import itertools, pickle, sys
import networkx as nx
import os as _os; _LS = _os.path.dirname(_os.path.abspath(__file__))  # this folder: det/lean_support
sys.path.insert(0, _os.path.join(_LS, "..", "t1gap_det"))
from common_det import det_abs, Psi, cs, E
def has_c4(H):
    for u in H:
        nb = list(H[u])
        for a, b in itertools.combinations(nb, 2):
            if len(set(H[a]) & set(H[b])) >= 2: return True
    return False
def has_cont(H):
    for x in H:
        Nx = set(H[x])
        if len(Nx) < 2: continue
        for y in H:
            if y != x and Nx <= set(H[y]): return True
    return False
def iso_member(H):
    for X in E:
        if X.number_of_nodes() == H.number_of_nodes() and nx.is_isomorphic(H, X): return True
    return False
from decimal import Decimal as D
stats = {}
for zi, X0 in enumerate(E):
    X = nx.convert_node_labels_to_integers(X0); N = X.number_of_nodes(); col = nx.bipartite.color(X)
    c4X = has_c4(X)
    for orient in (0, 1):
        rows = [v for v in X if col[v] == orient]; cols = [v for v in X if col[v] != orient]
        # rc: p0 new column ~ S subset rows (|S|>=2), x new row ~ p0 and f in cols
        for k in range(2, len(rows) + 1):
            for S in itertools.combinations(rows, k):
                for f in cols:
                    H = X.copy(); p0, x = N, N + 1
                    H.add_edges_from([(p0, s) for s in S] + [(x, p0), (x, f)])
                    key = ("rc", "E16" if c4X else "C4free")
                    st = stats.setdefault(key, [0, 0, 0, 0, 0.0])
                    st[0] += 1
                    if not has_c4(H): continue
                    st[1] += 1
                    if has_cont(H): continue
                    st[2] += 1
                    val = D(det_abs(H)) / Psi(H) / cs
                    if val > 1:
                        st[3] += 1
                        if not iso_member(H): st[4] = max(st[4], 99)
                    else: st[4] = max(st[4], float(val))
        # p2: X2 = X connected member; p0 ~ S0 rows, q ~ S1 cols, thread p0 - x1 - x2 - q
        for k0 in range(1, len(rows) + 1):
            for S0 in itertools.combinations(rows, k0):
                for k1 in range(1, len(cols) + 1):
                    for S1 in itertools.combinations(cols, k1):
                        if k0 + 1 < 3 or k1 + 1 < 3: continue
                        H = X.copy(); p0, q, x1, x2 = N, N + 1, N + 2, N + 3
                        H.add_edges_from([(p0, s) for s in S0] + [(q, s) for s in S1] + [(p0, x1), (x1, x2), (x2, q)])
                        key = ("p2", "E16" if c4X else "C4free")
                        st = stats.setdefault(key, [0, 0, 0, 0, 0.0])
                        st[0] += 1
                        if not has_c4(H): continue
                        st[1] += 1
                        if has_cont(H): continue
                        st[2] += 1
                        val = D(det_abs(H)) / Psi(H) / cs
                        if val > 1:
                            st[3] += 1
                            if not iso_member(H): st[4] = max(st[4], 99)
                        else: st[4] = max(st[4], float(val))
for k, v in sorted(stats.items()):
    print(k, "frames", v[0], "with 4-cycle", v[1], "and no containment", v[2], "exceptional", v[3], "worst non-exc ratio/c*", round(v[4], 5))
