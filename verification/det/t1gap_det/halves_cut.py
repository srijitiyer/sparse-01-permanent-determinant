"""half-configurations inside a member Y with a cut vertex w: Y - w = C ⊔ M (two components), C holds w1 (same side as w)
and no vertex of C other than w1 is a leaf of Y."""
import sys; sys.path.insert(0, '.')
from common_det import *
def halves_cut():
    out = []
    for i, Y in enumerate(E):
        col = nx.bipartite.color(Y)
        for w in nx.articulation_points(Y):
            comps = [set(c) for c in nx.connected_components(Y.subgraph(set(Y) - {w}))]
            assert len(comps) == 2
            for a in range(2):
                Cset, Mset = comps[a], comps[1 - a]
                for wo in Cset:
                    if col[wo] != col[w]: continue
                    if any(Y.degree(v) < 2 for v in Cset if v != wo): continue
                    out.append((i, w, frozenset(Cset), frozenset(Mset), wo))
    return out
