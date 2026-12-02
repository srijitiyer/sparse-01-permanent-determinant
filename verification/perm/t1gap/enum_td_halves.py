from rules import *
def halves():
    """(Y index, w, C vertex set, M vertex set, w_outer) : member Y with cut vertex w, C = component of Y-w holding
    the outer vertex wo (same side as w, attached to u in H), M = the other component."""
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
                    # vertices of C other than wo get no edge in H outside Y: need degree >= 2 already
                    if any(Y.degree(v) < 2 for v in Cset if v != wo): continue
                    out.append((i, w, frozenset(Cset), frozenset(Mset), wo))
    return out

