"""(1) For each member Z: the largest set of same-side vertices pairwise without a common neighbour
(= the most edges one outside vertex can send into Z in a C4-free graph).
(2) For each member with a cut vertex w: the components of Z - w and whether they are members."""
from common import *
for i, G in enumerate(E):
    col = nx.bipartite.color(G)
    best = 0; bestset = None
    for side in (0, 1):
        S = [v for v in G if col[v] == side]
        for k in range(1, len(S) + 1):
            found = None
            for T in itertools.combinations(S, k):
                if all(not (set(G[a]) & set(G[b])) for a, b in itertools.combinations(T, 2)):
                    found = T; break
            if found is None: break
            if k > best: best, bestset = k, found
    line = f"{i:2d} {NAMES[i]:20s} max attachments from one vertex k = {best} {bestset}"
    cut = list(nx.articulation_points(G))
    if cut:
        parts = []
        for w in cut:
            comps = [sorted(c) for c in nx.connected_components(G.subgraph(set(G) - {w}))]
            desc = []
            for c in comps:
                j = member_index(G.subgraph(c)); desc.append(f"{len(c)}v:{NAMES[j] if j is not None else '-'}")
            parts.append(f"w={w}(deg {G.degree(w)}): " + " | ".join(desc))
        line += "\n      cut vertices: " + " ; ".join(parts)
    print(line)
