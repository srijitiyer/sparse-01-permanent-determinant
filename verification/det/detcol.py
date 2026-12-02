"""|det| of the biadjacency matrix of a (possibly disconnected) bipartite graph, with rows = colour-0 vertices."""
import networkx as nx
from detexh import det_bip
def det_any(G):
    if G.number_of_nodes() == 0: return 1
    tot = 1
    for C in nx.connected_components(G):
        H = G.subgraph(C).copy()
        if H.number_of_nodes() == 1: return 0
        d = det_bip(H)
        if d == 0: return 0
        tot *= d
    return tot
