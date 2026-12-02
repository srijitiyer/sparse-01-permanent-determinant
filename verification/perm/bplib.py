"""Basic tools for C4-free bipartite graphs (girth >= 6 bipartite) and perfect matchings."""
import itertools, collections, math
import networkx as nx
MU = 24 ** (1 / 14)                 # 24^(1/14): Heawood rate per vertex
TH0 = (2 / MU ** 6) ** (1 / 6)      # C6-tight deficiency factor
def pm(G):
    """number of perfect matchings of a bipartite graph (dict-DP over one colour class)"""
    if G.number_of_nodes() % 2: return 0
    tot = 1
    for comp in nx.connected_components(G):
        H = G.subgraph(comp)
        if len(comp) == 1: return 0
        A, B = nx.bipartite.sets(H)
        if len(A) != len(B): return 0
        Bl = {b: i for i, b in enumerate(B)}
        # order A by BFS to keep frontier small
        order = [v for v in nx.bfs_tree(H, next(iter(A))) if v in A]
        dp = {0: 1}
        for a in order:
            nb = [Bl[b] for b in H[a]]; nd = collections.defaultdict(int)
            for m, c in dp.items():
                for j in nb:
                    if not (m >> j) & 1: nd[m | (1 << j)] += c
            dp = nd
            if not dp: return 0
        tot *= sum(dp.values())
    return tot
def stats(G):
    n2 = G.number_of_nodes(); e = G.number_of_edges()
    D = sum(3 - d for _, d in G.degree())
    return n2 // 2, e, D
def grow_subcubic(maxv, keep=None, verbose=True):
    """all connected subcubic bipartite C4-free graphs up to maxv vertices, by vertex addition with iso rejection.
    yields (order, list_of_graphs)."""
    cur = [nx.empty_graph(1)]
    yield 1, cur
    for m in range(1, maxv):
        buckets = collections.defaultdict(list)
        for G in cur:
            col = nx.bipartite.color(G) if G.number_of_nodes() > 1 else {0: 0}
            dist = dict(nx.all_pairs_shortest_path_length(G))
            for c in (0, 1):
                avail = [u for u in G if G.degree(u) < 3 and col[u] == c]
                for r in (1, 2, 3):
                    for S in itertools.combinations(avail, r):
                        if any(dist[a][b] == 2 for a, b in itertools.combinations(S, 2)): continue
                        H = G.copy(); H.add_node(m); H.add_edges_from((m, u) for u in S)
                        key = nx.weisfeiler_lehman_graph_hash(H, iterations=4)
                        if any(nx.is_isomorphic(H, X) for X in buckets[key]): continue
                        buckets[key].append(H)
        cur = [G for l in buckets.values() for G in l]
        yield m + 1, cur
