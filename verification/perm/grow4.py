"""Connected C4-free bipartite graphs with max degree <= 4 up to maxv vertices (vertex addition + iso rejection).
For even orders, record those with at least one degree-4 vertex: (n, degrees, pm, edges)."""
import sys, itertools, collections, time, pickle
import networkx as nx
from bplib import pm
def grow(maxv, Dmax=4):
    cur = [nx.empty_graph(1)]
    for m in range(1, maxv):
        buckets = collections.defaultdict(list)
        for G in cur:
            col = nx.bipartite.color(G) if G.number_of_nodes() > 1 else {0: 0}
            dist = dict(nx.all_pairs_shortest_path_length(G))
            for c in (0, 1):
                avail = [u for u in G if G.degree(u) < Dmax and col[u] == c]
                for r in range(1, Dmax + 1):
                    for S in itertools.combinations(avail, r):
                        if any(dist[a][b] == 2 for a, b in itertools.combinations(S, 2)): continue
                        H = G.copy(); H.add_node(m); H.add_edges_from((m, u) for u in S)
                        key = nx.weisfeiler_lehman_graph_hash(H, iterations=4)
                        if any(nx.is_isomorphic(H, X) for X in buckets[key]): continue
                        buckets[key].append(H)
        cur = [G for l in buckets.values() for G in l]
        yield m + 1, cur
if __name__ == "__main__":
    t0 = time.time(); out = {}
    for v, gs in grow(int(sys.argv[1])):
        if v % 2 == 0:
            rec = []
            for G in gs:
                degs = [d for _, d in G.degree()]
                if max(degs) < 4: continue
                p = pm(G)
                if p: rec.append((v // 2, tuple(sorted(degs)), p, sorted(G.edges())))
            out[v] = rec
            pickle.dump(out, open("deg4_graphs.pkl", "wb"))
        print(f"v={v}: {len(gs)} graphs ({time.time()-t0:.0f}s)", flush=True)
