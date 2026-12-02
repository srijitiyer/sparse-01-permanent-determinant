"""Brute-force checks of the reduction identities on random small C4-free bipartite graphs.
Own perfect-matching counter (recursive), independent of bplib."""
import itertools, random, sys
import networkx as nx
from functools import lru_cache


def pm_bf(G):
    nodes = list(G.nodes())
    if len(nodes) % 2: return 0
    adj = {v: set(G[v]) for v in nodes}

    @lru_cache(maxsize=None)
    def rec(rem):
        if not rem: return 1
        rem_set = set(rem)
        v = min(rem, key=lambda x: len(adj[x] & rem_set))
        tot = 0
        for w in adj[v] & rem_set:
            tot += rec(tuple(sorted(rem_set - {v, w})))
        return tot
    return rec(tuple(sorted(nodes)))


def sub(G, rem):
    H = G.copy(); H.remove_nodes_from(rem); return H


def c4free(G):
    for u in G:
        for a, b in itertools.combinations(list(G[u]), 2):
            if len(set(G[a]) & set(G[b])) > 1: return False
    return True


def rand_graph(rng, n, m):
    A = list(range(n)); B = list(range(n, 2 * n))
    G = nx.Graph(); G.add_nodes_from(A + B)
    pairs = [(a, b) for a in A for b in B]; rng.shuffle(pairs)
    for a, b in pairs:
        if G.number_of_edges() >= m: break
        G.add_edge(a, b)
        if not c4free(G): G.remove_edge(a, b)
    return G


def maximal_threads(G):
    deg = dict(G.degree()); seen = set(); out = []
    for v in G:
        if deg[v] != 2 or v in seen: continue
        comp = [v]; seen.add(v); ends = []
        for nb in G[v]:
            prev, cur = v, nb; side = []
            while deg[cur] == 2 and cur not in seen:
                seen.add(cur); side.append(cur)
                nxt = [w for w in G[cur] if w != prev][0]; prev, cur = cur, nxt
            ends.append((cur, side))
        (e1, s1), (e2, s2) = ends
        path = list(reversed(s1)) + [v] + s2
        out.append((e1, path, e2))
    return out


def check(G, stats):
    deg = dict(G.degree())
    p = pm_bf(G)
    # thread identities (P7), loops (P5), parallel (P6)
    ths = maximal_threads(G)
    byends = {}
    for (x, P, y) in ths:
        if deg.get(x, 0) == 2: continue   # pure cycle component
        if x == y:
            # loop thread: pm = 2 pm(G - x - P) when |P| odd
            if len(P) % 2 == 1:
                stats["loop"] += 1
                assert p == 2 * pm_bf(sub(G, P + [x])), ("loop", x, P)
            continue
        key = tuple(sorted((x, y))); byends.setdefault(key, []).append((x, P, y))
        L = len(P)
        if L % 2:
            v = pm_bf(sub(G, P + [x])) + pm_bf(sub(G, P + [y]))
        else:
            v = pm_bf(sub(G, P)) + pm_bf(sub(G, P + [x, y]))
        stats["thread"] += 1
        assert v == p, ("thread", x, P, y)
    for key, lst in byends.items():
        if len(lst) < 2: continue
        k = len(lst); x, y = key
        ints = [v for (_, P, _) in lst for v in P]
        if len(lst[0][1]) % 2 == 0:
            X0 = sub(G, ints); X1 = sub(X0, [x, y])
            assert p == pm_bf(X0) + k * pm_bf(X1), ("parallel even", key)
        else:
            if k == 2:
                assert p == 2 * pm_bf(sub(G, ints + [x, y])), ("parallel odd", key)
            else:
                assert p == 0
        stats["parallel"] += 1
    # bridges (P3)
    for (s, t) in nx.bridges(G):
        H = G.copy(); H.remove_edge(s, t)
        S = nx.node_connected_component(H, s); T = nx.node_connected_component(H, t)
        GS, GT = G.subgraph(S).copy(), G.subgraph(T).copy()
        rest = pm_bf(sub(G, list(S) + list(T)))
        v = (pm_bf(GS) * pm_bf(GT) + pm_bf(sub(GS, [s])) * pm_bf(sub(GT, [t]))) * rest
        assert v == p, ("bridge", s, t)
        stats["bridge"] += 1
    # vertex expansion and edge averaging
    for u in list(G)[:3]:
        if deg[u] >= 2:
            assert p == sum(pm_bf(sub(G, [u, w])) for w in G[u])
            v = sum(pm_bf(nx.restricted_view(G, [], [(u, w)]).copy()) for w in G[u])
            assert v == (deg[u] - 1) * p, ("edge averaging", u)
            stats["expansion"] += 1
    # small edge cuts: pm = sum_U pm(Z - V_Z(U)) pm(R - V_R(U))
    comps = list(nx.connected_components(G))
    if len(comps) == 1 and G.number_of_nodes() <= 16:
        for k in (2, 3):
            for cut in itertools.combinations(G.edges(), k):
                H = G.copy(); H.remove_edges_from(cut)
                cc = list(nx.connected_components(H))
                if len(cc) != 2: continue
                Z, R = cc
                tot = 0
                for r in range(0, k + 1):
                    for U in itertools.combinations(cut, r):
                        ends = [v for e in U for v in e]
                        if len(set(ends)) < len(ends): continue
                        zr = [v for v in ends if v in Z]; rr = [v for v in ends if v in R]
                        tot += pm_bf(sub(H.subgraph(Z).copy(), zr)) * pm_bf(sub(H.subgraph(R).copy(), rr))
                assert tot == p, ("cut", cut)
                stats["cut"] += 1
                if stats["cut"] > 4000: return


if __name__ == "__main__":
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    stats = {k: 0 for k in ("thread", "loop", "parallel", "bridge", "expansion", "cut")}
    for it in range(400):
        n = rng.randint(3, 8); m = rng.randint(n, 2 * n + 2)
        G = rand_graph(rng, n, m)
        G.remove_nodes_from([v for v in list(G) if G.degree(v) == 0])
        if G.number_of_nodes() == 0: continue
        check(G, stats)
    # targeted: graphs with loops and parallel threads
    for it in range(200):
        n = rng.randint(3, 6)
        G = rand_graph(rng, n, rng.randint(n, 2 * n))
        G.remove_nodes_from([v for v in list(G) if G.degree(v) == 0])
        if G.number_of_nodes() < 2: continue
        H = G.copy(); nxt = max(H) + 1
        u, v = rng.sample(list(H), 2)
        col = nx.bipartite.color(H) if nx.is_connected(H) else None
        Lp = rng.choice([5, 7])       # loop at u with Lp interior vertices
        P = list(range(nxt, nxt + Lp)); nxt += Lp
        H.add_edges_from([(u, P[0])] + list(zip(P, P[1:])) + [(P[-1], u)])
        for _ in range(2):           # two parallel threads u..v of equal parity
            L = rng.choice([2, 4]) if (col and col.get(u) != col.get(v)) else rng.choice([3, 5])
            P = list(range(nxt, nxt + L)); nxt += L
            H.add_edges_from([(u, P[0])] + list(zip(P, P[1:])) + [(P[-1], v)])
        if not nx.is_bipartite(H) or not c4free(H): continue
        check(H, stats)
    print("identity checks passed:", stats)
