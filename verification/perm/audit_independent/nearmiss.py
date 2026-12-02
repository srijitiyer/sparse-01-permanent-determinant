"""Local search around the 0.99315 near-miss (P6 gadget hung on the 10-vertex member M10) and around members of E:
balanced moves (add a pair of vertices, subdivide an edge by two vertices, add/remove an edge, delete a degree-2 pair),
<= 30 vertices, C4-free; report best non-member h/bound and any violation."""
import itertools, random, sys, time, math, collections
import networkx as nx
sys.path.insert(0, "..")
from bplib import pm
from pairjoin import exceptional, ratio, c4free, inE, E

rng = random.Random(int(sys.argv[1])); BUDGET = float(sys.argv[2]); t0 = time.time()


def okH(H):
    return (H.number_of_nodes() <= 30 and nx.is_connected(H) and nx.is_bipartite(H)
            and max(d for _, d in H.degree()) <= 6 and c4free(H))


def val(H):
    degs = [d for _, d in H.degree()]; p = pm(H)
    return p, (ratio(p, H.number_of_nodes(), degs) if p else 0.0), degs


def seeds():
    Y = nx.convert_node_labels_to_integers(E[11]); N = Y.number_of_nodes()
    col = nx.bipartite.color(Y); dist = dict(nx.all_pairs_shortest_path_length(Y)); out = []
    for c in (0, 1):
        cand = [v for v in Y if col[v] == c]
        for T in [S for k in (1, 2) for S in itertools.combinations(cand, k) if all(dist[a][b] != 2 for a, b in itertools.combinations(S, 2))]:
            for q in [v for v in Y if col[v] == 1 - c]:
                H = Y.copy(); w, p0 = N, N + 1; nxt = N + 2
                H.add_edges_from([(w, t) for t in T] + [(w, p0)])
                for L in (2, 2):
                    P = list(range(nxt, nxt + L)); nxt += L
                    H.add_edges_from([(p0, P[0])] + list(zip(P, P[1:])) + [(P[-1], q)])
                if okH(H): out.append(H)
    out.sort(key=lambda H: -val(H)[1])
    return out[:5] + [nx.convert_node_labels_to_integers(X) for X in E if X.number_of_nodes() >= 6]


def move(G):
    H = G.copy(); r = rng.random(); col = nx.bipartite.color(H); vs = list(H); nxt = max(H) + 1
    if r < 0.25:                       # add edge
        a, b = rng.sample(vs, 2)
        if col[a] == col[b] or H.has_edge(a, b): return None
        H.add_edge(a, b)
    elif r < 0.4:                      # remove edge
        H.remove_edge(*rng.choice(list(H.edges())))
    elif r < 0.6:                      # subdivide an edge twice (keeps balance)
        a, b = rng.choice(list(H.edges())); H.remove_edge(a, b); H.add_edges_from([(a, nxt), (nxt, nxt + 1), (nxt + 1, b)])
    elif r < 0.85:                     # add adjacent pair x ~ y, x to 1-2 class-c vertices, y to 1-2 class-(1-c)
        x, y = nxt, nxt + 1; H.add_edge(x, y)
        A = [v for v in vs if col[v] == 0]; B = [v for v in vs if col[v] == 1]
        for v in rng.sample(A, min(len(A), rng.choice([1, 2]))): H.add_edge(x, v)
        for v in rng.sample(B, min(len(B), rng.choice([1, 2, 3]))): H.add_edge(y, v)
    else:                              # delete an adjacent pair of degree-2 vertices
        cand = [(a, b) for a, b in H.edges() if H.degree(a) == 2 and H.degree(b) == 2]
        if not cand: return None
        H.remove_nodes_from(rng.choice(cand))
    return H if okH(H) else None


best = (0.0, None); viol = []; tested = 0
pool = seeds()
print("seed values:", [round(val(H)[1], 5) for H in pool[:5]], flush=True)
while time.time() - t0 < BUDGET:
    G = rng.choice(pool); p, cur, _ = val(G)
    for step in range(120):
        if time.time() - t0 > BUDGET: break
        H = move(G)
        if H is None: continue
        p, v, degs = val(H); tested += 1
        if v > 0.95 and inE(H): continue
        if v > best[0]: best = (v, H.copy())
        if exceptional(p, H.number_of_nodes(), degs) and not inE(H):
            viol.append((H.number_of_nodes(), p, sorted(degs), list(H.edges()))); print("!!! VIOLATION", viol[-1], flush=True)
        if v >= cur or rng.random() < math.exp((v - cur) * 40):
            G, cur = H, v
print(f"tested {tested}; best non-member h/bound {best[0]:.5f} on {best[1].number_of_nodes()} vertices, degrees "
      f"{sorted(collections.Counter(d for _, d in best[1].degree()).items())}; violations {len(viol)}")
