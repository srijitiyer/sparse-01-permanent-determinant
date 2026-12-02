"""Own adversarial search for violations of Theorem B: h(H)/bound > 1 with H not isomorphic to a member of E.
Families: (A) random C4-free cores of degree 3-5 with inserted threads of length 1-3 (incl. the tight L=1 (3,3)
gadget with low neighbours on one side and degree-4 neighbours on the other); (B) clusters of members of E joined
through hub vertices; (C) simulated annealing from A/B seeds.  16-30 vertices, max degree <= 6, exact pm."""
import itertools, random, sys, time, pickle, math
import networkx as nx
sys.path.insert(0, "..")
from bplib import pm
from pairjoin import exceptional, ratio, c4free, inE, E

rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
BUDGET = float(sys.argv[2]) if len(sys.argv) > 2 else 420
t0 = time.time()
best = (0.0, None, None); found = []; tested = 0


def can_add(G, a, b, maxd=6):
    if a == b or G.has_edge(a, b): return False
    if G.degree(a) >= maxd or G.degree(b) >= maxd: return False
    # bipartite & C4: a and b must not be at even distance, and no path of length 3 between them
    if nx.has_path(G, a, b):
        d = nx.shortest_path_length(G, a, b)
        if d % 2 == 0 or d == 3: return False
    return True


def evaluate(H, tag):
    global best, tested
    if H.number_of_nodes() < 4 or H.number_of_nodes() > 30 or H.number_of_nodes() % 2: return None
    if not nx.is_connected(H) or not nx.is_bipartite(H): return None
    A, B = nx.bipartite.sets(H)
    if len(A) != len(B): return None
    degs = [d for _, d in H.degree()]
    if max(degs) > 6: return None
    p = pm(H); tested += 1
    if p == 0: return 0.0
    v = ratio(p, H.number_of_nodes(), degs)
    if v > 0.9 and inE(H): return v
    if v > best[0]: best = (v, tag, H.copy())
    if exceptional(p, H.number_of_nodes(), degs) and not inE(H):
        found.append((tag, H.number_of_nodes(), p, sorted(degs), list(H.edges())))
        print("!!! VIOLATION", tag, H.number_of_nodes(), p, sorted(degs), flush=True)
    return v


def random_core(n, dmin=3, dmax=5, tries=4000):
    A = list(range(n)); B = list(range(n, 2 * n)); G = nx.Graph(); G.add_nodes_from(A + B)
    for _ in range(tries):
        a, b = rng.choice(A), rng.choice(B)
        if G.degree(a) < rng.randint(dmin, dmax) and G.degree(b) < rng.randint(dmin, dmax) and can_add(G, a, b, dmax):
            G.add_edge(a, b)
    return G


def add_thread(G, L, x, y):
    """path of L new vertices between x and y (needs parity: L odd -> same class, L even -> different)"""
    H = G.copy(); nxt = max(H) + 1; P = list(range(nxt, nxt + L))
    H.add_edges_from([(x, P[0])] + list(zip(P, P[1:])) + [(P[-1], y)])
    return H if (nx.is_bipartite(H) and c4free(H)) else None


def family_A():
    n = rng.randint(6, 12)
    G = random_core(n, 3, rng.choice([4, 5]))
    G.remove_nodes_from([v for v in list(G) if G.degree(v) == 0])
    if G.number_of_nodes() < 6 or not nx.is_connected(G): return
    col = nx.bipartite.color(G)
    for _ in range(rng.randint(1, 3)):
        L = rng.choice([1, 1, 2, 2, 3])
        vs = list(G)
        x, y = rng.sample(vs, 2)
        if (col.get(x) == col.get(y)) != (L % 2 == 1): continue
        H = add_thread(G, L, x, y)
        if H is not None and H.number_of_nodes() <= 30: G = H; col = nx.bipartite.color(G)
    # balance: drop to equal classes by removing random low vertices
    evaluate(G, "A")
    return G


def tight_gadget():
    """L=1 thread p0-p1-q, p0 ~ two degree-3 vertices, q ~ two degree-4 vertices, embedded in a random core."""
    n = rng.randint(7, 13)
    G = random_core(n, 3, 4)
    G.remove_nodes_from([v for v in list(G) if G.degree(v) == 0])
    if G.number_of_nodes() < 8 or not nx.is_connected(G): return
    col = nx.bipartite.color(G)
    lows = [v for v in G if G.degree(v) == 2]; highs = [v for v in G if G.degree(v) == 3]
    for _ in range(30):
        if len(lows) < 2 or len(highs) < 2: return
        u1, u2 = rng.sample(lows, 2); w1, w2 = rng.sample(highs, 2)
        if len({col[u1], col[u2], col[w1], col[w2]}) != 1: continue
        H = G.copy(); nxt = max(H) + 1; p0, p1, q = nxt, nxt + 1, nxt + 2
        H.add_edges_from([(p0, u1), (p0, u2), (p0, p1), (p1, q), (q, w1), (q, w2)])
        if nx.is_bipartite(H) and c4free(H):
            evaluate(H, "tight")
            return H


def family_B():
    pool = [X for X in E if X.number_of_nodes() <= 8]
    parts = [rng.choice(pool) for _ in range(rng.randint(2, 4))]
    G = nx.Graph()
    for X in parts: G = nx.disjoint_union(G, X)
    if G.number_of_nodes() > 26: return
    for h in range(rng.randint(1, 3)):
        hub = max(G) + 1; G.add_node(hub)
        targets = rng.sample([v for v in G if v != hub and G.degree(v) <= 3], min(rng.randint(2, 5), G.number_of_nodes() - 1))
        for t in targets:
            if can_add(G, hub, t): G.add_edge(hub, t)
    if not nx.is_connected(G):
        comps = list(nx.connected_components(G))
        for c1, c2 in zip(comps, comps[1:]):
            for _ in range(20):
                a, b = rng.choice(list(c1)), rng.choice(list(c2))
                if can_add(G, a, b): G.add_edge(a, b); break
    evaluate(G, "B")
    return G


def anneal(G, steps=150):
    cur = evaluate(G, "C") or 0.0
    for s in range(steps):
        if time.time() - t0 > BUDGET: return
        H = G.copy(); mv = rng.random(); vs = list(H)
        if mv < 0.3:
            a, b = rng.sample(vs, 2)
            if not can_add(H, a, b): continue
            H.add_edge(a, b)
        elif mv < 0.55 and H.number_of_edges() > 0:
            H.remove_edge(*rng.choice(list(H.edges())))
        elif mv < 0.75 and H.number_of_nodes() <= 28:
            a, b = rng.choice(list(H.edges())); H.remove_edge(a, b)
            nxt = max(H) + 1; H.add_edges_from([(a, nxt), (nxt, nxt + 1), (nxt + 1, b)])
            if not c4free(H): continue
        elif mv < 0.9 and H.number_of_nodes() <= 28:
            nxt = max(H) + 1
            col = nx.bipartite.color(H) if nx.is_connected(H) else None
            if col is None: continue
            c = rng.choice([0, 1]); cand = [v for v in H if col[v] == c and H.degree(v) < 6]
            if len(cand) < 2: continue
            S = rng.sample(cand, min(len(cand), rng.choice([2, 2, 3])))
            H.add_node(nxt); H.add_edges_from((nxt, v) for v in S)
            if not c4free(H): continue
            # keep balance: add a leaf partner via a degree-2 path
            u = rng.choice([v for v in H if col.get(v, 1 - c) != c and v != nxt] or [None])
            if u is None: continue
        else:
            deg2 = [v for v in H if H.degree(v) == 2]
            if not deg2: continue
            v = rng.choice(deg2); H.remove_node(v)
        if not nx.is_connected(H): continue
        val = evaluate(H, "C")
        if val is None: continue
        if val >= cur or rng.random() < math.exp((val - cur) * 30):
            G, cur = H, val


while time.time() - t0 < BUDGET:
    r = rng.random()
    if r < 0.35: G = tight_gadget()
    elif r < 0.6: G = family_A()
    else: G = family_B()
    if G is not None and nx.is_connected(G) and rng.random() < 0.5:
        anneal(G)
print(f"tested {tested} graphs in {time.time()-t0:.0f}s; best non-member h/bound = {best[0]:.5f} ({best[1]}, "
      f"{best[2].number_of_nodes() if best[2] is not None else None} vertices, degrees {sorted(d for _, d in best[2].degree()) if best[2] is not None else None}); violations: {len(found)}")
if best[2] is not None:
    pickle.dump((best, found), open(f"hunt_{sys.argv[1] if len(sys.argv) > 1 else 0}.pkl", "wb"))
