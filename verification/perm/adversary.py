"""Adversarial search against the general theorem: hill-climb over connected C4-free bipartite graphs (max degree <= 6)
maximising pm/(class bound * Psi); report the best ratio found for graphs NOT isomorphic to an exceptional graph.
Any value > 1 would refute a claim of the proof."""
import random, itertools, pickle, sys, math
import networkx as nx
from bplib import pm
from exactg import exc1, exc2
E = pickle.load(open("E_general.pkl", "rb"))
mu = 24 ** (1 / 14); th = 0.88; th0 = 108 ** (-1 / 42); cs = mu ** 2 / (3 * th ** 4)
def psi(d): return th ** (3 - d) if d <= 3 else th0 ** (3 - d)
def ratio(G):
    if not nx.is_connected(G): return -1
    n2 = G.number_of_nodes(); p = pm(G)
    if p == 0: return 0
    P = mu ** n2
    for _, d in G.degree(): P *= psi(d)
    b = cs if min(d for _, d in G.degree()) <= 2 else 1.0
    return p / (P * b)
def c4ok_add(G, a, b):
    return not (set(G[a]) & set(itertools.chain.from_iterable(G[x] for x in G[b]))) and G.degree(a) < 6 and G.degree(b) < 6
def is_exc(G): return any(nx.is_isomorphic(G, X) for X in E if X.number_of_nodes() == G.number_of_nodes())
rng = random.Random(int(sys.argv[1])); best = 0; bestG = None
for restart in range(int(sys.argv[2])):
    n = rng.choice(range(7, 13)); A = list(range(n)); B = list(range(n, 2 * n))
    G = nx.Graph(); G.add_nodes_from(A + B)
    # random spanning structure: random C4-free bipartite graph
    pairs = [(a, b) for a in A for b in B]; rng.shuffle(pairs)
    for a, b in pairs:
        if G.number_of_edges() >= 3 * n + rng.choice([-4, -2, 0, 2]): break
        if c4ok_add(G, a, b): G.add_edge(a, b)
    cur = ratio(G)
    for step in range(400):
        H = G.copy(); mv = rng.random()
        if mv < 0.4 and H.number_of_edges() > 2 * n:
            H.remove_edge(*rng.choice(list(H.edges())))
        elif mv < 0.8:
            a, b = rng.choice(A), rng.choice(B)
            if H.has_edge(a, b) or not c4ok_add(H, a, b): continue
            H.add_edge(a, b)
        else:
            e = rng.choice(list(H.edges())); H.remove_edge(*e)
            a, b = rng.choice(A), rng.choice(B)
            if H.has_edge(a, b) or not c4ok_add(H, a, b): continue
            H.add_edge(a, b)
        val = ratio(H)
        if val >= cur or rng.random() < math.exp((val - cur) * 40):
            G, cur = H, val
            if val > best and not is_exc(H):
                best, bestG = val, H.copy()
print(f"seed {sys.argv[1]}: best non-exceptional ratio pm/(bound*Psi) = {best:.5f}; degrees {sorted(d for _, d in bestG.degree()) if bestG else None}")
