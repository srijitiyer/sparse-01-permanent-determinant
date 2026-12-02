"""Adversarial search restricted to minimum degree >= 3 (class C2, bound Psi), max degree <= 6, non-cubic."""
import random, itertools, pickle, sys, math
import networkx as nx
from bplib import pm
from adversary import ratio, c4ok_add
rng = random.Random(int(sys.argv[1])); best = 0; bestG = None; tried = 0
for restart in range(int(sys.argv[2])):
    n = rng.choice(range(9, 15)); A = list(range(n)); B = list(range(n, 2 * n))
    G = nx.Graph(); G.add_nodes_from(A + B)
    pairs = [(a, b) for a in A for b in B]
    for _ in range(30):
        rng.shuffle(pairs)
        for a, b in pairs:
            if c4ok_add(G, a, b) and (G.degree(a) < 3 or G.degree(b) < 3 or rng.random() < 0.15): G.add_edge(a, b)
        if min(d for _, d in G.degree()) >= 3: break
    if min(d for _, d in G.degree()) < 3 or not nx.is_connected(G): continue
    tried += 1; cur = ratio(G)
    for step in range(300):
        H = G.copy()
        if rng.random() < 0.5:
            e = rng.choice(list(H.edges())); H.remove_edge(*e)
        a, b = rng.choice(A), rng.choice(B)
        if H.has_edge(a, b) or not c4ok_add(H, a, b): continue
        H.add_edge(a, b)
        degs = [d for _, d in H.degree()]
        if min(degs) < 3 or max(degs) == 3 and min(degs) == 3: continue
        val = ratio(H)
        if val >= cur or rng.random() < math.exp((val - cur) * 40):
            G, cur = H, val
            if val > best: best, bestG = val, H.copy()
print(f"seed {sys.argv[1]}: {tried} starts; best min-degree-3 non-cubic ratio pm/Psi = {best:.5f}; degrees {sorted(d for _, d in bestG.degree()) if bestG else None}")
