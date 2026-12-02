"""Sanity checks: known cubic girth>=6 bipartite graphs; random subcubic C4-free bipartite graphs (connected, delta<=2)."""
import random, itertools, networkx as nx
from bplib import pm, MU
from exact import is_exc, h, CSTAR
from closure import ok
def gp(n, k):
    G = nx.Graph()
    for i in range(n): G.add_edges_from([(i, (i + 1) % n), (i, n + i), (n + i, n + (i + k) % n)])
    return G
named = {"Heawood": nx.heawood_graph(), "Moebius-Kantor GP(8,3)": gp(8, 3), "Pappus": nx.pappus_graph(),
         "Desargues GP(10,3)": nx.desargues_graph(), "Nauru GP(12,5)": gp(12, 5), "GP(10,3)": gp(10, 3),
         "Tutte-Coxeter": nx.LCF_graph(30, [-13, -9, 7, -7, 9, 13], 5), "F26A": nx.LCF_graph(26, [-7, 7], 13),
         "Foster-like LCF(24,[12,7,-7],8)": nx.LCF_graph(24, [12, 7, -7], 8)}
for name, G in named.items():
    if not (nx.is_bipartite(G) and ok(G)): print(name, "not C4-free bipartite cubic"); continue
    n = G.number_of_nodes() // 2; p = pm(G)
    print(f"{name}: v={2*n}, pm={p}, pm/24^(n/7)={p / MU ** (2 * n):.4f}")
rng = random.Random(7); viol = 0; tested = 0; worst = 0
for trial in range(3000):
    v = rng.choice(range(20, 41, 2)); G = nx.Graph(); G.add_nodes_from(range(v))
    A = list(range(v // 2)); B = list(range(v // 2, v)); rng.shuffle(A); rng.shuffle(B)
    pairs = [(a, b) for a in A for b in B]; rng.shuffle(pairs)
    for a, b in pairs:
        if G.degree(a) >= 3 or G.degree(b) >= 3: continue
        if set(G[a]) & set(itertools.chain.from_iterable(G[x] for x in G[b])): continue   # would create C4
        if rng.random() < 0.97: G.add_edge(a, b)
    if not nx.is_connected(G) or min(d for _, d in G.degree()) > 2 or not ok(G): continue
    n = v // 2; D = sum(3 - d for _, d in G.degree()); p = pm(G); tested += 1
    worst = max(worst, h(p, n, D))
    if is_exc(p, n, D): viol += 1
print(f"random connected subcubic C4-free bipartite, delta<=2: tested {tested}, exceptions {viol}, max h {worst:.4f} (c* = {CSTAR:.4f})")
