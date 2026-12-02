"""Random C4-free bipartite graphs with max degree <= 5 and e close to 3n: check pm <= 24^{n/7} when e <= 3n, and
record the strong-form ratio pm / (mu^{2n} theta0^D) and the potential ratio pm/Psi (psi(d)=theta^{3-d}, theta0^{3-d})."""
import random, itertools, sys
import networkx as nx
from bplib import pm, MU, TH0
th = 0.88
def psi(d): return th ** (3 - d) if d <= 3 else TH0 ** (3 - d)
rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
worst_conj = 0; worst_strong = 0; worst_psi_hi = 0; n_tested = 0
for trial in range(4000):
    n = rng.choice(range(8, 19)); Dmax = rng.choice([4, 5])
    A = list(range(n)); B = list(range(n, 2 * n)); G = nx.Graph(); G.add_nodes_from(A + B)
    target = 3 * n + rng.choice([-3, -2, -1, 0, 0, 0, 1, 2])
    pairs = [(a, b) for a in A for b in B]; rng.shuffle(pairs)
    # bias: some vertices allowed high degree
    cap = {v: (Dmax if rng.random() < 0.3 else 3) for v in A + B}
    for a, b in pairs:
        if G.number_of_edges() >= target: break
        if G.degree(a) >= cap[a] or G.degree(b) >= cap[b]: continue
        if set(G[a]) & set(itertools.chain.from_iterable(G[x] for x in G[b])): continue
        G.add_edge(a, b)
    if max(d for _, d in G.degree()) < 4: continue
    p = pm(G)
    if p == 0: continue
    n_tested += 1; e = G.number_of_edges(); Dv = sum(3 - d for _, d in G.degree())
    if e <= 3 * n: worst_conj = max(worst_conj, p / MU ** (2 * n))
    worst_strong = max(worst_strong, p / (MU ** (2 * n) * TH0 ** Dv))
    P = MU ** (2 * n)
    for _, d in G.degree(): P *= psi(d)
    worst_psi_hi = max(worst_psi_hi, p / P)
print(f"tested {n_tested} graphs with a vertex of degree >= 4: max pm/24^(n/7) (e<=3n) = {worst_conj:.4f}; "
      f"max strong-form ratio = {worst_strong:.4f}; max pm/Psi = {worst_psi_hi:.4f}")
