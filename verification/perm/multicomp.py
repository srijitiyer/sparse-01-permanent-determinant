"""Thread children with >= 2 components, one of them exceptional.  Components need >= 2 boundary edges (no bridges).
For every thread configuration and child that can split, find the largest h of an exceptional graph that can be
attached with m boundary edges (2 <= m <= boundary - 2) from the removed ends (p0 in one class, q in the other; each
end's attachment vertices pairwise not at distance 2), and test the bound with that h."""
import itertools, pickle
import networkx as nx
from bplib import pm
from cert1 import mu, th, th0, cs, psi, r, thread_children, LOW, HIGH, D
E = pickle.load(open("E_general.pkl", "rb"))
def hv(X):
    n = X.number_of_nodes() // 2; P = mu ** (2 * n)
    for _, d in X.degree(): P *= psi(d)
    return D(pm(X)) / P
info = []
for Z in E:
    col = nx.bipartite.color(Z); dist = dict(nx.all_pairs_shortest_path_length(Z))
    def maxatt(c):
        cand = [v for v in Z if col[v] == c and Z.degree(v) <= 5]
        best = 0
        for k in range(1, len(cand) + 1):
            if any(all(dist[a][b] != 2 for a, b in itertools.combinations(S, 2)) for S in itertools.combinations(cand, k)): best = k
            else: break
        return best
    info.append((hv(Z), maxatt(0), maxatt(1), Z.number_of_nodes()))
def hmax_attach(m_p0, m_q):
    """largest h of a member admitting m_p0 attachments from one class and m_q from the other"""
    best = D(0)
    for h, a0, a1, nz in info:
        if (a0 >= m_p0 and a1 >= m_q) or (a1 >= m_p0 and a0 >= m_q): best = max(best, h)
    return best
bad = []
for L in range(1, 7):
    for a in range(3, 7):
        for b in range(a, 7):
            for N0 in itertools.product((LOW, HIGH), repeat=a - 1):
                for Nq in itertools.product((LOW, HIGH), repeat=b - 1):
                    ch = thread_children(L, a, b, N0, Nq)
                    for i, (f, bb, _) in enumerate(ch):
                        if L % 2:
                            endA = (a - 1) if i == 0 else (b - 1)     # boundary edges at the removed end
                            # (i) Z gets m >= 4 of that end's edges and not the far end (m <= 3: cut rule P4* applies first)
                            splits = [(m, 0) for m in range(4, endA - 1)]
                            # (ii) Z contains the far end and gets m >= 1 of the removed end's edges (rest needs >= 2)
                            splits += [(m, 'far') for m in range(1, endA - 1)]
                        else:
                            if i == 0: continue
                            splits = [(m0, m1) for m0 in range(0, a) for m1 in range(0, b) if 4 <= m0 + m1 <= (a - 1) + (b - 1) - 2]
                        for (m0, m1) in splits:
                            hz = hmax_attach(m0, 0) if m1 == 'far' else hmax_attach(m0, m1)
                            if hz == 0: continue
                            val = (f * hz + sum(g * bg for j, (g, bg, _) in enumerate(ch) if j != i)) / cs
                            if val > 1: bad.append((L, a, b, N0, Nq, i, (m0, m1), float(hz), float(val)))
print("exceptional members (h, max attachments per class, order):", [(round(float(h), 4), a0, a1, nz) for h, a0, a1, nz in info])
print("multi-component configurations that do not close:", len(bad))
import collections
cc = collections.Counter((x[0], x[1], x[2], x[5], x[6]) for x in bad)
for k, v in sorted(cc.items(), key=str): print("  category", k, v, "max", max(y[-1] for y in bad if (y[0], y[1], y[2], y[5], y[6]) == k), "min h needed", min(y[-2] for y in bad if (y[0], y[1], y[2], y[5], y[6]) == k))
