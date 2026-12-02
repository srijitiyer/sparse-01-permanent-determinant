"""Refined check of the split where the removed end e (degree ae) of an odd thread leaves a component Z that contains
the far end f; Z is an exceptional graph, with exact degrees.  The other component Y gets ae-1-m >= 2 edges of e
(worst case: high-degree neighbours, bound 1).  Configurations preempted by the parallel-thread rule (f and some
attachment vertex joined by two threads of degree-2 vertices inside Z) are reported separately."""
import itertools, pickle
import networkx as nx
from bplib import pm
from decimal import Decimal as D, getcontext
getcontext().prec = 40
mu = D(24) ** (D(1) / D(14)); th = D(22) / D(25); th0 = D(108) ** (D(-1) / D(42)); cs = mu ** 2 / (3 * th ** 4)
def psi(d): return th ** (3 - d) if d <= 3 else th0 ** (3 - d)
def r(d): return th if d <= 3 else th0
def hv(X):
    n = X.number_of_nodes() // 2; P = mu ** (2 * n)
    for _, d in X.degree(): P *= psi(d)
    return D(pm(X)) / P
def has_parallel(H):
    """two maximal threads (paths of degree-2 vertices) with the same pair of end vertices"""
    ends = {}
    deg = dict(H.degree()); seen = set()
    for v in H:
        if deg[v] != 2 or v in seen: continue
        path = [v]; seen.add(v); stack_ends = []
        for nb in H[v]:
            prev, cur = v, nb
            while deg[cur] == 2 and cur not in seen:
                seen.add(cur); path.append(cur); nxt = [w for w in H[cur] if w != prev][0]; prev, cur = cur, nxt
            stack_ends.append(cur)
        key = tuple(sorted(stack_ends))
        if key[0] == key[1]: continue
        ends[key] = ends.get(key, 0) + 1
    return any(c >= 2 for c in ends.values())
E = pickle.load(open("E_general.pkl", "rb"))
worst = D(0); fails = []
for Z in E:
    Z = nx.convert_node_labels_to_integers(Z); hZ = hv(Z); col = nx.bipartite.color(Z)
    dist = dict(nx.all_pairs_shortest_path_length(Z)); N = Z.number_of_nodes()
    for f in Z:
        af = Z.degree(f) + 1
        if af < 3 or af > 6: continue
        for ae in (3, 4, 5, 6):
            for m in range(1, ae - 2):
                cand = [v for v in Z if col[v] != col[f] and v not in Z[f] and Z.degree(v) <= 5]
                for S in itertools.combinations(cand, m):
                    if any(dist[a][b] == 2 for a, b in itertools.combinations(S, 2)): continue
                    for L in (1, 3, 5):
                        # build H-local: Z + e + thread x1..xL from e to f
                        H = Z.copy(); e = N; xs = [N + 1 + i for i in range(L)]
                        H.add_edges_from([(e, s) for s in S] + [(e, xs[0])] + [(xs[i], xs[i + 1]) for i in range(L - 1)] + [(xs[-1], f)])
                        # C4 check
                        bad = any(len(set(H[a]) & set(H[b])) > 1 for u in H for a, b in itertools.combinations(list(H[u]), 2))
                        if bad: continue
                        dH = {v: H.degree(v) for v in Z}
                        nY = ae - 1 - m
                        # child 0: remove thread interior and f
                        f0 = mu ** (-(L + 1)) * th ** (-L) / psi(af) * r(ae)
                        aff0 = [ae]
                        for w in Z[f]: f0 *= r(dH[w]); aff0.append(dH[w])
                        b0 = cs if any(d <= 3 for d in aff0) else D(1)
                        # child 1: remove thread interior and e: components Z (exact) and Y (bound 1, e's Y-neighbours high)
                        f1 = mu ** (-(L + 1)) * th ** (-L) / psi(ae) * r(af)
                        for s in S: f1 *= r(dH[s])
                        for _ in range(nY): f1 *= th0
                        val = (f0 * b0 + f1 * hZ) / cs
                        if val > worst: worst = val
                        if val > 1: fails.append((Z.number_of_nodes(), float(hZ), af, ae, m, L, float(val), has_parallel(H)))
print("worst far-end split factor:", float(worst))
print("failing configurations (|Z|, h(Z), deg f, deg e, m, L, factor, preempted by parallel-thread rule):")
for x in sorted(set(fails)): print("  ", x)
print("all failures preempted:", all(x[-1] for x in fails))
