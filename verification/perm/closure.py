"""Closure of the exceptional set for Theorem S (subcubic, C4-free bipartite, connected, delta <= 2):
   h(H) = pm(H)/(mu^{2n} theta^D) <= c* = mu^2/(3 theta^4), theta = 22/25, unless H in E.
Generates every parent H in which some reduction (R1 with d_y = 2; thread rules L = 1,2,3,4; bridge rule, even side)
has an exceptional child (or two exceptional pieces), computes h(H) exactly, adds new exceptions, iterates."""
import itertools, collections, pickle, sys, time
import networkx as nx
from bplib import pm
from exact import is_exc, h, CSTAR
def ok(H):
    if any(d > 3 for _, d in H.degree()): return False
    if not nx.is_connected(H) or not nx.is_bipartite(H): return False
    for u in H:
        nb = list(H[u])
        for a, b in itertools.combinations(nb, 2):
            if len(set(H[a]) & set(H[b])) > 1: return False
    return True
def stats(H):
    n2 = H.number_of_nodes(); D = sum(3 - d for _, d in H.degree()); return n2 // 2, D
class Store:
    def __init__(self): self.b = collections.defaultdict(list); self.n = 0
    def add(self, H):
        key = nx.weisfeiler_lehman_graph_hash(H, iterations=4)
        for X in self.b[key]:
            if nx.is_isomorphic(H, X): return False
        self.b[key].append(H); self.n += 1; return True
    def all(self): return [X for l in self.b.values() for X in l]
def fresh(X):
    return nx.convert_node_labels_to_integers(X)
def parents_from(X):
    """all candidate parents H obtained from exceptional X by the frames listed in the docstring"""
    X = fresh(X); N = X.number_of_nodes(); col = nx.bipartite.color(X)
    low = [v for v in X if X.degree(v) <= 2]
    dist = dict(nx.all_pairs_shortest_path_length(X))
    out = []
    def emit(H):
        if ok(H) and min(d for _, d in H.degree()) <= 2: out.append(H)
    # R1, d_y = 2: y ~ a, x leaf on y
    for a in low:
        H = X.copy(); y, x = N, N + 1; H.add_edges_from([(y, a), (x, y)]); emit(H)
    # L = 1: p0 ~ a,b ; p0 ~ p1 ~ p2   (a,b one class, p2 the other)
    for a, b in itertools.combinations(low, 2):
        if col[a] != col[b] or dist[a][b] == 2: continue
        for p2 in low:
            if col[p2] == col[a]: continue
            H = X.copy(); p0, p1 = N, N + 1; H.add_edges_from([(p0, a), (p0, b), (p0, p1), (p1, p2)]); emit(H)
    # L = 2, child1: p0 - p1 - p2 - p3 with p0, p3 in X (different classes)
    for p0, p3 in itertools.permutations(low, 2):
        if col[p0] == col[p3] or p0 > p3: continue
        H = X.copy(); q1, q2 = N, N + 1; H.add_edges_from([(p0, q1), (q1, q2), (q2, p3)]); emit(H)
    # L = 3, child = H - {p0,p1,p2,p3}: p0 ~ a,b in X; p0-p1-p2-p3-p4, p4 in X
    for a, b in itertools.combinations(low, 2):
        if col[a] != col[b] or dist[a][b] == 2: continue
        for p4 in low:
            if col[p4] != col[a]: continue      # p0 opposite to a; p4 same class as p0 => opposite to a ... check below
    for a, b in itertools.combinations(low, 2):
        if col[a] != col[b] or dist[a][b] == 2: continue
        for p4 in low:
            if col[p4] == col[a]: continue
            H = X.copy(); p0, p1, p2, p3 = N, N + 1, N + 2, N + 3
            H.add_edges_from([(p0, a), (p0, b), (p0, p1), (p1, p2), (p2, p3), (p3, p4)]); emit(H)
    # L = 4 with p0 ~ p5 in X (thread closes a hexagon): child1 = H - P_int
    for p0 in low:
        for p5 in X[p0]:
            if X.degree(p5) > 2 or p0 > p5: continue
            H = X.copy(); q = [N + i for i in range(4)]
            H.add_edges_from([(p0, q[0]), (q[0], q[1]), (q[1], q[2]), (q[2], q[3]), (q[3], p5)]); emit(H)
    return out
def child2_parents(Xs):
    """L = 2, child2 = H - {p0,p1,p2,p3} equal to X (one or two components): p0 ~ a,b ; p3 ~ c,d"""
    if len(Xs) == 1: X = fresh(Xs[0])
    else: X = nx.disjoint_union(fresh(Xs[0]), fresh(Xs[1]))
    N = X.number_of_nodes(); out = []
    comps = list(nx.connected_components(X))
    col = {}
    for C in comps:
        col.update(nx.bipartite.color(X.subgraph(C)))
    low = [v for v in X if X.degree(v) <= 2]
    # with two components the colour classes are independent: try both relative orientations
    flips = [()] if len(comps) == 1 else [(), (1,)]
    res = []
    for fl in flips:
        cc = dict(col)
        if fl:
            for v in comps[1]: cc[v] = 1 - cc[v]
        for a, b in itertools.combinations(low, 2):
            if cc[a] != cc[b]: continue
            for c, d in itertools.combinations(low, 2):
                if cc[c] != cc[d] or cc[c] == cc[a]: continue
                H = X.copy(); p0, p1, p2, p3 = N, N + 1, N + 2, N + 3
                H.add_edges_from([(p0, a), (p0, b), (p0, p1), (p1, p2), (p2, p3), (p3, c), (p3, d)])
                if ok(H) and min(dd for _, dd in H.degree()) <= 2: res.append(H)
    return res
def bridge_parents(S, T):
    S = fresh(S); T = fresh(T); H0 = nx.disjoint_union(S, T); ns = S.number_of_nodes(); res = []
    if ns % 2: return res
    for s in [v for v in S if S.degree(v) <= 2]:
        for t in [v for v in T if T.degree(v) <= 2]:
            H = H0.copy(); H.add_edge(s, ns + t)
            if ok(H): res.append(H)
    return res
def main():
    E = pickle.load(open(sys.argv[1], "rb")); store = Store()
    for X in E: store.add(X)
    rnd = 0; t0 = time.time(); checked = Store()
    while True:
        rnd += 1; cur = store.all(); new = []
        cands = []
        for X in cur: cands += parents_from(X)
        for X in cur: cands += child2_parents([X])
        for X, Y in itertools.combinations_with_replacement(cur, 2):
            cands += child2_parents([X, Y]); cands += bridge_parents(X, Y); cands += bridge_parents(Y, X)
        for H in cands:
            if not checked.add(H): continue
            n, D = stats(H); p = pm(H)
            if is_exc(p, n, D) and store.add(H): new.append((H.number_of_nodes(), D, p, round(h(p, n, D), 4)))
        print(f"round {rnd}: {len(cands)} candidates, {checked.n} distinct checked, new exceptions {len(new)}: {sorted(new)} ({time.time()-t0:.0f}s)", flush=True)
        if not new: break
    final = store.all()
    pickle.dump(final, open("E_closed.pkl", "wb"))
    hm = max(h(pm(X), *stats(X)) for X in final)
    print(f"closed: {len(final)} exceptions; orders {sorted(collections.Counter(X.number_of_nodes() for X in final).items())}; h_max = {hm:.5f}; c* = {CSTAR:.5f}")
if __name__ == "__main__": main()
