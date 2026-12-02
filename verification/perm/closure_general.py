"""Closure of the exceptional sets for the general (any degree) potential.
E1: connected, min degree <= 2, pm > c* Psi.   E2: connected, min degree >= 3, pm > Psi.
Frames (parents H of an exceptional child X) for every rule configuration that does not close automatically:
 R1 (leaf on a degree-2 vertex), thread frames L = 1 (removed end of degree 3..5), L = 2 / L = 4-adjacent (C1 child),
 L = 2 C2 child (ends of degree 3..5, one or two components), two-level T1/T2 grandchildren, bridges and 2-edge cuts
 joining two exceptional graphs, and the C2 rules S1 / S3 / edge-averaging (G = X + v + w or X + edge)."""
import itertools, collections, pickle, sys, time
import networkx as nx
from bplib import pm
from exactg import exc1, exc2, eq1, strong, hval
MAXD = 6
def ok(H):
    if any(d > MAXD for _, d in H.degree()): return False
    if not nx.is_connected(H) or not nx.is_bipartite(H): return False
    for u in H:
        nb = list(H[u])
        for a, b in itertools.combinations(nb, 2):
            if len(set(H[a]) & set(H[b])) > 1: return False
    return True
class Store:
    def __init__(self): self.b = collections.defaultdict(list); self.n = 0
    def add(self, H):
        key = nx.weisfeiler_lehman_graph_hash(H, iterations=4)
        for X in self.b[key]:
            if nx.is_isomorphic(H, X): return False
        self.b[key].append(H); self.n += 1; return True
    def all(self): return [X for l in self.b.values() for X in l]
def fresh(X): return nx.convert_node_labels_to_integers(X)
def colour(X):
    col = {}
    for C in nx.connected_components(X): col.update(nx.bipartite.color(X.subgraph(C)))
    return col
def attach_sets(X, col, c, k, dist, cap):
    """k-subsets of class-c vertices of X with degree < cap, pairwise not at distance 2"""
    cand = [v for v in X if col[v] == c and X.degree(v) < cap]
    for S in itertools.combinations(cand, k):
        if all(dist[a].get(b, 99) != 2 for a, b in itertools.combinations(S, 2)): yield S
def frames(X, out):
    X = fresh(X); N = X.number_of_nodes(); col = colour(X); dist = dict(nx.all_pairs_shortest_path_length(X))
    def emit(H):
        if ok(H): out.append(H)
    low = [v for v in X if X.degree(v) < MAXD]
    # R1: leaf x on y (degree 2), y ~ a
    for a in low:
        H = X.copy(); H.add_edges_from([(N, a), (N + 1, N)]); emit(H)
    for c in (0, 1):
        # thread L = 1 or 3, removed end e (degree ae): e ~ (ae-1) class-c vertices, path to f (class 1-c... e's class is 1-c)
        for ae in (3, 4, 5):
            for S in attach_sets(X, col, c, ae - 1, dist, MAXD):
                for L in (1, 3):
                    for f in [v for v in low if col[v] == c] if L % 2 == 1 else []:
                        # e is in class 1-c; path e - p1 - ... - pL - f : f must be class c for odd L? e(1-c) p1(c) ... pL(c if L odd) -> f(1-c)
                        pass
                    for f in [v for v in low if col[v] == 1 - c]:
                        H = X.copy(); e = N; P = [N + 1 + i for i in range(L)]
                        H.add_edges_from([(e, s) for s in S] + [(e, P[0])] + [(P[i], P[i + 1]) for i in range(L - 1)] + [(P[-1], f)])
                        emit(H)
        # thread C2 child for L = 2 (ends degree a, b): p0 ~ (a-1) class-c vertices, q ~ (b-1) class-(1-c) vertices
    for a in (3, 4, 5):
        for b in (3, 4, 5):
            if b < a: continue
            for c in (0, 1):
                for S0 in attach_sets(X, col, c, a - 1, dist, MAXD):
                    for S1 in attach_sets(X, col, 1 - c, b - 1, dist, MAXD):
                        H = X.copy(); p0, p1, p2, q = N, N + 1, N + 2, N + 3
                        H.add_edges_from([(p0, s) for s in S0] + [(q, s) for s in S1] + [(p0, p1), (p1, p2), (p2, q)])
                        emit(H)
    # thread C1 child: path of L = 2 new vertices between p, q (different classes); L = 4 between adjacent p, q
    for p, q in itertools.combinations(low, 2):
        if col[p] == col[q]: continue
        H = X.copy(); H.add_edges_from([(p, N), (N, N + 1), (N + 1, q)]); emit(H)
        if X.has_edge(p, q):
            H = X.copy(); P = [N + i for i in range(4)]
            H.add_edges_from([(p, P[0]), (P[0], P[1]), (P[1], P[2]), (P[2], P[3]), (P[3], q)]); emit(H)
    # two-level T1: H = X + {x, y, u, w1}; u ~ x, w1, w2; x ~ y; y ~ w3, w4; w1 ~ u + (d-1) vertices of X
    # two-level T2: H = X + {p1, p2, p0, w1}; p0 ~ p1, w1, w2; p1 ~ p2; p2 ~ q; w1 ~ p0 + (d-1) vertices
    for c in (0, 1):
        # u, w? classes: u class 1-c (adjacent to w2 in class c), w1 class c, x class c, y class 1-c, w3,w4 class c
        for d in (3, 4, 5):
            for W1 in attach_sets(X, col, 1 - c, d - 1, dist, MAXD):        # w1 (class c) neighbours: class 1-c
                for w2 in [v for v in low if col[v] == c]:
                    for W34 in attach_sets(X, col, c, 2, dist, MAXD):    # y (class 1-c) ~ w3, w4 (class c)
                        H = X.copy(); x, y, u, w1 = N, N + 1, N + 2, N + 3
                        H.add_edges_from([(u, x), (u, w1), (u, w2), (x, y)] + [(y, s) for s in W34] + [(w1, s) for s in W1])
                        emit(H)
                    for q in [v for v in low if col[v] == c]:            # T2: p0 (1-c) ~ p1 (c) ~ p2 (1-c) ~ q (c)
                        H = X.copy(); p1, p2, p0, w1 = N, N + 1, N + 2, N + 3
                        H.add_edges_from([(p0, p1), (p0, w1), (p0, w2), (p1, p2), (p2, q)] + [(w1, s) for s in W1])
                        emit(H)
    # C2 rules: S1 / S3: G = X + v + w (v ~ w), v ~ (dv-1) class-c vertices, w ~ (dw-1) class-(1-c) vertices
    for dv in (3, 4):
        for dw in (3, 4, 5):
            if dv == 4 and dw < 4: continue
            for c in (0, 1):
                for Sv in attach_sets(X, col, c, dv - 1, dist, MAXD):
                    for Sw in attach_sets(X, col, 1 - c, dw - 1, dist, MAXD):
                        H = X.copy(); v, w = N, N + 1
                        H.add_edges_from([(v, w)] + [(v, s) for s in Sv] + [(w, s) for s in Sw])
                        if min(dd for _, dd in H.degree()) >= 3: emit(H)
    # edge-averaging child G - uv = X: add an edge between existing vertices (result must have min degree >= 3)
    for p, q in itertools.combinations(X.nodes(), 2):
        if col[p] == col[q] or X.has_edge(p, q): continue
        H = X.copy(); H.add_edge(p, q)
        if min(dd for _, dd in H.degree()) >= 3: emit(H)
def pair_frames(X, Y, out):
    X = fresh(X); Y = fresh(Y); nx_ = X.number_of_nodes(); H0 = nx.disjoint_union(X, Y)
    for s in X:
        for t in Y:
            H = H0.copy(); H.add_edge(s, nx_ + t)
            if ok(H): out.append(H)
    if nx_ % 2 == 0:
        cx, cy = colour(X), colour(Y)
        for s1, s2 in itertools.combinations(X.nodes(), 2):
            for t1, t2 in itertools.permutations(Y.nodes(), 2):
                H = H0.copy(); H.add_edges_from([(s1, nx_ + t1), (s2, nx_ + t2)])
                if ok(H): out.append(H)
def classify(H):
    n = H.number_of_nodes() // 2; degs = [d for _, d in H.degree()]; p = pm(H)
    if min(degs) <= 2: return (1 if exc1(p, n, degs) else 0), p, degs
    return (2 if exc2(p, n, degs) else 0), p, degs
def main():
    E_sub = pickle.load(open("E_closed2.pkl", "rb")); E1h, E2h = pickle.load(open("seeds_high.pkl", "rb"))
    store = Store()
    for X in E_sub + E1h + E2h: store.add(X)
    print("initial exceptional graphs:", store.n, flush=True)
    checked = Store(); rnd = 0; t0 = time.time()
    while True:
        rnd += 1; cur = store.all(); cands = []; new = []
        for X in cur: frames(X, cands)
        for X, Y in itertools.combinations_with_replacement(cur, 2):
            pair_frames(X, Y, cands)
            if X is not Y: pair_frames(Y, X, cands)
        nc = 0; worst = 0.0
        for H in cands:
            if not checked.add(H): continue
            nc += 1
            k, p, degs = classify(H)
            if k:
                if store.add(H): new.append((H.number_of_nodes(), tuple(sorted(degs)), p, k, strong(p, H.number_of_nodes() // 2, degs)))
            else:
                worst = max(worst, hval(p, H.number_of_nodes() // 2, degs, 1 if min(degs) <= 2 else 2))
        print(f"round {rnd}: {len(cands)} candidates, {nc} new distinct, new exceptions {len(new)}: {new[:12]}; worst non-exc h/bound {worst:.5f} ({time.time()-t0:.0f}s)", flush=True)
        if not new: break
    final = store.all(); pickle.dump(final, open("E_general.pkl", "wb"))
    print("final exceptional set:", len(final), sorted(collections.Counter(X.number_of_nodes() for X in final).items()))
if __name__ == "__main__": main()
