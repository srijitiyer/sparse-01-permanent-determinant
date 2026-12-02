"""Closure of the exceptional set for the DETERMINANT version (supports may contain 4-cycles).
E_det: connected bipartite graphs (max degree <= 6) whose |det| exceeds the class bound times Psi.
Frames: all frames of the permanent closure without the C4-free restriction, plus the 4-cycle-rule frames
(H = X + r2 + c with r2 sharing >= 2 neighbours with a row r1 of X; c adjacent to r2, or to r1 but not r2)."""
import itertools, collections, pickle, sys, time
import networkx as nx
sys.path.insert(0, "../perm")
from exactg import exc1, exc2, hval
from detexh import det_bip
MAXD = 6
def ok(H):
    return max(d for _, d in H.degree()) <= MAXD and nx.is_connected(H) and nx.is_bipartite(H)
class Store:
    def __init__(self): self.b = collections.defaultdict(list); self.n = 0
    def add(self, H):
        key = nx.weisfeiler_lehman_graph_hash(H, iterations=4)
        for X in self.b[key]:
            if nx.is_isomorphic(H, X): return False
        self.b[key].append(H); self.n += 1; return True
    def all(self): return [X for l in self.b.values() for X in l]
fresh = lambda X: nx.convert_node_labels_to_integers(X)
def colour(X):
    col = {}
    for C in nx.connected_components(X): col.update(nx.bipartite.color(X.subgraph(C)))
    return col
def subsets(X, col, c, k, cap):
    cand = [v for v in X if col[v] == c and X.degree(v) < cap]
    return itertools.combinations(cand, k)
def classify(H):
    n = H.number_of_nodes() // 2; degs = [d for _, d in H.degree()]; d = det_bip(H)
    if min(degs) <= 2: return (1 if exc1(d, n, degs) else 0), d, degs
    return (2 if exc2(d, n, degs) else 0), d, degs
def frames(X, out):
    X = fresh(X); N = X.number_of_nodes(); col = colour(X)
    low = [v for v in X if X.degree(v) < MAXD]
    emit = lambda H: out.append(H) if ok(H) else None
    for a in low:                                                    # leaf on a degree-2 vertex
        H = X.copy(); H.add_edges_from([(N, a), (N + 1, N)]); emit(H)
    for c in (0, 1):
        for ae in (3, 4, 5):                                         # odd threads L = 1, 3
            for S in subsets(X, col, c, ae - 1, MAXD):
                for L in (1, 3):
                    for f in [v for v in low if col[v] == 1 - c]:
                        H = X.copy(); P = [N + 1 + i for i in range(L)]
                        H.add_edges_from([(N, s) for s in S] + [(N, P[0])] + [(P[i], P[i + 1]) for i in range(L - 1)] + [(P[-1], f)]); emit(H)
    for a in (3, 4, 5):                                              # L = 2, C2 child
        for b in (3, 4, 5):
            if b < a: continue
            for c in (0, 1):
                for S0 in subsets(X, col, c, a - 1, MAXD):
                    for S1 in subsets(X, col, 1 - c, b - 1, MAXD):
                        H = X.copy(); H.add_edges_from([(N, s) for s in S0] + [(N + 3, s) for s in S1] + [(N, N + 1), (N + 1, N + 2), (N + 2, N + 3)]); emit(H)
    for p, q in itertools.combinations(low, 2):                      # L = 2 C1 child, L = 4 adjacent ends
        if col[p] == col[q]: continue
        H = X.copy(); H.add_edges_from([(p, N), (N, N + 1), (N + 1, q)]); emit(H)
        if X.has_edge(p, q):
            H = X.copy(); P = [N + i for i in range(4)]; H.add_edges_from([(p, P[0]), (P[0], P[1]), (P[1], P[2]), (P[2], P[3]), (P[3], q)]); emit(H)
    for dv in (2, 3, 4, 5):                                          # two new adjacent vertices (vertex expansion, S1/S3, C4 rule)
        for dw in (2, 3, 4, 5):
            if dw < dv: continue
            for c in (0, 1):
                for Sv in subsets(X, col, c, dv - 1, MAXD):
                    for Sw in subsets(X, col, 1 - c, dw - 1, MAXD):
                        H = X.copy(); H.add_edges_from([(N, N + 1)] + [(N, s) for s in Sv] + [(N + 1, s) for s in Sw]); emit(H)
    for dv in (2, 3, 4, 5):                                          # two new NON-adjacent vertices in opposite classes (C4 rule)
        for dw in (2, 3, 4, 5):
            for c in (0, 1):
                for Sv in subsets(X, col, c, dv, MAXD):
                    # require a C4 through v: two of v's neighbours share another neighbour in X
                    if not any(len((set(X[a]) & set(X[b]))) >= 1 for a, b in itertools.combinations(Sv, 2)): continue
                    for Sw in subsets(X, col, 1 - c, dw, MAXD):
                        H = X.copy(); H.add_edges_from([(N, s) for s in Sv] + [(N + 1, s) for s in Sw]); emit(H)
    for p, q in itertools.combinations(X.nodes(), 2):                # edge averaging child
        if col[p] == col[q] or X.has_edge(p, q): continue
        H = X.copy(); H.add_edge(p, q); emit(H)
def pair_frames(X, Y, out):
    X = fresh(X); Y = fresh(Y); nx_ = X.number_of_nodes(); H0 = nx.disjoint_union(X, Y)
    for s in X:
        for t in Y:
            H = H0.copy(); H.add_edge(s, nx_ + t)
            if ok(H): out.append(H)
def main():
    seeds = pickle.load(open(sys.argv[1], "rb")); store = Store()
    for X in seeds: store.add(X)
    print("seeds:", store.n, flush=True)
    checked = Store(); t0 = time.time(); rnd = 0
    while True:
        rnd += 1; cur = store.all(); cands = []; new = []
        for X in cur: frames(X, cands)
        for X, Y in itertools.combinations_with_replacement(cur, 2):
            pair_frames(X, Y, cands)
            if X is not Y: pair_frames(Y, X, cands)
        worst = 0.0
        for H in cands:
            if not checked.add(H): continue
            k, d, degs = classify(H)
            if k:
                if store.add(H): new.append((H.number_of_nodes(), tuple(sorted(degs)), d, k))
            else: worst = max(worst, hval(d, H.number_of_nodes() // 2, degs, 1 if min(degs) <= 2 else 2))
        print(f"round {rnd}: {len(cands)} candidates, {checked.n} distinct, {len(new)} new exceptions {new[:10]}; worst non-exc {worst:.5f} ({time.time()-t0:.0f}s)", flush=True)
        if not new: break
    pickle.dump(store.all(), open("E_det.pkl", "wb")); print("E_det size", store.n)
if __name__ == "__main__": main()
