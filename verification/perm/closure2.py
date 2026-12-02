"""Closure with general thread frames L = 1..7 (child of type C_a for odd L, C_1 for even L), child2 frames for
L = 2, 4 (one or two components), R1 (d_y = 2), bridge (even sides).  Same exact test as closure.py."""
import itertools, collections, pickle, sys, time
import networkx as nx
from bplib import pm
from exact import is_exc, h, CSTAR
from closure import ok, stats, Store, fresh, bridge_parents
def thread_parents(X, Lmax=7):
    X = fresh(X); N = X.number_of_nodes(); col = nx.bipartite.color(X)
    low = [v for v in X if X.degree(v) <= 2]
    dist = dict(nx.all_pairs_shortest_path_length(X)); out = []
    def emit(H):
        if ok(H) and min(d for _, d in H.degree()) <= 2: out.append(H)
    for a in low:                                   # R1, d_y = 2
        H = X.copy(); H.add_edges_from([(N, a), (N + 1, N)]); emit(H)
    for L in range(1, Lmax + 1):
        if L % 2:                                   # new p0 ~ a,b ; p0 - p1 - ... - pL - q (q in X)
            for a, b in itertools.combinations(low, 2):
                if col[a] != col[b] or dist[a][b] == 2: continue
                for q in low:
                    if col[q] == col[a]: continue
                    H = X.copy(); P = [N + i for i in range(L + 1)]
                    H.add_edges_from([(P[0], a), (P[0], b)] + [(P[i], P[i + 1]) for i in range(L)] + [(P[L], q)]); emit(H)
        else:                                       # path of L new vertices between p, q in X
            for p, q in itertools.combinations(low, 2):
                if col[p] == col[q]: continue
                H = X.copy(); P = [N + i for i in range(L)]
                H.add_edges_from([(p, P[0])] + [(P[i], P[i + 1]) for i in range(L - 1)] + [(P[-1], q)]); emit(H)
    return out
def child2_parents(Xs, L):
    X = fresh(Xs[0]) if len(Xs) == 1 else nx.disjoint_union(fresh(Xs[0]), fresh(Xs[1]))
    N = X.number_of_nodes(); comps = list(nx.connected_components(X)); col = {}
    for C in comps: col.update(nx.bipartite.color(X.subgraph(C)))
    low = [v for v in X if X.degree(v) <= 2]; res = []
    for fl in ([()] if len(comps) == 1 else [(), (1,)]):
        cc = dict(col)
        if fl:
            for v in comps[1]: cc[v] = 1 - cc[v]
        for a, b in itertools.combinations(low, 2):
            if cc[a] != cc[b]: continue
            for c, d in itertools.combinations(low, 2):
                if cc[c] != cc[d] or cc[c] == cc[a]: continue
                H = X.copy(); P = [N + i for i in range(L + 2)]
                H.add_edges_from([(P[0], a), (P[0], b), (P[-1], c), (P[-1], d)] + [(P[i], P[i + 1]) for i in range(L + 1)])
                if ok(H) and min(dd for _, dd in H.degree()) <= 2: res.append(H)
    return res
def main():
    E = pickle.load(open(sys.argv[1], "rb")); store = Store()
    for X in E: store.add(X)
    rnd = 0; t0 = time.time(); checked = Store()
    while True:
        rnd += 1; cur = store.all(); new = []; cands = []
        for X in cur: cands += thread_parents(X)
        for L in (2, 4):
            for X in cur: cands += child2_parents([X], L)
            for X, Y in itertools.combinations_with_replacement(cur, 2): cands += child2_parents([X, Y], L)
        for X, Y in itertools.combinations_with_replacement(cur, 2):
            cands += bridge_parents(X, Y); cands += bridge_parents(Y, X)
        worst = 0
        for H in cands:
            if not checked.add(H): continue
            n, D = stats(H); p = pm(H); hv = h(p, n, D)
            if is_exc(p, n, D):
                if store.add(H): new.append((H.number_of_nodes(), D, p, round(hv, 4)))
            else: worst = max(worst, hv)
        print(f"round {rnd}: {len(cands)} candidates, {checked.n} distinct, new exceptions {len(new)} {sorted(new)}; max h among non-exceptional candidates {worst:.5f} ({time.time()-t0:.0f}s)", flush=True)
        if not new: break
    final = store.all(); pickle.dump(final, open("E_closed2.pkl", "wb"))
    print(f"closed: {len(final)} exceptions; orders {sorted(collections.Counter(X.number_of_nodes() for X in final).items())}; h_max = {max(h(pm(X), *stats(X)) for X in final):.5f}; c* = {CSTAR:.5f}")
if __name__ == "__main__": main()
