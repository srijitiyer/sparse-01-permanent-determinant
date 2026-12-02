"""Extra frames for the parallel-thread rule: (i) a new hexagon with two opposite vertices p0, q attached to the
exceptional child by k0 and k1 edges (k0, k1 in {1,2}); (ii) two new parallel 2-paths between p, q of the child.
Also hexagon gadgets with three parallel 2-threads (theta(3,3,3) through p0, q) attached by one or two edges each."""
import itertools, pickle, collections, time
import networkx as nx
from bplib import pm
from closure_general import ok, Store, fresh, colour, attach_sets, classify
from exactg import strong, hval
E = pickle.load(open("E_general.pkl", "rb")); store = Store()
for X in E: store.add(X)
checked = Store(); t0 = time.time(); rnd = 0
while True:
    rnd += 1; cands = []; new = []
    for X0 in store.all():
        X = fresh(X0); N = X.number_of_nodes(); col = colour(X); dist = dict(nx.all_pairs_shortest_path_length(X))
        for c in (0, 1):
            for k0 in (1, 2, 3):
                for k1 in (1, 2, 3):
                    for S0 in attach_sets(X, col, c, k0, dist, 6):
                        for S1 in attach_sets(X, col, 1 - c, k1, dist, 6):
                            for nthreads in (2, 3):
                                H = X.copy(); p0, q = N, N + 1; nxt = N + 2
                                H.add_edges_from([(p0, s) for s in S0] + [(q, s) for s in S1])
                                for _ in range(nthreads):
                                    a, b = nxt, nxt + 1; nxt += 2; H.add_edges_from([(p0, a), (a, b), (b, q)])
                                if ok(H): cands.append(H)
        for p, q in itertools.combinations(X.nodes(), 2):
            if col[p] == col[q] or X.has_edge(p, q): continue
            H = X.copy(); H.add_edges_from([(p, N), (N, N + 1), (N + 1, q), (p, N + 2), (N + 2, N + 3), (N + 3, q)])
            if ok(H): cands.append(H)
    worst = 0.0
    for H in cands:
        if not checked.add(H): continue
        k, p, degs = classify(H)
        if k:
            if store.add(H): new.append((H.number_of_nodes(), tuple(sorted(degs)), p, k, strong(p, H.number_of_nodes() // 2, degs)))
        else: worst = max(worst, hval(p, H.number_of_nodes() // 2, degs, 1 if min(degs) <= 2 else 2))
    print(f"round {rnd}: {len(cands)} candidates, {checked.n} distinct, new exceptions {new}; worst non-exc h/bound {worst:.5f} ({time.time()-t0:.0f}s)", flush=True)
    if not new: break
pickle.dump(store.all(), open("E_general.pkl", "wb")); print("exceptional set size:", store.n)
