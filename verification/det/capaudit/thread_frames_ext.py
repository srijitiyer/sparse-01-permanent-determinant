import os
"""Cap audit: the closure enumerates the C1 thread frames H = X + (path of L new vertices between p, q), X in E_det, only
for L = 2 (all p, q) and L = 4 with p ~ q.  The margin table justifies skipping the rest when only ONE child is
exceptional; if H - P = X is a member AND H - P - p - q has a member component, both children are exceptional.
All such H are finite: here every X in E_det, every pair p, q on opposite sides (adjacent or not) and L = 2, 4, 6, 8
is built and |det H| is compared EXACTLY (42nd powers, exactg) with its class bound."""
import itertools, pickle, sys
import networkx as nx
RUNS = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "perm")); sys.path.insert(0, RUNS)
from exactg import exc1, exc2, hval
from detexh import det_bip
E = [nx.convert_node_labels_to_integers(X) for X in pickle.load(open(RUNS + "/E_det.pkl", "rb"))]
inE = lambda H: any(H.number_of_nodes() == X.number_of_nodes() and nx.is_isomorphic(H, X) for X in E)
for L in (2, 4, 6, 8):
    cnt = 0; worst = 0.0; warg = None; newexc = []; both = 0
    for i, X in enumerate(E):
        col = nx.bipartite.color(X); N = X.number_of_nodes()
        for p, q in itertools.combinations(list(X), 2):
            if col[p] == col[q]: continue
            H = X.copy(); P = list(range(N, N + L))
            H.add_edges_from([(p, P[0])] + list(zip(P, P[1:])) + [(P[-1], q)])
            C2 = X.copy(); C2.remove_nodes_from([p, q])
            if any(inE(C2.subgraph(c)) for c in nx.connected_components(C2)): both += 1
            d = det_bip(H); n = H.number_of_nodes() // 2; degs = [k for _, k in H.degree()]; cls = 1 if min(degs) <= 2 else 2
            cnt += 1
            if (exc1(d, n, degs) if cls == 1 else exc2(d, n, degs)):
                if not inE(H): newexc.append((i, p, q, d))
                continue
            v = hval(d, n, degs, cls)
            if v > worst: worst, warg = v, (i, p, q, X.has_edge(p, q))
    print(f"L={L}: {cnt} graphs X + thread (X in E_det, all opposite-side p, q); {both} with a member component in X - p - q; "
          f"worst non-member |det|/(class bound Psi) = {worst:.5f} at {warg}; new exceptional graphs: {newexc}")
