"""Frames missing from closure_p6.py: parallel threads p0 => q where p0 is a leaf of X0 = H - interiors, adjacent to w,
and the two-level grandchild X0 - p0 - w (- q - w' if q is also a leaf) is a member Y of E.
F1: H = Y + {w, p0, q, w', interiors}, w ~ T, w' ~ T' (T, T' subsets of Y);  F2: H = Y + {w, p0, interiors}, q in Y."""
import itertools, pickle, sys, collections, time
import networkx as nx
sys.path.insert(0, "..")
from bplib import pm
from pairjoin import exceptional, ratio, c4free, inE, E


def attach(Y, col, dist, c, kmax):
    cand = [v for v in Y if col[v] == c and Y.degree(v) < 6]
    for k in range(1, kmax + 1):
        for S in itertools.combinations(cand, k):
            if all(dist[a][b] != 2 for a, b in itertools.combinations(S, 2)): yield S


def okH(H):
    return nx.is_connected(H) and nx.is_bipartite(H) and max(d for _, d in H.degree()) <= 6 and c4free(H)


seen = collections.defaultdict(list); cnt = 0; worst = (0, None); bad = []; t0 = time.time()


def test(H, tag):
    global cnt, worst
    if not okH(H): return
    key = nx.weisfeiler_lehman_graph_hash(H, iterations=3)
    if any(nx.is_isomorphic(H, X) for X in seen[key]): return
    seen[key].append(H); cnt += 1
    degs = [d for _, d in H.degree()]; p = pm(H)
    v = ratio(p, H.number_of_nodes(), degs)
    member = inE(H)
    if not member and v > worst[0]: worst = (v, tag, H.number_of_nodes())
    if exceptional(p, H.number_of_nodes(), degs) and not member: bad.append((tag, H.number_of_nodes(), p, sorted(degs)))


for yi, Y0 in enumerate(E):
    Y = nx.convert_node_labels_to_integers(Y0); N = Y.number_of_nodes()
    col = nx.bipartite.color(Y); dist = dict(nx.all_pairs_shortest_path_length(Y))
    for Ls in [(2, 2), (2, 4), (2, 2, 2)]:
        for c in (0, 1):
            for T in attach(Y, col, dist, c, 2):            # w (class 1-c) ~ T (class c); p0 class c; q class 1-c
                # F2: q in Y, class 1-c, q not in T's class
                for q in [v for v in Y if col[v] == 1 - c and Y.degree(v) < 6 - len(Ls) + 1]:
                    H = Y.copy(); w, p0 = N, N + 1; nxt = N + 2
                    H.add_edges_from([(w, t) for t in T] + [(w, p0)])
                    for L in Ls:
                        P = list(range(nxt, nxt + L)); nxt += L
                        H.add_edges_from([(p0, P[0])] + list(zip(P, P[1:])) + [(P[-1], q)])
                    test(H, ("F2", yi, Ls))
                # F1: q new (class 1-c), leaf of X0 via w' (class c) ~ T' (class 1-c)
                for T2 in attach(Y, col, dist, 1 - c, 2):
                    H = Y.copy(); w, p0, q, w2 = N, N + 1, N + 2, N + 3; nxt = N + 4
                    H.add_edges_from([(w, t) for t in T] + [(w, p0), (q, w2)] + [(w2, t) for t in T2])
                    for L in Ls:
                        P = list(range(nxt, nxt + L)); nxt += L
                        H.add_edges_from([(p0, P[0])] + list(zip(P, P[1:])) + [(P[-1], q)])
                    test(H, ("F1", yi, Ls))
    print(f"Y#{yi}: cumulative {cnt} graphs, worst non-member h/bound {worst[0]:.5f} {worst[1:]}, new exceptional {len(bad)} ({time.time()-t0:.0f}s)", flush=True)
print("new exceptional graphs:", bad[:5])
