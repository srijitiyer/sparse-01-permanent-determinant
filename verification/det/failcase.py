"""Rebuild one failing far-end configuration of multicomp_det (theta(3,3,3), L=1, ends (3,3)) and list its 4-cycles."""
import itertools, pickle, sys
import networkx as nx
sys.path.insert(0, "../perm")
from goodc4 import has_good_c4, good_pair
E = pickle.load(open("E_det.pkl", "rb"))
Z = [X for X in E if X.number_of_nodes() == 8 and sorted(d for _, d in X.degree()) == [2, 2, 2, 2, 2, 2, 3, 3]][0]
Z = nx.convert_node_labels_to_integers(Z); col = nx.bipartite.color(Z); N = 8
found = 0
for c in (0, 1):
    A0 = [v for v in Z if col[v] == c]
    for m0 in (1, 2):
        for S0 in itertools.combinations(A0, m0):
            for fq in [v for v in Z if col[v] == 1 - c and Z.degree(v) == 2]:
                H = Z.copy(); p0, x = N, N + 1
                H.add_edges_from([(p0, s) for s in S0] + [(p0, x), (x, fq)])
                if not nx.is_bipartite(H): continue
                dm = 100
                while H.degree(p0) < 3: H.add_edge(p0, dm); dm += 1
                if has_good_c4(H) or any(H.degree(v) == 1 for v in Z): continue
                c4s = []
                for u in H:
                    for a, b in itertools.combinations(list(H[u]), 2):
                        com = set(H[a]) & set(H[b])
                        if len(com) >= 2 and a < b and u == min(com): c4s.append(((a, b), tuple(sorted(com)), (H.degree(a), H.degree(b))))
                print("S0 =", S0, "far end =", fq, "deg in H:", {v: H.degree(v) for v in list(S0) + [fq, p0]}, "4-cycles:", c4s)
                found += 1
                if found >= 4: raise SystemExit
