"""Determinant versions of the finite checks triple.py and c6triple.py (4-cycles allowed)."""
import itertools, pickle, sys
import networkx as nx
sys.path.insert(0, "../perm")
from exactg import hval
from closure_det2 import ok, classify
import closure_general as CG
E = pickle.load(open("E_det.pkl", "rb"))
inE = lambda H: any(nx.is_isomorphic(H, X) for X in E if X.number_of_nodes() == H.number_of_nodes())
def h_of(X):
    k, d, degs = classify(X); return hval(d, X.number_of_nodes() // 2, degs, 1) * 0.875227
hi = [X for X in E if h_of(X) > 1.04]
print("high-h det members:", [(X.number_of_nodes(), round(h_of(X), 4)) for X in hi])
st = CG.Store(); worst = 0; newexc = []
for Z in hi:
    for Z1, Z2 in itertools.combinations_with_replacement(hi, 2):
        G0 = nx.disjoint_union(nx.disjoint_union(nx.convert_node_labels_to_integers(Z), Z1), Z2)
        nZ, n1, n2 = Z.number_of_nodes(), Z1.number_of_nodes(), Z2.number_of_nodes()
        t1, t2 = nZ + n1 + n2, nZ + n1 + n2 + 1
        for a, b in itertools.product(range(nZ), repeat=2):
            for c1, c2 in itertools.product(range(nZ, nZ + n1), repeat=2):
                for d1, d2 in itertools.product(range(nZ + n1, nZ + n1 + n2), repeat=2):
                    H = G0.copy(); H.add_edges_from([(t1, a), (t2, b), (t1, c1), (t2, c2), (t1, d1), (t2, d2)])
                    if not ok(H) or not st.add(H) or inE(H): continue
                    k, d, degs = classify(H); v = hval(d, H.number_of_nodes() // 2, degs, 1 if min(degs) <= 2 else 2)
                    worst = max(worst, v)
                    if k: newexc.append((H.number_of_nodes(), d))
print(f"three-patch: {st.n} graphs; worst non-member {worst:.5f}; new exceptions {newexc}")
C6 = nx.cycle_graph(6); st2 = CG.Store(); worst2 = 0; new2 = []
for Y in E:
    Y = nx.convert_node_labels_to_integers(Y, first_label=6); G0 = nx.union(C6, Y)
    for cs_ in itertools.combinations_with_replacement(range(6), 3):
        for ys in itertools.permutations(Y.nodes(), 3):
            H = G0.copy(); H.add_edges_from(zip(cs_, ys))
            if H.number_of_edges() != G0.number_of_edges() + 3: continue
            if not ok(H) or not st2.add(H) or inE(H): continue
            k, d, degs = classify(H); v = hval(d, H.number_of_nodes() // 2, degs, 1 if min(degs) <= 2 else 2)
            worst2 = max(worst2, v)
            if k: new2.append((H.number_of_nodes(), d))
print(f"C6 + member by three edges: {st2.n} graphs; worst non-member {worst2:.5f}; new exceptions {new2}")
