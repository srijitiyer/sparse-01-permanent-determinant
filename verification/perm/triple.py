"""Graphs made of an exceptional Z joined by two connector vertices t1, t2 (degree 3: one edge to Z, two edges into
Z' and Z'') to two further exceptional graphs Z', Z'' from the high-h list.  These are the only configurations where the
cut rule with exceptional R-pieces (two components) fails the margin; check them exactly."""
import itertools, pickle
import networkx as nx
from bplib import pm
from closure_general import ok, classify, Store
from exactg import hval
E = pickle.load(open("E_general.pkl", "rb"))
def h_of(X):
    n = X.number_of_nodes() // 2; degs = [d for _, d in X.degree()]
    return hval(pm(X), n, degs, 1)
names = {}
hi = [X for X in E if h_of(X) * 0.87523 > 1.04]          # absolute h > 1.04: C6, K2, theta(3,3,3)
print("high-h members:", [(X.number_of_nodes(), round(h_of(X) * 0.87523, 4)) for X in hi])
st = Store(); worst = 0; bad = []; cnt = 0
for Z in hi:
    for Z1, Z2 in itertools.combinations_with_replacement(hi, 2):
        G0 = nx.disjoint_union(nx.disjoint_union(nx.convert_node_labels_to_integers(Z), Z1), Z2)
        nZ, n1, n2 = Z.number_of_nodes(), Z1.number_of_nodes(), Z2.number_of_nodes()
        VZ = range(nZ); V1 = range(nZ, nZ + n1); V2 = range(nZ + n1, nZ + n1 + n2)
        t1, t2 = nZ + n1 + n2, nZ + n1 + n2 + 1
        for a, b in itertools.product(VZ, VZ):
            for c1, c2 in itertools.product(V1, V1):          # Z1 attached to t1 (c1) and t2 (c2)
                for d1, d2 in itertools.product(V2, V2):
                    H = G0.copy(); H.add_edges_from([(t1, a), (t2, b), (t1, c1), (t2, c2), (t1, d1), (t2, d2)])
                    if not ok(H): continue
                    cnt += 1
                    if not st.add(H): continue
                    k, p, degs = classify(H)
                    v = hval(p, H.number_of_nodes() // 2, degs, 1 if min(degs) <= 2 else 2)
                    worst = max(worst, v)
                    if k: bad.append((H.number_of_nodes(), p))
print(f"checked {cnt} attachments, {st.n} distinct graphs; worst h/bound {worst:.5f}; exceptional: {bad}")
inE = lambda H: any(nx.is_isomorphic(H, X) for X in E if X.number_of_nodes() == H.number_of_nodes())
w2 = 0; notin = []
for H in st.all():
    k, p, degs = classify(H)
    v = hval(p, H.number_of_nodes() // 2, degs, 1 if min(degs) <= 2 else 2)
    if inE(H): continue
    w2 = max(w2, v)
    if k: notin.append((H.number_of_nodes(), p))
print(f"graphs not in E: worst h/bound {w2:.5f}; new exceptional graphs not in E: {notin}")
