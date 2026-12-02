"""C6 joined to an exceptional graph Y by three edges (three distinct outside endpoints): exact check."""
import itertools, pickle
import networkx as nx
from bplib import pm
from closure_general import ok, classify, Store
from exactg import hval
E = pickle.load(open("E_general.pkl", "rb"))
inE = lambda H: any(nx.is_isomorphic(H, X) for X in E if X.number_of_nodes() == H.number_of_nodes())
C6 = nx.cycle_graph(6); st = Store(); worst = 0; newexc = []
for Y in E:
    Y = nx.convert_node_labels_to_integers(Y, first_label=6)
    G0 = nx.union(C6, Y)
    for cs_ in itertools.combinations(range(6), 3):
        for ys in itertools.permutations(Y.nodes(), 3):
            H = G0.copy(); H.add_edges_from(zip(cs_, ys))
            if not ok(H) or not st.add(H): continue
            k, p, degs = classify(H)
            v = hval(p, H.number_of_nodes() // 2, degs, 1 if min(degs) <= 2 else 2)
            if k and not inE(H): newexc.append((H.number_of_nodes(), p))
            if not inE(H): worst = max(worst, v)
print(f"{st.n} distinct graphs; worst h/bound among non-members {worst:.5f}; new exceptional {newexc}")
