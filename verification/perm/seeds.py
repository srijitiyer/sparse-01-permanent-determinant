import pickle, networkx as nx
from exact import *
data = pickle.load(open("subcubic_upto16.pkl", "rb"))
E = []
for v in sorted(data):
    for (n, e, D, p, edges) in data[v]:
        if D > 0 and is_exc(p, n, D):
            G = nx.Graph(edges); E.append(G)
            print(v, "D", D, "pm", p, "h", round(h(p, n, D), 5), "degs", sorted(d for _, d in G.degree()))
        if D > 0 and is_eq(p, n, D): print("EQUALITY", v, D, p)
pickle.dump(E, open("seeds16.pkl", "wb"))
print("c* =", CSTAR, " #seeds", len(E))
