import pickle, sys
import networkx as nx
from exactg import exc1, exc2, strong, hval
E1, E2 = [], []
for f in sys.argv[1:]:
    d = pickle.load(open(f, "rb"))
    for v in sorted(d):
        for (n, degs, p, edges) in d[v]:
            mind = min(degs)
            if mind <= 2 and exc1(p, n, degs):
                E1.append(nx.Graph(edges)); print("C1-exc", v, degs, "pm", p, "h/c*", round(hval(p, n, degs, 1), 4), "strong ok", strong(p, n, degs))
            if mind >= 3 and exc2(p, n, degs):
                E2.append(nx.Graph(edges)); print("C2-exc", v, degs, "pm", p, "h", round(hval(p, n, degs, 2), 4))
            if not strong(p, n, degs): print("STRONG FORM FAILS", v, degs, p)
print("high-degree seeds: C1", len(E1), " C2", len(E2))
pickle.dump((E1, E2), open("seeds_high.pkl", "wb"))
