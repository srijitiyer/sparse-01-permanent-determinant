import pickle, sys
import networkx as nx
sys.path.insert(0, "../perm")
from exactg import exc1, exc2
from detexh import det_bip, has_c4, grow
import os
os.environ["DMAX"] = "6"
out = []
for v, gs in grow(int(sys.argv[1]), Dmax=6):
    if v % 2: continue
    for G in gs:
        if not has_c4(G): continue
        d = det_bip(G)
        if d == 0: continue
        n = v // 2; degs = [x for _, x in G.degree()]
        if (min(degs) <= 2 and exc1(d, n, degs)) or (min(degs) >= 3 and exc2(d, n, degs)): out.append(G)
print("C4-containing det exceptions:", [(G.number_of_nodes(), sorted(x for _, x in G.degree()), det_bip(G)) for G in out])
pickle.dump(out, open("c4seeds.pkl", "wb"))
