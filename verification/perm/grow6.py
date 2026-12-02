"""Connected C4-free bipartite graphs with max degree <= 6 up to maxv vertices; record even orders with a vertex of
degree >= 4 and a perfect matching: (n, degree sequence, pm, edges)."""
import sys, time, pickle
from bplib import pm
from grow4 import grow
t0 = time.time(); out = {}
for v, gs in grow(int(sys.argv[1]), Dmax=6):
    if v % 2 == 0:
        rec = []
        for G in gs:
            degs = [d for _, d in G.degree()]
            if max(degs) < 4: continue
            p = pm(G)
            if p: rec.append((v // 2, tuple(sorted(degs)), p, sorted(G.edges())))
        out[v] = rec
        pickle.dump(out, open("deg6_graphs.pkl", "wb"))
    print(f"v={v}: {len(gs)} graphs ({time.time()-t0:.0f}s)", flush=True)
