"""Exhaustive: connected subcubic C4-free bipartite graphs up to 18 vertices; store (n,e,D,pm,edges) for even orders."""
import sys, time, pickle
from bplib import grow_subcubic, stats, pm
t0 = time.time(); out = {}
for v, gs in grow_subcubic(int(sys.argv[1])):
    if v % 2 == 0:
        rec = []
        for G in gs:
            n, e, D = stats(G); p = pm(G)
            if p: rec.append((n, e, D, p, sorted(G.edges())))
        out[v] = rec
    print(f"v={v}: {len(gs)} graphs ({time.time()-t0:.0f}s)", flush=True)
    pickle.dump(out, open(f"subcubic_upto{sys.argv[1]}.pkl", "wb"))
