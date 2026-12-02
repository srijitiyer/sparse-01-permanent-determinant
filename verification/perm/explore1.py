import sys, time, math, pickle
from bplib import *
t0 = time.time(); allg = {}
for v, gs in grow_subcubic(int(sys.argv[1])):
    rec = []
    for G in gs:
        if v % 2: continue
        n, e, D = stats(G); p = pm(G)
        if p: rec.append((n, e, D, p, G))
    allg[v] = rec
    cub = [r for r in rec if r[2] == 0]
    print(f"v={v}: {len(gs)} graphs, {len(rec)} with pm>0, cubic {len(cub)} ({time.time()-t0:.0f}s)", flush=True)
pickle.dump({v: [(n, e, D, p, sorted(G.edges())) for (n, e, D, p, G) in rec] for v, rec in allg.items()}, open(f"subcubic_upto{sys.argv[1]}.pkl", "wb"))
