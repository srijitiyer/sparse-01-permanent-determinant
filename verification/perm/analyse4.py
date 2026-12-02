"""h_Psi for graphs with a degree-4 vertex; Psi = mu^{2n} prod psi(d), psi(1..3) = theta^{3-d}, psi(4) = 1/theta0."""
import pickle, sys, collections
from bplib import MU, TH0
th = 0.88; cstar = MU ** 2 / (3 * th ** 4)
psi = {1: th ** 2, 2: th, 3: 1.0, 4: 1 / TH0}
data = pickle.load(open(sys.argv[1], "rb"))
for v in sorted(data):
    rec = data[v]
    if not rec: continue
    rows = []
    for (n, degs, p, E) in rec:
        P = MU ** (2 * n)
        for d in degs: P *= psi[d]
        hv = p / P; dmin = min(degs)
        strong = p / (MU ** (2 * n) * TH0 ** sum(3 - d for d in degs))
        rows.append((hv, dmin, degs, p, strong))
    lo = sorted([r for r in rows if r[1] <= 2], reverse=True)
    hi = sorted([r for r in rows if r[1] >= 3], reverse=True)
    nexc = sum(1 for r in lo if r[0] > cstar)
    print(f"v={v}: {len(rows)} graphs; delta<=2: max h={lo[0][0] if lo else 0:.4f}, #(h>c*)={nexc}; delta>=3: max h={hi[0][0] if hi else 0:.4f} (n={len(hi)}); max strong-form ratio={max(r[4] for r in rows):.4f}")
    for r in lo[:3]:
        if r[0] > cstar: print("    exc", round(r[0], 4), "pm", r[3], "degs", r[2])
