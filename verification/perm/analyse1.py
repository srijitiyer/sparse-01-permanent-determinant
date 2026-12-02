import pickle, math, sys
from bplib import MU, TH0
data = pickle.load(open("subcubic_upto16.pkl", "rb"))
th = float(sys.argv[1]) if len(sys.argv) > 1 else 0.885
cstar = (MU ** 2 / 3) / th ** 4
print(f"theta1={th}  type-I factor={2*th**2/MU**2:.5f}  cubic-step threshold c*={cstar:.5f}  TH0={TH0:.5f}")
for v in sorted(data):
    rec = data[v]
    if not rec: continue
    hs = []
    for (n, e, D, p, E) in rec:
        h = p / (MU ** (2 * n) * th ** D)
        hs.append((h, n, D, p, E))
    hs.sort(reverse=True)
    exc = [x for x in hs if x[2] > 0 and x[0] > cstar]
    cub = [x for x in hs if x[2] == 0]
    s0 = max((p / (MU ** (2 * n) * TH0 ** D), n, D, p) for (n, e, D, p, E) in rec)
    print(f"v={v}: #exc(h>c*, D>0)={len(exc)}  top={[(round(h,4), D, p) for (h, n, D, p, E) in hs[:4]]}  cubic f={[round(x[0],4) for x in cub]}  max strong-form ratio={s0[0]:.4f} (D={s0[2]}, pm={s0[3]})")
    for x in exc[:6]: print("   exc", round(x[0], 4), "D", x[2], "pm", x[3], "edges", x[4] if v <= 10 else len(x[4]))
