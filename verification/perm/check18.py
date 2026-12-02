import pickle
from exact import is_exc, is_eq, h
d = pickle.load(open("subcubic_upto18.pkl", "rb"))
rec = d.get(18, [])
exc = [(D, p, round(h(p, n, D), 4)) for (n, e, D, p, E) in rec if D > 0 and is_exc(p, n, D)]
eq = [(D, p) for (n, e, D, p, E) in rec if D > 0 and is_eq(p, n, D)]
cub = [round(p / 24 ** (n / 7), 4) for (n, e, D, p, E) in rec if D == 0]
top = sorted((h(p, n, D) for (n, e, D, p, E) in rec if D > 0), reverse=True)[:3]
print(f"18 vertices: {len(rec)} graphs with pm>0; exceptions {exc}; equality {eq}; cubic pm/24^(n/7) {cub}; top h {[round(x,4) for x in top]}")
