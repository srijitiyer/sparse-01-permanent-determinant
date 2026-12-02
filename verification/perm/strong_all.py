"""Direct check of the final inequality  pm(G) <= 2^(n - e/3) * 24^((e - 2n)/7)  (exact, via 21st powers:
pm^21 <= 2^(21n - 7e) * 24^(3e - 6n)) on every enumerated connected graph; also count equality cases."""
import pickle
from fractions import Fraction as F
def ok(p, n, e):
    lhs = F(p) ** 21; rhs = F(2) ** (21 * n - 7 * e) * F(24) ** (3 * e - 6 * n)
    return lhs <= rhs, lhs == rhs
tot = 0; bad = 0; eq = []
for f in ("subcubic_upto16.pkl", "subcubic_upto18.pkl"):
    d = pickle.load(open(f, "rb"))
    for v in d:
        for (n, e, D, p, E) in d[v]:
            tot += 1; good, isq = ok(p, n, e)
            if not good: bad += 1
            if isq: eq.append((2 * n, e, p))
for f in ("deg4_graphs.pkl", "deg6_graphs.pkl"):
    d = pickle.load(open(f, "rb"))
    for v in d:
        for (n, degs, p, E) in d[v]:
            e = sum(degs) // 2; tot += 1; good, isq = ok(p, n, e)
            if not good: bad += 1
            if isq: eq.append((2 * n, e, p))
print(f"checked {tot} graphs (with repetitions across files): violations {bad}; equality cases {sorted(set(eq))}")
