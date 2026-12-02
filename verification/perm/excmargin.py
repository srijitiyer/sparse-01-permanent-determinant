"""Which rule configurations still close when ONE child (connected) is an exceptional graph with h <= hE?
Those that do not are 'frames' that the closure must enumerate.  C1 rules (target c*), C2 rules (target 1)."""
import itertools
from cert1 import mu, th, th0, cs, psi, r, thread_children, LOW, HIGH, D
hE = D("1.10310")
need = []
# C1: R1 leaf
for dy in range(2, 8):
    for Ny in itertools.product((LOW, HIGH), repeat=dy - 1):
        f = mu ** -2 / (psi(1) * psi(dy))
        for d in Ny: f *= r(d)
        if f * hE > cs: need.append(("R1", dy, Ny, float(f * hE / cs)))
# C1: R2 single-level threads; one child exceptional (h <= hE), the others at their class bound
for L in range(1, 9):
    for a in range(3, 8):
        for b in range(a, 8):
            for adj in ([False, True] if (L % 2 == 0 and L >= 4) else [False]):
                for N0 in itertools.product((LOW, HIGH), repeat=a - 1):
                    for Nq in itertools.product((LOW, HIGH), repeat=b - 1):
                        ch = thread_children(L, a, b, N0, Nq, adj)
                        for i in range(len(ch)):
                            val = (ch[i][0] * hE + sum(g * bb for j, (g, bb, _) in enumerate(ch) if j != i)) / cs
                            if val > 1: need.append(("R2", L, a, b, adj, i, float(val)))
kinds = {}
for x in need:
    key = x[0] if x[0] == "R1" else (x[0], x[1], x[2], x[3], x[4], x[5])
    kinds[key] = max(kinds.get(key, 0), x[-1])
print("C1 frames needing enumeration (rule, L, a, b, adjacent ends, which child) -> worst factor:")
for k, v in sorted(kinds.items(), key=str): print("   ", k, round(v, 4))
