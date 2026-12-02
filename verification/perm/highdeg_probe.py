"""Probe the high-degree part: per(PG(2,3)) and per(PG(2,4)) incidence matrices, and the 4-/5-regular rates the
conjecture forces (via C6 components): 4-regular needs pm <= (mu^4/2^(1/3))^n, 5-regular pm <= (mu^6/2^(2/3))^n."""
import itertools
from bplib import MU
def proj_plane(q):
    # points/lines of PG(2,q), q prime: homogeneous coordinates over GF(q)
    pts = []
    for x in range(q):
        for y in range(q): pts.append((x, y, 1))
    for x in range(q): pts.append((x, 1, 0))
    pts.append((1, 0, 0))
    return pts
def perm_ryser(M):
    n = len(M); tot = 0
    # Gray-code Ryser
    rowsum = [0] * n; sign = 1 if n % 2 == 0 else -1
    prev = 0
    for k in range(1, 1 << n):
        g = k ^ (k >> 1); diff = g ^ prev; j = diff.bit_length() - 1; prev = g
        add = 1 if (g >> j) & 1 else -1
        for i in range(n): rowsum[i] += add * M[i][j]
        p = 1
        for i in range(n):
            p *= rowsum[i]
            if p == 0: break
        bits = bin(g).count("1")
        tot += (-1) ** bits * p
    return (-1) ** n * tot
for q in (2, 3):
    P = proj_plane(q)
    M = [[1 if sum(a * b for a, b in zip(p, l)) % q == 0 else 0 for l in P] for p in P]
    n = len(P); per = perm_ryser(M); d = q + 1
    need = (MU ** 2 * ((MU ** 6 / 2) ** (1 / 3)) ** (d - 3)) ** n
    print(f"PG(2,{q}): n={n}, degree {d}, per={per}, per^(1/n)={per ** (1 / n):.4f}; conjecture forces <= {need:.1f} (rate {need ** (1 / n):.4f}); ratio {per / need:.4f}")
