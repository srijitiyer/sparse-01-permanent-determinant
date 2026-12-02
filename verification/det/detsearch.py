"""Bruhn-Rautenbach determinant conjecture: hill-climb over 0-1 matrices (C4 allowed) maximising
|det A| / (2^(n - e/3) 24^((e-2n)/7)), and separately |det A| / 24^(n/7) subject to e <= 3n."""
import numpy as np, random, sys, math
rng = random.Random(int(sys.argv[1]))
def B(n, e): return 2 ** (n - e / 3) * 24 ** ((e - 2 * n) / 7)
best_strong = (0, None); best_conj = (0, None)
for restart in range(int(sys.argv[2])):
    n = rng.choice(range(3, 11)); A = (np.random.default_rng(rng.randrange(10**9)).random((n, n)) < 3 / n).astype(int)
    def score(M, conj):
        e = int(M.sum()); d = abs(round(np.linalg.det(M)))
        if conj: return d / 24 ** (n / 7) if e <= 3 * n else -1
        return d / B(n, e)
    for conj in (False, True):
        M = A.copy(); cur = score(M, conj)
        for step in range(1500):
            i, j = rng.randrange(n), rng.randrange(n)
            M[i, j] ^= 1
            s = score(M, conj)
            if s >= cur or rng.random() < math.exp((s - cur) * 30): cur = s
            else: M[i, j] ^= 1
            if conj and cur > best_conj[0]: best_conj = (cur, M.copy())
            if not conj and cur > best_strong[0]: best_strong = (cur, M.copy())
print(f"best |det|/strong-bound = {best_strong[0]:.5f} (n={len(best_strong[1])}, e={best_strong[1].sum()})")
print(f"best |det|/24^(n/7) with e<=3n = {best_conj[0]:.5f} (n={len(best_conj[1])}, e={best_conj[1].sum()})")
print(best_conj[1])
