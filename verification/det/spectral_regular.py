"""Spectral lemma for regular 0-1 matrices (replaces the depth-3 certificate S5, the 5-regular rule and the cubic case
in the determinant proof; no 4-cycle assumption).
Lemma. If A is n x n, 0-1, all row and column sums d >= 2, then |det A| <= R_d^n with
    R_d = d^(1/q) (d-1)^((q-1)/(2q)),  q = d^2 - d + 1.
Proof. s_i = eigenvalues of AA^T lie in [0, d^2]; sum s_i = dn; sum s_i^2 = sum_{ij} (AA^T)_{ij}^2 >= n(d^2 + d(d-1)).
log <= p on (0, d^2], p = quadratic Hermite interpolant of log at d-1 (double) and d^2; p has negative leading
coefficient, so sum log s_i <= n E_pi[log] for the two-point law pi on {d-1, d^2} with weights (q-1)/q, 1/q.
Checks below: (1) R_d versus the potential rate mu^2 psi(d)^2, rigorously, by integer powers;
(2) the lemma on Fano, PG(2,3), J - Fano and random regular matrices (exact determinants);
(3) log <= p on a fine grid, as a sanity check of the interpolation argument."""
import itertools, math, random
from fractions import Fraction as F

def det_exact(M):
    n = len(M); A = [[F(x) for x in row] for row in M]; det = F(1)
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c] != 0), None)
        if p is None: return 0
        if p != c: A[c], A[p] = A[p], A[c]; det = -det
        det *= A[c][c]
        for r in range(c + 1, n):
            f = A[r][c] / A[c][c]
            if f: A[r] = [a - f * b for a, b in zip(A[r], A[c])]
    return int(det)

# (1) R_d^2 <= mu^2 psi(d)^2 squared-rate comparison, exactly.  Squared rates:  R_d^2 = d^(2/q) (d-1)^((q-1)/q).
# Potential per-row rate for d-regular: mu^2 psi(d)^2 = 24^(1/7) * 108^(2(d-3)/42) for d >= 4 (and 24^(1/7) for d = 3).
# Compare R_d^(2*42*q) = d^84 (d-1)^(42(q-1))  with  (24^(1/7) 108^((d-3)/21))^(2*42*q) = 24^(12q) 108^(4q(d-3)).
for d in range(3, 9):
    q = d * d - d + 1
    lhs = d ** 84 * (d - 1) ** (42 * (q - 1))
    rhs = 24 ** (12 * q) * 108 ** (4 * q * (d - 3))
    rate = d ** (1 / q) * (d - 1) ** ((q - 1) / (2 * q)); prate = 24 ** (1 / 7) * 108 ** ((d - 3) / 21)   # mu^2 psi(d)^2, two vertices per row
    print(f"d={d}: spectral rate {rate:.5f}  potential rate {prate:.5f}  lemma <= potential: {lhs <= rhs}  equal: {lhs == rhs}")

def Rd(d, n):
    q = d * d - d + 1
    return (d ** (1 / q) * (d - 1) ** ((q - 1) / (2 * q))) ** n

# (2) examples
fano = [[1 if (j - i) % 7 in (0, 1, 3) else 0 for j in range(7)] for i in range(7)]
pts = [v for v in itertools.product(range(3), repeat=3) if any(v)]
pts = [v for v in pts if v[next(i for i in range(3) if v[i])] == 1]          # normalised points of PG(2,3)
pg3 = [[1 if sum(a * b for a, b in zip(p, l)) % 3 == 0 else 0 for l in pts] for p in pts]
jf = [[1 - x for x in row] for row in fano]
for name, M, d in (("Fano", fano, 3), ("PG(2,3)", pg3, 4), ("J - Fano", jf, 4)):
    D = abs(det_exact(M)); print(f"{name}: n={len(M)} |det|={D}  bound={Rd(d, len(M)):.3f}  ok={D <= Rd(d, len(M)) * (1 + 1e-12)}")
rng = random.Random(7); worst = {}
def random_regular(n, d):
    """circulant start, then random switches (i,j),(k,l) -> (i,l),(k,j); stays 0-1 and d-regular"""
    M = [[1 if (j - i) % n < d else 0 for j in range(n)] for i in range(n)]
    for _ in range(40 * n * d):
        i, k = rng.sample(range(n), 2); j = rng.choice([c for c in range(n) if M[i][c]]); l = rng.choice([c for c in range(n) if M[k][c]])
        if M[i][l] == 0 and M[k][j] == 0: M[i][j] = M[k][l] = 0; M[i][l] = M[k][j] = 1
    return M
for trial in range(3000):
    d = rng.choice((3, 4, 5)); n = rng.randint(d + 1, 14)
    M = random_regular(n, d)
    assert all(sum(r) == d for r in M) and all(sum(M[i][j] for i in range(n)) == d for j in range(n))
    D = abs(det_exact(M)); ratio = D / Rd(d, n)
    worst[d] = max(worst.get(d, 0), ratio)
    assert ratio <= 1 + 1e-9, (d, n, D)
print("random regular matrices: worst |det|/bound by d:", {k: round(v, 4) for k, v in worst.items()})

# (3) log <= p on a grid
for d in range(3, 9):
    c, b = d - 1, d * d
    fcb = (math.log(b) - math.log(c)) / (b - c); p2 = (fcb - 1 / c) / (b - c)
    p = lambda s: math.log(c) + (s - c) / c + p2 * (s - c) ** 2
    viol = max(math.log(s) - p(s) for s in [b * k / 200000 for k in range(1, 200001)])
    print(f"d={d}: leading coeff {p2:.5f} (<0), max(log - p) on (0,{b}] = {viol:.2e}")
