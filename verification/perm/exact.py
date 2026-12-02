"""Exact tests for the potential  h(H) = pm(H) / (mu^{2n} theta^D),  mu = 24^(1/14), theta = 22/25.
c* = mu^2/(3 theta^4).  H is exceptional iff h(H) > c*  iff  (3 pm)^7 > 24^(n+1) theta^(7(D-4))."""
from fractions import Fraction
import math
TH = Fraction(22, 25)
MU = 24 ** (1 / 14)
CSTAR = MU ** 2 / (3 * float(TH) ** 4)
def is_exc(p, n, D):
    k = 7 * (D - 4)
    if k >= 0: return (3 * p) ** 7 * 25 ** k > 24 ** (n + 1) * 22 ** k
    return (3 * p) ** 7 * 22 ** (-k) > 24 ** (n + 1) * 25 ** (-k)
def is_eq(p, n, D):
    k = 7 * (D - 4)
    if k >= 0: return (3 * p) ** 7 * 25 ** k == 24 ** (n + 1) * 22 ** k
    return (3 * p) ** 7 * 22 ** (-k) == 24 ** (n + 1) * 25 ** (-k)
def h(p, n, D): return p / (MU ** (2 * n) * float(TH) ** D)
