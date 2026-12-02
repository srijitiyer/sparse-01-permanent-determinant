"""Exact tests for the general potential Psi(G) = mu^{2n} theta^{D+} theta0^{-D-} (theta = 22/25, theta0 = 108^{-1/42}):
 C1 (min degree <= 2): exceptional iff pm > c* Psi, c* = mu^2/(3 theta^4);  C2 (min degree >= 3): iff pm > Psi.
 strong(pm, n, D) checks the strong form pm <= mu^{2n} theta0^{D}."""
from fractions import Fraction as F
TH = F(22, 25)
def dpm(degs):
    Dp = sum(3 - d for d in degs if d <= 3); Dm = sum(d - 3 for d in degs if d >= 4); return Dp, Dm
def exc1(p, n, degs):
    Dp, Dm = dpm(degs)
    return F(3 * p) ** 42 > F(24) ** (6 * n + 6) * F(108) ** Dm * TH ** (42 * (Dp - 4))
def eq1(p, n, degs):
    Dp, Dm = dpm(degs)
    return F(3 * p) ** 42 == F(24) ** (6 * n + 6) * F(108) ** Dm * TH ** (42 * (Dp - 4))
def exc2(p, n, degs):
    Dp, Dm = dpm(degs)
    return F(p) ** 42 > F(24) ** (6 * n) * F(108) ** Dm * TH ** (42 * Dp)
def strong(p, n, degs):
    Dp, Dm = dpm(degs); Dt = Dp - Dm
    return F(p) ** 42 * F(108) ** Dt <= F(24) ** (6 * n)
def hval(p, n, degs, cls):
    import math
    Dp, Dm = dpm(degs); mu = 24 ** (1 / 14); th0 = 108 ** (-1 / 42)
    P = mu ** (2 * n) * 0.88 ** Dp * th0 ** (-Dm)
    return p / P if cls == 2 else p / P / (mu ** 2 / (3 * 0.88 ** 4))
