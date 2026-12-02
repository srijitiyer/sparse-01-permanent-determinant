"""Cap audit: closed-form / monotonicity arguments for caps of class (ii).  40-digit Decimal unless stated.
(1) multicomp_det_cont.py, end degrees a, b <= 6: the script's OWN factor, bounded for max(a, b) >= 7 with every
    unknown at its worst (h(Z) <= hmax = h(C6), every affected neighbour r <= theta0, child bounds <= 1).
(2) vcut_c2.py, kmax = 7 Y-attachments at c: per profile key, F1 and max_n3 F2 are non-increasing in kc beyond 7.
(3) spectral_regular.py, d <= 8: exact integer comparison R_d <= mu^2 psi(d)^2 for 3 <= d <= 40, analytic tail.
(4) c4rule.py / c4margin.py, column degrees in {2,3,4} ('4' = high): worst_col and rc are non-increasing beyond 4.
(5) p6new_det/cert_p6_route_det.py, J <= 12, k <= 16: per-thread and per-edge ratios."""
import itertools, math, sys
from decimal import Decimal as D, getcontext
getcontext().prec = 40
mu = D(24) ** (D(1) / D(14)); th = D(22) / D(25); th0 = D(108) ** (D(-1) / D(42)); cs = mu ** 2 / (3 * th ** 4)
def psi(d): return th ** (3 - d) if d <= 3 else th0 ** (3 - d)
def r(d): return th if d <= 3 else th0
hmax = D("1.10310")          # h(C6) = 1.103099..., the largest h on E_det
print(f"constants: (mu*theta)^-2 = {float((mu*th)**-2):.5f}, theta0^2 = {float(th0**2):.5f}, theta0^2*hmax = {float(th0**2*hmax):.5f}")

# ---------------------------------------------------------------- (1) multicomp, max(a, b) >= 7
def odd_bound(L, a, b):
    """L odd: val = (f_rem hZ + f_oth b_oth)/c*.  f_rem = mu^-(L+1) th^-L / psi(a) r(b) prod_{a-1 nbrs} r <= ... th0^(a-1);
    f_oth = mu^-(L+1) th^-L / psi(b') r(a) prod_{b'-1 nbrs} r (b' = degree of the far end, b' = b)."""
    k = mu ** -(L + 1) * th ** -L
    f_rem = k / psi(a) * th0 * th0 ** (a - 1)
    f_oth = k / psi(b) * th0 * th0 ** (b - 1)
    return (f_rem * hmax + f_oth) / cs
def even_bound(L, a, b):
    """L even: val = (f1 b1 + f2 hZ)/c*, f1 = (mu th)^-L r(a) r(b), f2 = mu^-(L+2) th^-L /(psi a psi b) prod r."""
    f1 = (mu * th) ** -L * th0 * th0
    f2 = mu ** -(L + 2) * th ** -L / psi(a) / psi(b) * th0 ** (a - 1 + b - 1)
    return (f1 * 1 + f2 * hmax) / cs
w_odd = max(odd_bound(L, a, b) for L in (1, 3, 5) for a in range(3, 30) for b in range(3, 30) if max(a, b) >= 7)
w_even = max(even_bound(L, a, b) for L in (2, 4, 6) for a in range(3, 30) for b in range(3, 30) if max(a, b) >= 7)
print(f"(1) multicomp, max(a,b) >= 7 (any member Z, any attachments, worst unknowns): L odd <= {float(w_odd):.5f}, L even <= {float(w_even):.5f}")
print(f"    at the boundary: odd (a,b)=(7,3) {float(odd_bound(1,7,3)):.5f}, (3,7) {float(odd_bound(1,3,7)):.5f}; even (7,3) {float(even_bound(2,7,3)):.5f}, (7,4) {float(even_bound(2,7,4)):.5f}")
print(f"    per unit of the removed end's degree (>= 4): its child x theta0^2 = {float(th0**2):.5f}; the other child unchanged (r = theta0)")

# ---------------------------------------------------------------- (2) vcut_c2 profiles
HM = hmax
def profiles(sr, sc, eps, kr, kc):
    degr, degc = sr + kr + eps, sc + kc + eps
    k = kr + kc
    gylow = (kr + eps) <= 2 or (kc + eps) <= 2
    b1 = cs if gylow else D(1)
    den = psi(degr) * psi(degc)
    F1 = b1 * psi(kr + eps) * psi(kc + eps) / den
    F2 = max(max(cs if n3 > 0 else D(1), HM ** (k // 2)) * th ** n3 * th0 ** (k - n3) / (mu ** 2 * den) for n3 in range(k + 1))
    return F1, F2
bad = 0; checked = 0; worst_step = D(0)
for sr in range(1, 9):
    for sc in range(1, 9):
        for eps in (0, 1):
            for kr in range(1, 7):
                degr = sr + kr + eps
                if not (3 <= degr <= 6 and (sr >= 2 or kr >= 2)): continue
                prev = profiles(sr, sc, eps, kr, 7)
                for kc in range(8, 41):
                    cur = profiles(sr, sc, eps, kr, kc); checked += 1
                    if cur[0] > prev[0] * (1 + D(10) ** -30) or cur[1] > prev[1] * (1 + D(10) ** -30): bad += 1
                    worst_step = max(worst_step, cur[1] / prev[1]); prev = cur
print(f"(2) vcut_c2: {checked} steps kc -> kc+1 (kc = 7..40): F1 or max F2 increased in {bad}; largest F2 step ratio {float(worst_step):.5f}")

# ---------------------------------------------------------------- (3) spectral lemma for every d >= 3
fails = []
for d in range(3, 41):
    q = d * d - d + 1
    lhs = d ** 84 * (d - 1) ** (42 * (q - 1))            # R_d^(84q)
    rhs = 24 ** (12 * q) * 108 ** (4 * q * (d - 3))       # (mu^2 psi(d)^2)^(84q)
    if lhs > rhs: fails.append(d)
# tail d > 40: R_d^2 = d^(2/q) (d-1)^((q-1)/q) < d^(1+2/q) <= d^1.01, while (mu^2 psi(d)^2)^2 = 24^(2/7) 108^(2(d-3)/21);
# log of the ratio rhs/lhs >= (2/7) ln 24 + (2(d-3)/21) ln 108 - 1.01 ln d, increasing for d >= 3 (derivative 0.446 - 1.01/d > 0)
g = lambda d: (2 / 7) * math.log(24) + (2 * (d - 3) / 21) * math.log(108) - 1.01 * math.log(d)
print(f"(3) spectral: exact comparison fails for d in 3..40: {fails}; tail (d > 40, R_d^2 < d^1.01) margin log(rhs/lhs) at d = 41: {g(41):.1f} (> 0, increasing)")

# ---------------------------------------------------------------- (4) c4rule column degrees beyond 4
from itertools import product
def worst_col(dc, adjacent, d1):
    best = []; others = dc - 1
    for lows in range(others + 1):
        f = 1 / psi(dc)
        f *= (th ** lows * th0 ** (others - lows)) if adjacent else (r(d1) * th ** lows * th0 ** (others - lows))
        best.append(f)
    return max(best)
inc = [(dc, adj, d1) for dc in range(4, 20) for adj in (True, False) for d1 in range(2, 7)
       if worst_col(dc + 1, adj, d1) > worst_col(dc, adj, d1)]
print(f"(4) c4rule: worst_col(dc+1) > worst_col(dc) for some dc >= 4: {inc[:3]} ({len(inc)}); ratio per unit = "
      f"{float(worst_col(5, True, 3) / worst_col(4, True, 3)):.5f}; rc(d) = theta0 for every d >= 4")

# ---------------------------------------------------------------- (5) new P6 route
print(f"(5) new P6: one more thread multiplies f2 by mu^-2 theta^-2 theta0^2 = {float(mu**-2*th**-2*th0**2):.5f}; "
      f"one more attachment edge by <= theta0^2 = {float(th0**2):.5f}; f1 <= mu^-2 theta^-2 theta0^2 = {float(mu**-2*th**-2*th0**2):.5f}")
