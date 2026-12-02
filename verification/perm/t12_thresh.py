"""Two-level certificates T1/T2: how large may h(Z) be for an exceptional component Z of an inner grandchild before the
certificate fails?  Inner thread: degree-2 vertex between two vertices of degree >= 4 (worst: all their other
neighbours high); its two children have absolute ratio rr = mu^-2 theta^-1 theta0^5 and bound 1; one of them may carry
an exceptional component (factor h instead of 1).  Allowed both for one side and (T1 with HH on both sides) two sides."""
from decimal import Decimal as D, getcontext
getcontext().prec = 40
mu = D(24) ** (D(1) / D(14)); th = D(22) / D(25); th0 = D(108) ** (D(-1) / D(42)); cs = mu ** 2 / (3 * th ** 4)
rr = mu ** -2 / th * th0 ** 5                       # absolute ratio of each inner child (bound 1)
Fin = lambda h: (rr * h + rr) / cs                  # inner factor relative to c*, one inner child with component h
Fin0 = 2 * rr / cs
fHH = mu ** -2 * th0 ** 2; fHL = mu ** -2 * th * th0; fLL = mu ** -2 * th ** 2
def solve(fun):
    lo, hi = D(1), D(2)
    for _ in range(80):
        mid = (lo + hi) / 2
        if fun(mid) <= 1: lo = mid
        else: hi = mid
    return lo
cases = {
 "T1 (HH,HH), one side": lambda h: fHH * Fin(h) + fHH * Fin0,
 "T1 (HH,HH), both sides": lambda h: 2 * fHH * Fin(h),
 "T1 (HH,HL)": lambda h: fHH * 1 + fHL * Fin(h),
 "T1 (HH,LL)": lambda h: fHH * 1 + fLL * Fin(h),
 "T2 (all high)": lambda h: mu ** -2 * Fin(h) + mu ** -4 * th ** -2 * th0 ** 4 / cs,
}
for name, f in cases.items():
    print(f"{name}: certified value at h=1: {float(f(D(1))):.5f}; fails only if h(Z) > {float(solve(f)):.5f}")
print("high-h exceptional graphs: C6 1.10310, K2 1.05910, theta(3,3,3) 1.05083")
