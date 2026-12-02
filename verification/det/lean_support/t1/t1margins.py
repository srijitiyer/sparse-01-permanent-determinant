"""Exact numeric facts for the det T1 design (T1_DESIGN.txt).

1. Member data (both orientations of the 14 members of E_det):
   |det|, degree data, h_det; the integer test HUpper(n, p, Dp, Dm, a, b)  (h <= a/b), exactly as in
   ABWDefs.HUpper:  (b p)^42 25^(42 Dp) <= a^42 24^(6n) 108^Dm 22^(42 Dp).
   * (M1) h <= 10591/10000 for every member except C6           [exists: membersDet_hRatioDet_le_K2]
   * (M2) h <= 377/400 = 0.9425 for every member except K2, C6, theta   [new]
   * (M3) row and column degree multisets of theta (E03, E03^T): {3,2,2,2};  C6: all 2;  K2: 1x1.
2. The rule constants for T1 with sum-bounded children, S* in place of 2.0591:
   * all high:  S* * 6 theta^3 theta0^7 / mu^6 <= 1, checked exactly in 42nd powers
       (S* 6 th^3 th0^7/mu^6)^42 = S*^42 6^42 th^126 / (108^7 24^18);
   * one low :  S* th0^6/mu^4 + th0^2 c*/mu^2 <= c*, checked as in Lean (t1_sum_closed_oneLow):
       S* th0u^6/mul^4 + th0u^2/(3 th^4) <= mul^2/(3 th^4)   (th0 <= th0u = 0.8945098943, mu >= mul = 1.2548346928).
3. The structural case bounds of grand_sumD (with h(K2), h(theta) <= 1.0591, the M2 bound, c* <= 0.8753):
   (alpha1) 1.0591^3 + c*,  (alpha2) 1.0591 + 1,  (gamma1) 1.0591 + 1,  (gamma2) 2 * 1.0591 * 0.9425,
   (gamma2') 1.0591^2 + 0.9425  -- all <= S*.
"""
import sys
from fractions import Fraction as Fr
from decimal import Decimal as D, getcontext
getcontext().prec = 60
import os as _os; _LS = _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__)))  # this folder: det/lean_support
sys.path.insert(0, _LS)
import detframes as DF

mu = D(24) ** (D(1) / D(14)); th = D(22) / D(25); th0 = D(108) ** (D(-1) / D(42)); cs = mu ** 2 / (3 * th ** 4)
def psi(d): return th ** (3 - d) if d <= 3 else th0 ** (3 - d)

def facts(X):
    n = len(X); rd, cd = DF.degs(X); p = DF.det(X)
    Dp = sum(max(0, 3 - d) for d in rd + cd); Dm = sum(max(0, d - 3) for d in rd + cd)
    P = mu ** (2 * n)
    for d in rd + cd: P *= psi(d)
    return n, p, Dp, Dm, rd, cd, D(p) / P

def HUpper(n, p, Dp, Dm, a, b):
    return (b * p) ** 42 * 25 ** (42 * Dp) <= a ** 42 * 24 ** (6 * n) * 108 ** Dm * 22 ** (42 * Dp)

print("== 1. member data ==")
print(f"c* = {cs:.12f}")
worst_rest = (D(0), None)
for name in DF.ORDER:
    for orient in ("", "T"):
        X = DF.M[name] if orient == "" else DF.T(DF.M[name])
        n, p, Dp, Dm, rd, cd, h = facts(X)
        tag = {"E01": "K2", "E02": "C6", "E03": "theta"}.get(name, "")
        m1 = HUpper(n, p, Dp, Dm, 10591, 10000)
        m2 = HUpper(n, p, Dp, Dm, 377, 400)
        if orient == "":
            print(f"  {name:4s} {tag:5s} n={n} |det|={p:3d} Dp={Dp:2d} Dm={Dm} h={h:.6f}  rows {sorted(rd, reverse=True)} "
                  f"cols {sorted(cd, reverse=True)}  h<=1.0591:{m1}  h<=0.9425:{m2}")
        if tag == "" and not m2:
            print("  !! M2 FAILS", name + orient)
        if tag == "C6" and m1:
            print("  !! C6 below 1.0591?")
        if tag == "" and h > worst_rest[0]:
            worst_rest = (h, name)
print(f"  largest h among the members other than K2, C6, theta: {worst_rest[0]:.6f} ({worst_rest[1]})")
for nm in ("E03",):
    for orient in ("", "T"):
        X = DF.M[nm] if orient == "" else DF.T(DF.M[nm])
        rd, cd = DF.degs(X)
        print(f"  (M3) {nm}{orient}: row degrees {rd}, column degrees {cd}")

print("\n== 2. rule constants ==")
thF = Fr(22, 25); th0u = Fr(8945098943, 10 ** 10); mul = Fr(12548346928, 10 ** 10); muu = Fr(12548346929, 10 ** 10)
SAH = mu ** 6 / (6 * th ** 3 * th0 ** 7)
SOL = cs * (1 - th0 ** 2 / mu ** 2) * mu ** 4 / th0 ** 6
print(f"  exact thresholds: all-high S <= {SAH:.6f};  one-low S <= {SOL:.6f}")
for S in (Fr(20591, 10000), Fr(207, 100), Fr(208, 100), Fr(20834, 10000)):
    lhs42 = S ** 42 * Fr(6) ** 42 * thF ** 126
    rhs42 = Fr(108) ** 7 * Fr(24) ** 18
    ah_ok = lhs42 <= rhs42
    ah_val = D(S.numerator) / D(S.denominator) * 6 * th ** 3 * th0 ** 7 / mu ** 6
    ol_l = S * th0u ** 6 / mul ** 4 + th0u ** 2 / (3 * thF ** 4)
    ol_r = mul ** 2 / (3 * thF ** 4)
    ol_ok = ol_l <= ol_r
    ol_val = (D(S.numerator) / D(S.denominator) * th0 ** 6 / mu ** 4 + th0 ** 2 * cs / mu ** 2) / cs
    print(f"  S* = {float(S):.4f}: all-high value {ah_val:.6f} (42nd-power test {ah_ok});"
          f"  one-low value {ol_val:.6f} c* (Lean-bracket test {ol_ok}, slack {float(ol_r - ol_l):.3e})")

print("\n== 3. structural case bounds (need <= S*) ==")
cs_up = Fr(8753, 10000)
assert D(cs_up.numerator) / D(cs_up.denominator) >= cs
print(f"  c* <= 0.8753 via mu <= 1.2548346929: {muu ** 2 / (3 * thF ** 4) <= cs_up}  (value {float(muu ** 2 / (3 * thF ** 4)):.6f})")
b = Fr(10591, 10000); m2 = Fr(377, 400)
cases = {"alpha1 (G_w' connected with a low vertex, <= 3 comps of G_w)": b ** 3 + cs_up,
         "alpha2 / gamma1 (one grandchild <= 1.0591, other <= 1)": b + 1,
         "gamma2 (both sides > 1: both mains <= 0.9425)": 2 * b * m2,
         "gamma2' (one side > 1, other main <= 0.9425)": b ** 2 + m2}
for k, v in cases.items():
    print(f"  {k}: {float(v):.6f}  <= 2.07: {v <= Fr(207, 100)}")
print(f"  max = {float(max(cases.values())):.6f}")
print("\n  h(K2) = {:.6f}, h(theta) = {:.6f}, h(C6) = {:.6f}".format(
    facts(DF.M['E01'])[6], facts(DF.M['E03'])[6], facts(DF.M['E02'])[6]))
