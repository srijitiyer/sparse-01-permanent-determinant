"""Integer checks behind the T1 member facts of `ABWDetStepT1` (exact, as Lean's `HUpper`).

HUpper n p Dp Dm a b  :=  (b p)^42 25^(42 Dp)  <=  a^42 24^(6n) 108^Dm 22^(42 Dp),
i.e. h = p / (mu^(2n) theta^Dp / theta0^Dm) <= a/b.

* M1: h <= 377/400 = 0.9425 for every member of E_det except K2 (E01), C6 (E02), theta (E03);
  E05 and E16 go through hRatio_E05_le (0.90465) and E16_hRatioDet_le (0.8899) in Lean.
* M2b: h(C6) > 1.0591, i.e. NOT HUpper 3 2 6 0 10591 10000.
Facts (n, p = |det| = perm, D+, D-) from ABWExceptional / ABWDetExceptional.
"""
from fractions import Fraction

FACTS = {  # name: (n, p, Dp, Dm)
    "E01": (1, 1, 4, 0), "E02": (3, 2, 6, 0), "E03": (4, 3, 6, 0), "E05": (4, 2, 8, 0),
    "E06": (5, 4, 8, 2), "E07": (5, 4, 6, 0), "E08": (5, 3, 9, 1), "E16": (5, 4, 6, 0),
    "E09": (6, 4, 10, 0), "E11": (6, 5, 8, 0), "E12": (7, 8, 8, 0), "E13": (7, 6, 11, 1),
    "E14": (7, 6, 10, 0), "E15": (8, 9, 12, 2),
}


def hupper(n, p, Dp, Dm, a, b):
    return (b * p) ** 42 * 25 ** (42 * Dp) <= a ** 42 * 24 ** (6 * n) * 108 ** Dm * 22 ** (42 * Dp)


def ratio42(n, p, Dp, Dm, a, b):
    lhs = (b * p) ** 42 * 25 ** (42 * Dp)
    rhs = a ** 42 * 24 ** (6 * n) * 108 ** Dm * 22 ** (42 * Dp)
    return float(Fraction(lhs, rhs)) ** (1 / 42)


def h_value(n, p, Dp, Dm):
    mu = 24 ** (1 / 14); theta = 22 / 25; theta0 = 108 ** (-1 / 42)
    return p / (mu ** (2 * n) * theta ** Dp / theta0 ** Dm)


if __name__ == "__main__":
    print("M1: HUpper ... 377 400 (h <= 0.9425)")
    ok = True
    for name, (n, p, Dp, Dm) in FACTS.items():
        if name in ("E01", "E02", "E03"):
            continue
        t = hupper(n, p, Dp, Dm, 377, 400)
        print(f"  {name}: h = {h_value(n, p, Dp, Dm):.6f}  HUpper = {t}  "
              f"(lhs/rhs)^(1/42) = {ratio42(n, p, Dp, Dm, 377, 400):.5f}")
        if name not in ("E05", "E16"):
            ok &= t
    print("  all kernel tests hold:", ok)
    n, p, Dp, Dm = FACTS["E02"]
    print("M2b: h(C6) =", f"{h_value(n, p, Dp, Dm):.6f};",
          "HUpper 3 2 6 0 10591 10000 =", hupper(n, p, Dp, Dm, 10591, 10000), "(must be False)")
    n, p, Dp, Dm = FACTS["E03"]
    print("     h(theta) =", f"{h_value(n, p, Dp, Dm):.6f};",
          "HUpper 4 3 6 0 10591 10000 =", hupper(n, p, Dp, Dm, 10591, 10000))
    n, p, Dp, Dm = FACTS["E01"]
    print("     h(K2) =", f"{h_value(n, p, Dp, Dm):.6f}")
