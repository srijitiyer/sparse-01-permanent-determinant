"""4-cycle rule: worst factor when one child is exceptional (|det| ratio up to hE_det = 1.2604 relative to c*,
i.e. absolute 1.1031).  Reports, for each good (d1, d2, t), whether exceptional children need explicit frames."""
import itertools
from decimal import Decimal as D
from c4rule import mu, th, th0, cs, psi, r, worst_col
hE = D("1.10310")
for d1 in range(2, 7):
    for d2 in range(d1, 7):
        for t in range(2, min(d1, d2) + 1):
            if d1 == d2 == t: continue
            for (a, b) in ((d1, d2), (d2, d1)):          # a = degree of r1 (subtracted), b = degree of r2 (expanded)
                worst = D(0); wexc = D(0)
                rc = {2: th, 3: th, 4: th0}
                for dcom, dp2, dp1 in itertools.product((2, 3, 4), repeat=3):
                    parent_low = min(a, b, dcom, dp2, dp1) <= 2
                    target = cs if parent_low else D(1)
                    terms = []
                    fc, forced = max(worst_col(dp2, True, a), key=lambda z: z[0])
                    f = mu ** -2 / psi(b) * rc[dcom] ** t * rc[dp2] ** (b - t - 1) * fc
                    low = forced or dcom <= 3 or (b - t - 1 > 0 and dp2 <= 3)
                    terms += [(f, cs if low else D(1))] * (b - t)
                    fc, forced = max(worst_col(dp1, False, a), key=lambda z: z[0])
                    f = mu ** -2 / psi(b) * rc[dcom] ** t * rc[dp2] ** (b - t) * fc
                    low = forced or dcom <= 3 or (b - t > 0 and dp2 <= 3) or a <= 3
                    terms += [(f, cs if low else D(1))] * (a - t)
                    tot = sum(f * bb for f, bb in terms)
                    worst = max(worst, tot / target)
                    if terms:
                        mx = max(f for f, _ in terms)
                        wexc = max(wexc, (tot - mx * min(bb for f, bb in terms if f == mx) + mx * hE) / target)
                if worst <= 1:
                    print(f"r1 deg {a}, r2 deg {b}, t={t}: factor {float(worst):.4f}, with an exceptional child {float(wexc):.4f} {'(frames needed)' if wexc > 1 else ''}")
