"""Rule P6 as formalized in Lean (ABWStepP6Res): p0, q joined by J+1 >= 2 threads of interior length 2.
Apply I3 to one of them, P = p0 s0 t0 q:  pm(H) = pm(X1) + pm(X2), X1 = H - s0 - t0, X2 = X1 - p0 - q.
 - X1 is connected (no cut vertex) and contains the other threads' degree-2 vertices: bound c* (if X1 is a member,
   H is a thread frame).  We also report the cruder bound cb(new degrees of p0, q) that the Lean rows use.
 - X2 = J copies of K2 (the other threads; each costs exactly mu^-2 theta^-2 including h(K2)) plus the rest R.
   Members of R attach only to p0, q (no cut vertex: to both); members with h > 1 (C6, theta333) get at most one edge
   from each outside vertex (C4-freeness), so they are cut off by 2 edges -> P4*; K2 in R would be another collected
   thread.  Hence b(R) <= 1, and b(R) <= max(c*, h(M8)) when some other neighbour has degree <= 3 (it drops to <= 2).
Other neighbours of p0, q: degrees 2, 3 (r = theta, forcing) or >= 4 (r = theta0).  Ends a, b up to 12, J up to 10."""
import itertools
from decimal import Decimal as D, getcontext
getcontext().prec = 40
mu = D(24) ** (D(1) / D(14)); th = D(22) / D(25); th0 = D(108) ** (D(-1) / D(42)); cs = mu ** 2 / (3 * th ** 4)
hLeaf = D("0.90465")    # members with a degree-1 vertex other than K2: M8, E12 (0.87599)
hAll = D("0.94232")     # largest h among members that can be components of R (E7); K2, C6, theta333, theta3333 are excluded
def psi(d): return th ** (3 - d) if d <= 3 else th0 ** (3 - d)
def r(d): return th if d <= 3 else th0
worst = {}; fails = []
for J in range(1, 11):
    for a in range(max(3, J + 1), 13):          # thread ends have degree >= 3 (maximal threads)
        for b in range(max(a, J + 1), 13):
            ma, mb = a - J - 1, b - J - 1
            for low_a in range(ma + 1):          # number of other neighbours of degree <= 3 (r = theta)
                for low_b in range(mb + 1):
                  for two in (0, 1):                 # whether one of the low neighbours has degree exactly 2
                    if two and low_a + low_b == 0: continue
                    f1 = mu ** -2 * th ** -2 * r(a) * r(b)
                    cb1 = cs if (a - 1 <= 2 or b - 1 <= 2) else D(1)
                    f2 = mu ** -4 * th ** -2 / (psi(a) * psi(b)) * (mu ** -2 * th ** -2) ** J
                    f2 *= th ** (low_a + low_b) * th0 ** (ma - low_a + mb - low_b)
                    bR = max(cs, hLeaf) if two else (max(cs, hAll) if (low_a + low_b) > 0 else D(1))
                    exact = (f1 * cs + f2 * bR) / cs
                    crude = (f1 * cb1 + f2 * D(1)) / cs
                    key = (J, a, b)
                    worst[key] = max(worst.get(key, (D(0), D(0)))[0], exact), max(worst.get(key, (D(0), D(0)))[1], crude)
                    if exact > 1: fails.append((J, a, b, low_a, low_b, two, float(exact)))
print("configurations above 1 with the exact X1 bound c*:")
for f in fails: print("  J=%d a=%d b=%d low_a=%d low_b=%d deg2=%d -> %.5f" % f)
ok = [(float(v[0]), k) for k, v in worst.items() if not any(f[:3] == k for f in fails)]
print("worst over all other (J, a, b): %.5f at %s" % max(ok))
print("Lean-style crude bound (cb from new end degrees, b(R) <= 1), worst outside the fails: %.5f" %
      max(float(v[1]) for k, v in worst.items() if not any(f[:3] == k for f in fails)))
