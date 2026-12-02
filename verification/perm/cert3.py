"""Margins for the remaining C1 rules with general degrees: loop threads (P5), parallel threads (P6), bridges (R3),
nontrivial 2-edge cuts (R6); and the two-level T1/T2 certificates when one grandchild is exceptional.
Target c* for C1 parents; children bound c* if an affected vertex drops to <= 2, else 1; exceptional <= hE."""
import itertools
from decimal import Decimal as D, getcontext
getcontext().prec = 50
mu = D(24) ** (D(1) / D(14)); th = D(22) / D(25); th0 = D(108) ** (D(-1) / D(42)); cs = mu ** 2 / (3 * th ** 4)
hE = D("1.10310")
def psi(d): return th ** (3 - d) if d <= 3 else th0 ** (3 - d)
def r(d): return th if d <= 3 else th0
def cb(aff): return cs if any(d <= 3 for d in aff) else D(1)
T = (3, 4)
res = []
# P5: loop of odd length l >= 5 at p (degree a >= 4): pm = 2 pm(H - p - loop); p's other a-2 neighbours drop
for a in range(4, 8):
    for l in (5, 7, 9):
        w = D(0)
        for N in itertools.product(T, repeat=a - 2):
            f = 2 * mu ** (-(l + 1)) * th ** (-l) / psi(a)
            for d in N: f *= r(d)
            w = max(w, f * max(cb(list(N)), hE if a - 2 >= 3 else cb(list(N))) / cs)
        res.append((f"P5 loop l={l} at degree {a}", w))
# P6: two threads of lengths L, L' (same parity) between p0 (deg a) and q (deg b)
for L in (1, 2, 3, 4):
    for L2 in (L, L + 2):
        for a in range(3, 7):
            for b in range(a, 7):
                w = D(0)
                for N0 in itertools.product(T, repeat=a - 2):
                    for Nq in itertools.product(T, repeat=b - 2):
                        if L % 2 == 0:
                            # both interiors internal (p0, q matched outside: each loses 2 edges) or one thread fully used (2 ways)
                            f1 = mu ** (-(L + L2)) * th ** (-(L + L2)) * (psi(a - 2) / psi(a)) * (psi(b - 2) / psi(b))
                            aff1 = [a - 2, b - 2]
                            f2 = 2 * mu ** (-(L + L2) - 2) * th ** (-(L + L2)) / psi(a) / psi(b)
                            for d in list(N0) + list(Nq): f2 *= r(d)
                            aff2 = list(N0) + list(Nq)
                            b1 = cs if min(aff1) <= 2 else D(1); b2 = cb(aff2)
                            val = (f1 * b1 + f2 * b2) / cs
                        else:
                            # p0, q same class, odd interiors: p0 matched into one thread and q into the other (2 ways)
                            f = 2 * mu ** (-(L + L2 + 2) // 1) * th ** (-(L + L2)) / psi(a) / psi(b)
                            # removed: both interiors + p0 + q  (L + L2 + 2 vertices = (L+L2+2)/2 pairs)
                            f = 2 * mu ** (-(L + L2 + 2)) * th ** (-(L + L2)) / psi(a) / psi(b)
                            for d in list(N0) + list(Nq): f *= r(d)
                            val = f * cb(list(N0) + list(Nq)) / cs
                        w = max(w, val)
                res.append((f"P6 parallel threads L={L},{L2} ends ({a},{b})", w))
# R3: bridge st, both sides even: h = r(ds) r(dt) h(S) h(T); one side exceptional, other side bound 1 (worst)
for ds in range(2, 7):
    for dt in range(2, 7):
        res.append((f"R3 even, one side exceptional, end degrees ({ds},{dt})", r(ds) * r(dt) * hE / cs))
# R6: 2-edge cut, S even with s1, s2 in different classes: pieces S, T (each end loses one edge) + both edges used
for ds in itertools.product(range(3, 6), repeat=2):
    for dtt in itertools.product(range(3, 6), repeat=2):
        base = r(ds[0]) * r(ds[1]) * r(dtt[0]) * r(dtt[1])
        # both-used term: remove s1,s2,t1,t2; their other neighbours drop (worst: high)
        f2 = mu ** -4
        for d in list(ds) + list(dtt): f2 /= psi(d)
        f2 *= th0 ** (sum(ds) + sum(dtt) - 4)
        res.append((f"R6 2-cut ends {ds}|{dtt}, one side exceptional", (base * hE + f2 * hE) / cs))
for name, v in res:
    if v > 1 or "P5" in name or ("P6" in name and v > 0.95): print(f"{'OK ' if v <= 1 else 'BAD'} {name}: {float(v):.5f}")
print("max over all listed rules:", float(max(v for _, v in res)))
