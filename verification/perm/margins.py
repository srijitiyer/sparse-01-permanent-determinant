"""Rigorous (50-digit) check of every 'closes automatically' inequality in the proofs of Theorem S and Theorem C,
plus structural facts about the closed exceptional set E (E_closed2.pkl)."""
import pickle, itertools
from decimal import Decimal as mpf, getcontext
getcontext().prec = 50
class _MP:
    def nstr(self, x, k): return format(x, f".{k}g")
mp = _MP()
def power(a, b): return a ** b
import networkx as nx
from bplib import pm

mu = power(mpf(24), mpf(1) / 14); th = mpf(22) / 25; c = mu ** 2 / (3 * th ** 4)
E = pickle.load(open("E_closed2.pkl", "rb"))
def st(X): return X.number_of_nodes() // 2, sum(3 - d for _, d in X.degree())
hs = [(pm(X) / (mu ** (2 * st(X)[0]) * th ** st(X)[1]), st(X)[1], X.number_of_nodes()) for X in E]
hE = max(x[0] for x in hs)
print("c* =", mp.nstr(c, 12), " hE = max h over E =", mp.nstr(hE, 12), " |E| =", len(E))
print("deficiencies of E members:", sorted((x[1], x[2]) for x in hs))
checks = []
def chk(name, val, bound): checks.append((name, val, bound, val <= bound))
m2 = mu ** -2
# R1
chk("R1 d_y=2 non-exc child: F", m2 * th ** -2, mpf(1))
chk("R1 d_y=3, two exc comps", m2 * hE ** 2, c)
# R3 bridge
chk("R3 even, one side exc: theta^2 hE", th ** 2 * hE, mpf(1))
chk("R3 even, both non-exc: theta^2 c", th ** 2 * c, mpf(1))
for ds, dt in [(2, 2), (2, 3), (3, 3)]:
    chk(f"R3 odd d=({ds},{dt})", m2 * th ** (2 * (ds + dt) - 8) * hE ** ((ds - 1) + (dt - 1)), c)
# R2 odd threads
F = lambda L: mu ** (-(L + 1)) * th ** (3 - L)
chk("R2 L=1 both non-exc: 2F", 2 * F(1), mpf(1))
chk("R2 L=3 both non-exc: 2F", 2 * F(3), mpf(1))
chk("R2 L=3 one exc", F(3) * (hE + c), c)
for L in (5, 7, 9): chk(f"R2 L={L} both exc", 2 * F(L) * hE, c)
# R2 even threads
F1 = lambda L: mu ** (-L) * th ** (2 - L)
F2n = lambda L: mu ** (-L - 2) * th ** (4 - L)
F2a = lambda L: mu ** (-L - 2) * th ** (2 - L)
chk("R2 L=2 both non-exc", F1(2) + F2n(2), mpf(1))
chk("R2 L=2 C1 non-exc, C2 two comps one exc", F1(2) * c + F2n(2) * hE * c, c)
chk("R2 L=4 nonadj, C1 exc, C2 not both exc", F1(4) * hE + F2n(4) * hE * c, c)
chk("R2 L=4 nonadj, C1 non-exc", F1(4) * c + F2n(4) * hE ** 2, c)
chk("R2 L=4 adj, C1 non-exc, C2 exc", F1(4) * c + F2a(4) * hE, c)
chk("R2 L=4 adj, C1 exc, C2 non-exc", F1(4) * hE + F2a(4) * c, c)
for L in (6, 8, 10):
    chk(f"R2 L={L} nonadj worst", F1(L) * hE + F2n(L) * hE ** 2, c)
    chk(f"R2 L={L} adj worst", (F1(L) + F2a(L)) * hE, c)
# cycles C_{2m}, m >= 5 (C6, C8 are in E)
for m in range(5, 12): chk(f"cycle C{2*m}", 2 / (mu * th) ** (2 * m), c)
# Theorem C
chk("Thm C, 2-edge cut", th ** 4 * c ** 2 * (1 + mu ** -4), mpf(1))
chk("Thm C, vertex expansion (=1 exactly)", 3 * c * mu ** -2 * th ** 4, mpf(1) + mpf(10) ** -40)
ok = True
for name, v, b, good in checks:
    print(f"{'OK ' if good else 'FAIL'} {name}: {mp.nstr(v, 10)} <= {mp.nstr(b, 10)}  (margin {mp.nstr(b - v, 4)})")
    ok &= good
print("ALL MARGINS OK" if ok else "SOME MARGIN FAILS")
