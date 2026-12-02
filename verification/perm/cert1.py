"""Rigorous local factors for graphs with a vertex of degree <= 2 (class C1, target c*) with arbitrary degrees.
Potential psi(d) = theta^{3-d} (d<=3), theta0^{3-d} (d>=4).  A child gets bound c* if some affected vertex is forced to
degree <= 2, else bound 1.  For each maximal thread (L, end degrees a,b, types of the other neighbours of the ends) we
report: S1 = single-level factor; S2 = two-level factor where used; Sx = factor when one child component is exceptional
(h <= hE = 1.1031) and the child is not connected (needs >= 2 components).  All values relative to c*."""
import itertools
from decimal import Decimal as D, getcontext
getcontext().prec = 50
mu = D(24) ** (D(1) / D(14)); th = D(22) / D(25); th0 = D(108) ** (D(-1) / D(42))
cs = mu ** 2 / (3 * th ** 4); hE = D("1.10310")
def psi(d): return th ** (3 - d) if d <= 3 else th0 ** (3 - d)
def r(d): return th if d <= 3 else th0
LOW, HIGH = 3, 4           # representative degrees of N-vertices (degree 2 behaves like LOW for r and forcing)
def cb(aff): return cs if any(d <= 3 for d in aff) else D(1)
def thread_children(L, a, b, N0, Nq, adj=False):
    """list of (ratio, bound, max_components) for the children of the thread reduction"""
    ch = []
    if L % 2:
        for (x, y, Nx) in ((a, b, N0), (b, a, Nq)):
            f = mu ** (-(L + 1)) * th ** (-L) / psi(x) * r(y)
            for d in Nx: f *= r(d)
            aff = list(Nx) + [y]
            ch.append((f, cb(aff), max(1, (x - 1 + 1) // 3)))
    else:
        f1 = mu ** (-L) * th ** (-L) * r(a) * r(b); ch.append((f1, cb([a, b]), 1))
        if adj: N0, Nq = N0[:-1], Nq[:-1]          # p0 ~ q: that edge is internal to the removed set
        f2 = mu ** (-L - 2) * th ** (-L) / psi(a) / psi(b)
        for d in list(N0) + list(Nq): f2 *= r(d)
        ch.append((f2, cb(list(N0) + list(Nq)), max(1, (len(N0) + len(Nq)) // 3)))
    return ch
def single(ch): return sum(f * bnd for f, bnd, _ in ch) / cs
def with_exc(ch):
    best = D(0)
    for i, (f, bnd, k) in enumerate(ch):
        if k < 2: continue
        val = f * hE + sum(g * bb for j, (g, bb, _) in enumerate(ch) if j != i)
        best = max(best, val / cs)
    return best
def two_level_T(L, N0, Nq):
    """(3,3)-threads of length 1 or 2: second level inside the child where an end became a degree-2 vertex whose two
    neighbours are N-vertices; that inner thread has ends of the N-degrees and its factor is bounded by the worst
    single-level factor for those end degrees (any further types)."""
    worst_inner = {}
    for x in (LOW, HIGH):
        for y in (LOW, HIGH):
            w = D(0)
            ex, ey = (3 if x == LOW else 4), (3 if y == LOW else 4)
            for M0 in itertools.product((LOW, HIGH), repeat=ex - 1):
                for Mq in itertools.product((LOW, HIGH), repeat=ey - 1):
                    w = max(w, single(thread_children(1, ex, ey, M0, Mq)))
            worst_inner[(x, y)] = min(w, D(1))     # never worse than the induction hypothesis (bound c*)
    if L == 1:
        fu = mu ** -2 * r(N0[0]) * r(N0[1])        # child H - x - u : y becomes degree 2 between Nq
        fy = mu ** -2 * r(Nq[0]) * r(Nq[1])
        return (fu * cs * worst_inner[tuple(sorted(Nq))] + fy * cs * worst_inner[tuple(sorted(N0))]) / cs
    else:                                           # L == 2: C1 = H - P: p0 between N0, q between Nq (both degree 2)
        f1 = mu ** -2
        inner = worst_inner[tuple(sorted(N0))]      # reduce p0's thread inside C1
        f2 = mu ** -4 * th ** -2
        for d in list(N0) + list(Nq): f2 *= r(d)
        return (f1 * cs * inner + f2 * cb(list(N0) + list(Nq))) / cs
rows = []
for L in range(1, 9):
    for a in range(3, 8):
        for b in range(a, 8):
            for adj in ([False, True] if (L % 2 == 0 and L >= 4) else [False]):
                w1 = D(0); w2 = D(0); wx = D(0); conf1 = None
                for N0 in itertools.product((LOW, HIGH), repeat=a - 1):
                    for Nq in itertools.product((LOW, HIGH), repeat=b - 1):
                        ch = thread_children(L, a, b, N0, Nq, adj)
                        s = single(ch)
                        if s > 1 and a == 3 and b == 3 and L in (1, 2) and not adj:
                            s2 = two_level_T(L, N0, Nq)
                        else: s2 = s
                        if s > w1: w1, conf1 = s, (N0, Nq)
                        w2 = max(w2, s2); wx = max(wx, with_exc(ch))
                rows.append((L, a, b, adj, w1, w2, wx, conf1))
bad = [x for x in rows if x[5] > 1 or x[6] > 1]
for (L, a, b, adj, w1, w2, wx, conf) in rows:
    if L <= 4 and b <= 5:
        print(f"L={L} ends=({a},{b}){' adj' if adj else ''}: single {float(w1):.5f}  certified {float(w2):.5f}  one-exc-component {float(wx):.5f}")
print("configurations with certified factor > 1 or exceptional-component factor > 1:", [(x[0], x[1], x[2], x[3], round(float(x[5]), 4), round(float(x[6]), 4)) for x in bad])
for dy in range(2, 8):
    w = D(0)
    for Ny in itertools.product((LOW, HIGH), repeat=dy - 1):
        f = mu ** -2 / (psi(1) * psi(dy))
        for d in Ny: f *= r(d)
        k = max(1, (dy - 1) // 3)
        w = max(w, f * (cb(list(Ny)) if k == 1 else hE) / cs)
    print(f"leaf with neighbour of degree {dy}: factor (incl. exceptional component where possible) {float(w):.5f}")
