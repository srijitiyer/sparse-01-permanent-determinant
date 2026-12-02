"""Independent re-derivation of local factors Psi(child)/Psi(H) from explicit local graphs.
A local configuration is a graph Lg on labelled vertices with prescribed H-degrees (deg_H >= deg_Lg); every vertex that
gets deleted must have its full H-neighbourhood inside Lg.  ratio(S) = Psi(H - S)/Psi(H)."""
import itertools
from decimal import Decimal as D, getcontext
getcontext().prec = 60
MU = D(24) ** (D(1) / D(14))
TH = D(22) / D(25)
TH0 = D(108) ** (D(-1) / D(42))
CS = MU ** 2 / (3 * TH ** 4)


def psi(d):
    return TH ** (3 - d) if d <= 3 else TH0 ** (3 - d)


class Local:
    def __init__(self):
        self.adj = {}
        self.deg = {}

    def v(self, name, degH):
        self.adj.setdefault(name, set())
        self.deg[name] = degH

    def e(self, a, b):
        self.adj[a].add(b)
        self.adj[b].add(a)

    def check(self, S):
        for s in S:
            assert len(self.adj[s]) == self.deg[s], ("deleted vertex needs full nbhd", s)
        for x in self.adj:
            assert len(self.adj[x]) <= self.deg[x], x

    def ratio(self, S, extra_low=False):
        """returns (Psi ratio, forced-low flag, new degree map of touched vertices)"""
        S = set(S)
        self.check(S)
        r = MU ** (-len(S))
        for s in S:
            r /= psi(self.deg[s])
        low = extra_low
        newdeg = {}
        for x in self.adj:
            if x in S:
                continue
            k = len(self.adj[x] & S)
            if k:
                nd = self.deg[x] - k
                r *= psi(nd) / psi(self.deg[x])
                newdeg[x] = nd
                if nd <= 2:
                    low = True
        return r, low, newdeg


def bound(low):
    return CS if low else D(1)


def thread_local(L, N0deg, Nqdeg, adj_ends=False):
    """thread p0 - t1..tL - q; p0 has other nbrs with H-degrees N0deg, q has Nqdeg.
    if adj_ends: p0 ~ q directly (L even >= 4), counted among the other nbrs."""
    G = Local()
    a = len(N0deg) + 1 + (1 if adj_ends else 0)
    b = len(Nqdeg) + 1 + (1 if adj_ends else 0)
    G.v("p0", a)
    G.v("q", b)
    ts = [f"t{i}" for i in range(1, L + 1)]
    for t in ts:
        G.v(t, 2)
    path = ["p0"] + ts + ["q"]
    for x, y in zip(path, path[1:]):
        G.e(x, y)
    if adj_ends:
        G.e("p0", "q")
    for i, d in enumerate(N0deg):
        G.v(f"u{i}", d)
        G.e("p0", f"u{i}")
    for i, d in enumerate(Nqdeg):
        G.v(f"w{i}", d)
        G.e("q", f"w{i}")
    return G, ts


def thread_children(L, N0deg, Nqdeg, adj_ends=False):
    G, ts = thread_local(L, N0deg, Nqdeg, adj_ends)
    if L % 2:
        sets = [ts + ["p0"], ts + ["q"]]
    else:
        sets = [ts, ts + ["p0", "q"]]
    out = []
    for S in sets:
        r, low, nd = G.ratio(S)
        out.append((r, low, S))
    return out


def one_level(L, N0deg, Nqdeg, adj_ends=False):
    return sum(r * bound(low) for r, low, _ in thread_children(L, N0deg, Nqdeg, adj_ends)) / CS


if __name__ == "__main__":
    print("constants: mu", MU, "\n theta0", TH0, "\n c*", CS)
    # spot entries
    print("L=1 ends(3,3) N0=(3,3) Nq=(4,4):", one_level(1, (3, 3), (4, 4)))
    print("L=1 ends(3,3) N0=(2,2) Nq=(4,4):", one_level(1, (2, 2), (4, 4)))
    print("L=1 ends(3,3) all high:", one_level(1, (4, 4), (4, 4)))
    print("L=2 ends(3,3) all high:", one_level(2, (4, 4), (4, 4)))
    # worst one-level per (L, a, b) over neighbour degrees in {2,3,4,5,6}
    for L in range(1, 7):
        for a in range(3, 7):
            for b in range(a, 7):
                for adj in ([False, True] if (L % 2 == 0 and L >= 4) else [False]):
                    w = D(0); arg = None
                    na = a - 1 - (1 if adj else 0); nb = b - 1 - (1 if adj else 0)
                    for N0 in itertools.combinations_with_replacement((2, 3, 4, 5, 6), na):
                        for Nq in itertools.combinations_with_replacement((2, 3, 4, 5, 6), nb):
                            v = one_level(L, N0, Nq, adj)
                            if v > w: w, arg = v, (N0, Nq)
                    if L <= 4 and b <= 5:
                        print(f"L={L} ends=({a},{b}){' adj' if adj else ''}: worst one-level {float(w):.6f} at {arg}")
