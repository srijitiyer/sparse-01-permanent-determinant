"""Checks that depend on the final exceptional set (E_general.pkl):
 (1) every exceptional graph satisfies the strong form pm <= mu^{2n} theta0^D (so Conjecture 2 survives it);
 (2) hE1 = max h over C1 exceptions, hE2 = max h over C2 exceptions;
 (3) bridge rule with one exceptional side S: r(deg_H(s)) * theta0 * h(S) <= target, for every possible end s;
 (4) 2-edge cut with one exceptional side;
 (5) L=2 thread with ends of degree 4: can an exceptional Z with large h be attached to {p0, q} by exactly 3 edges?
 (6) can an exceptional Z be a component of a child G - v - w in a graph of minimum degree >= 3?"""
import pickle, itertools
import networkx as nx
from decimal import Decimal as D, getcontext
from bplib import pm
from exactg import strong
getcontext().prec = 50
mu = D(24) ** (D(1) / D(14)); th = D(22) / D(25); th0 = D(108) ** (D(-1) / D(42)); cs = mu ** 2 / (3 * th ** 4)
def psi(d): return th ** (3 - d) if d <= 3 else th0 ** (3 - d)
def r(d): return th if d <= 3 else th0
E = pickle.load(open("E_general.pkl", "rb"))
def hv(X):
    n = X.number_of_nodes() // 2; P = mu ** (2 * n)
    for _, d in X.degree(): P *= psi(d)
    return D(pm(X)) / P
rows = []
for X in E:
    degs = [d for _, d in X.degree()]; cls = 1 if min(degs) <= 2 else 2
    rows.append((X, cls, hv(X), strong(pm(X), X.number_of_nodes() // 2, degs)))
print("(1) strong form holds for all exceptional graphs:", all(x[3] for x in rows), " |E| =", len(rows),
      " max order", max(x[0].number_of_nodes() for x in rows))
hE1 = max(x[2] for x in rows if x[1] == 1); hE2 = max([x[2] for x in rows if x[1] == 2] or [D(0)])
print(f"(2) hE1 = {float(hE1):.5f} (c* = {float(cs):.5f}),  hE2 = {float(hE2):.5f}")
# (3) bridge: H = S + bridge + T, |S| even. Parent target: c* if H has a vertex of degree <= 2 (always, if S has one besides s)
bad3 = []
for X, cls, h, _ in rows:
    for s in X:
        ds = X.degree(s) + 1
        if ds > 6: continue
        others_low = any(X.degree(v) <= 2 for v in X if v != s)
        target = cs if others_low else D(1)
        if r(ds) * th0 * h > target: bad3.append((X.number_of_nodes(), sorted(d for _, d in X.degree()), ds, float(r(ds) * th0 * h / target)))
print("(3) bridge configurations that do not close:", bad3[:10], len(bad3))
# (4) 2-edge cut, S even, ends s1, s2 in different classes; pieces S (s1,s2 lose an edge) and T (bound <= 1)
bad4 = []
for X, cls, h, _ in rows:
    if X.number_of_nodes() % 2: continue
    col = nx.bipartite.color(X)
    for s1, s2 in itertools.combinations(X.nodes(), 2):
        d1, d2 = X.degree(s1) + 1, X.degree(s2) + 1
        if max(d1, d2) > 6: continue
        base = r(d1) * r(d2) * th0 * th0 * h
        # both-cut-edges-used term: S - s1 - s2 exact, T - t1 - t2 bounded by 1 with worst ratio
        Sm = X.copy(); Sm.remove_nodes_from([s1, s2])
        n2 = Sm.number_of_nodes() // 2; P = mu ** (2 * n2)
        for _, d in Sm.degree(): P *= psi(d)
        if col[s1] != col[s2] and Sm.number_of_nodes() > 0:
            hS2 = D(pm(Sm)) / P
            # relative weight: Psi(Sm)/Psi(S-part in H) * (T-side: t1,t2 removed, worst high, their other nbrs high)
            wS = P / (mu ** (2 * (X.number_of_nodes() // 2)) * __import__("functools").reduce(lambda a, b: a * b, [psi(X.degree(v) + (1 if v in (s1, s2) else 0)) for v in X], D(1)))
            wT = mu ** -2 * th0 ** 2 * th0 ** 10          # t1, t2 of degree >= 4: 1/psi(4)^2 * theta0^(3+3) ... worst
            term2 = hS2 * wS * wT
        else: term2 = D(0)
        others_low = any(X.degree(v) <= 2 for v in X if v not in (s1, s2))
        target = cs if others_low else D(1)
        if base + term2 > target: bad4.append((X.number_of_nodes(), d1, d2, float((base + term2) / target)))
print("(4) 2-edge-cut configurations that do not close:", bad4[:10], len(bad4))
# (5) 3 attachments from p0 (class a) and q (class b) to Z, respecting C4-freeness
thr = (1 - mu ** -2 * th ** -2 * th0 ** 2 / cs) * cs / (mu ** -4 * th ** -2 * th0 ** 8)
bad5 = []
for X, cls, h, _ in rows:
    if h <= thr: continue
    col = nx.bipartite.color(X); dist = dict(nx.all_pairs_shortest_path_length(X))
    def maxatt(c):
        best = 0
        cand = [v for v in X if col[v] == c and X.degree(v) < 6]
        for k in range(len(cand), 0, -1):
            for S in itertools.combinations(cand, k):
                if all(dist[a][b] != 2 for a, b in itertools.combinations(S, 2)): return k
        return 0
    if maxatt(0) + maxatt(1) >= 3: bad5.append((X.number_of_nodes(), float(h)))
print(f"(5) threshold h = {float(thr):.5f}; exceptional graphs above it that admit 3 attachments: {bad5}")
# (6) Z component of G - v - w in a min-degree-3 graph: every vertex of degree <= 2 in Z needs one edge to {v, w}
bad6 = []
for X, cls, h, _ in rows:
    lowv = [v for v in X if X.degree(v) <= 2]
    if any(X.degree(v) <= 1 for v in X): continue          # would need two attachments -> triangle
    col = nx.bipartite.color(X); dist = dict(nx.all_pairs_shortest_path_length(X))
    ok6 = False
    for c in (0, 1):
        A = [v for v in lowv if col[v] == c]; B = [v for v in lowv if col[v] != c]
        # v attaches to A (all of them), w to B: pairwise not at distance 2, sizes <= 5
        if len(A) <= 5 and len(B) <= 5 and all(dist[a][b] != 2 for a, b in itertools.combinations(A, 2)) and all(dist[a][b] != 2 for a, b in itertools.combinations(B, 2)):
            ok6 = True
    if ok6: bad6.append((X.number_of_nodes(), sorted(d for _, d in X.degree())))
print("(6) exceptional graphs that could be a component of a min-degree-3 child:", bad6)
