"""For every T1/T2 single-C6 survivor, the thread rule applied to a thread inside the C6 (maximal path of degree-2 vertices
of the C6, with ends of degree >= 3).  Factor = sum of child factors (all children keep a degree-2 vertex -> bound c* =
target c*).  Padding dummies stand for outside vertices; padded hosts have their true degree, dummies count as degree 4."""
import sys, pickle
import networkx as nx
from decimal import Decimal as D, getcontext
getcontext().prec = 40
mu = D(24) ** (D(1) / D(14)); th = D(22) / D(25); th0 = D(108) ** (D(-1) / D(42))
def psi(d): return th ** (3 - d) if d <= 3 else th0 ** (3 - d)
def rr(d): return psi(d - 1) / psi(d)
def collect(script):
    src = open(script).read().replace("survivors.append((", "SURVH.append(H.copy()); survivors.append((").replace("survivors = []; tried = 0", "survivors = []; tried = 0; SURVH = []")
    ns = {"__name__": "x"}; exec(src.split('print(f"tried')[0], ns); return ns["SURVH"]
def deg(H, v): return 4 if v >= 2000 else H.degree(v)          # dummies: outside vertices, treated as high
def thread_factor(H, P, p0, q):
    L = len(P); f = D(0)
    if L % 2 == 0:
        f += mu ** -L * psi(2) ** -L * rr(deg(H, p0)) * rr(deg(H, q))
        g = mu ** -(L + 2) * psi(2) ** -L / (psi(deg(H, p0)) * psi(deg(H, q)))
        for e in (p0, q):
            for n in H[e]:
                if n not in P and n not in (p0, q): g *= rr(deg(H, n))
        f += g
    else:
        for e, o in ((p0, q), (q, p0)):
            g = mu ** -(L + 1) * psi(2) ** -L / psi(deg(H, e)) * rr(deg(H, o))
            for n in H[e]:
                if n not in P and n != o: g *= rr(deg(H, n))
            f += g
    return f
def internal_threads(H, C6nodes):
    out = []
    low = [v for v in C6nodes if H.degree(v) == 2]
    seen = set()
    for v in low:
        if v in seen: continue
        comp = nx.node_connected_component(H.subgraph(low), v); seen |= comp
        ends = [n for u in comp for n in H[u] if n not in comp]
        if len(ends) == 2 and ends[0] != ends[1]: out.append((sorted(comp), ends[0], ends[1]))
    return out
for script in ("t1c6_det.py", "t2c6_det.py"):
    S = collect(script); worst = D(0); none = 0
    for H in S:
        C6nodes = [v for v in H if v < 100]
        ths = internal_threads(H, C6nodes)
        if not ths: none += 1; continue
        best = min(thread_factor(H, set(P), p0, q) for P, p0, q in ths)
        worst = max(worst, best)
    print(f"{script}: {len(S)} survivors; best internal-thread factor, worst over survivors = {float(worst):.5f}; survivors with no internal thread: {none}")
