"""Validation of the structural lemmas of grand_sumD on concrete T1 configurations (sanity check, not a proof).

H = {x, p, q, w0, w1} + pieces.  x ~ p, q;  q ~ x, w0, w1;  p ~ x and exactly two piece rows (u0, u1);
w0, w1 ~ chosen piece columns.  Pieces: K2, C6, theta (both orientations), the spider theta - (row hub)
(so that w0 or w1 can be the hub of a theta), members with h <= 1 (E05, E07, E09, E11, E16), short paths,
and small random connected bipartite graphs.  Attachments are random, biased towards the patterns that
make components with b > 1 (K2 at a degree-2 u, theta (1,3) with p at the hub, theta main with w as hub).

Filters (the standing hypotheses of C1T1ResD, minus the frames): balanced, connected, no cut vertex,
minimum degree >= 2, no containment, no P4* in either orientation (admitted member cut off by 2 or 3
edges, outside endpoints of degree >= 3, at most 3 of them for C6 and 2 otherwise), at least three of
u0, u1, w0, w1 of degree >= 4, H and both children not member parts, H not C8 / E10 (former members:
not needed for the bound), and no grandchild a member part (the frames: t1frames.py).

For each child whose inner neighbours are both high it computes S = b'(G_a) + b'(G_b) exactly and checks
  Lemma C  (a u lies in a side of at most one grandchild),
  Lemma D  (every component has b <= 1.0591),
  Lemma E  (a side with b > 1 has a row of H-degree <= 2),
  Lemma F  (a main component with b > 1 is theta; its rows other than w' have degree <= 2 in it),
  Lemma G  (a side of G_a with b > 1 forces b(main of G_b) <= 0.9425),
  the case bounds (alpha1 2.0633, alpha2/gamma1 2.0591, gamma2 1.9965, gamma2' 2.0642) and S <= 2.07,
and the exact T1 certificate value  [min(c* Psi(X1), sum) + min(c* Psi(X2), sum)] / (c* Psi(H)).

Usage: python3 t1configs.py [seconds=240] [seed=1]
"""
import sys, time, random, itertools, collections
import networkx as nx
import os as _os; _LS = _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__)))  # this folder: det/lean_support
sys.path.insert(0, _os.path.join(_LS, "..", "t1gap_det"))
from common_det import E, member_index, HE, hval, Psi, cs, containment, det_abs, NAMES
from decimal import Decimal as D

BUDGET = float(sys.argv[1]) if len(sys.argv) > 1 else 240.0
SEED = int(sys.argv[2]) if len(sys.argv) > 2 else 1
rng = random.Random(SEED)
K2B = D("1.0591"); M2B = D("0.9425"); SSTAR = D("2.07")

# ---------------------------------------------------------------- pieces (rows, cols, edges as (r, c))
def mat_piece(Mx, tr=False):
    if tr: Mx = [list(r) for r in zip(*Mx)]
    n = len(Mx); m = len(Mx[0])
    return (n, m, [(i, j) for i in range(n) for j in range(m) if Mx[i][j]])
MATS = {
 "E02": [[1,1,0],[1,0,1],[0,1,1]],
 "E03": [[1,1,0,0],[1,0,1,0],[1,0,0,1],[0,1,1,1]],
 "E05": [[1,1,0,0],[1,0,1,0],[1,0,0,1],[0,1,0,1]],
 "E07": [[1,1,0,0,0],[1,0,1,1,0],[1,0,0,0,1],[0,1,1,0,1],[0,1,0,1,0]],
 "E16": [[1,1,1,0,0],[1,0,0,1,0],[0,1,0,0,1],[0,0,1,1,0],[1,0,1,0,1]],
 "E09": [[1,1,1,0,0,0],[1,0,0,1,0,0],[1,0,0,0,1,0],[0,1,0,0,0,1],[0,0,1,0,0,1],[0,0,0,1,1,0]],
 "E11": [[1,1,1,0,0,0],[1,0,0,1,1,0],[1,0,0,0,0,1],[0,1,0,1,0,0],[0,1,0,0,1,0],[0,0,1,0,0,1]],
}
PIECES = {"K2": (1, 1, [(0, 0)]), "Pcrc": (1, 2, [(0, 0), (0, 1)]), "Prcr": (2, 1, [(0, 0), (1, 0)]),
          "spider": (3, 4, [(0, 0), (0, 1), (1, 0), (1, 2), (2, 0), (2, 3)])}   # theta - row hub; hub ~ cols 1,2,3
for k, Mx in MATS.items():
    PIECES[k] = mat_piece(Mx); PIECES[k + "T"] = mat_piece(Mx, True)
THETA_HUB = {"E03": (3, (1, 2, 3)), "E03T": (0, (0, 1, 2))}   # row hub and its three neighbours

def rand_piece():
    nr = rng.randint(1, 4); nc = rng.randint(1, 4)
    while True:
        ed = [(i, j) for i in range(nr) for j in range(nc) if rng.random() < 0.5]
        g = nx.Graph(); g.add_nodes_from([("r", i) for i in range(nr)] + [("c", j) for j in range(nc)])
        g.add_edges_from((("r", i), ("c", j)) for i, j in ed)
        if nx.is_connected(g): return (nr, nc, ed)

WEIGHTS = [("K2", 6), ("E03", 6), ("E03T", 6), ("spider", 5), ("E02", 2), ("E02T", 2), ("E05", 1), ("E05T", 1),
           ("E09", 1), ("E09T", 1), ("E07", 1), ("E16", 1), ("E11", 1), ("Pcrc", 2), ("Prcr", 2), ("rand", 5)]
NAMESW = [k for k, w in WEIGHTS for _ in range(w)]

def subset(n, p=0.4, nonempty=False):
    while True:
        s = tuple(i for i in range(n) if rng.random() < p)
        if s or not nonempty: return s

def filler(diff):
    """a piece with (#cols - #rows) = diff"""
    if diff == 1 and rng.random() < 0.5: return ("Pcrc", PIECES["Pcrc"])
    if diff == -1 and rng.random() < 0.5: return ("Prcr", PIECES["Prcr"])
    if diff == 1 and rng.random() < 0.5: return ("spider", PIECES["spider"])
    for _ in range(200):
        nr = rng.randint(1, 4); nc = nr + diff
        if not 1 <= nc <= 5: continue
        ed = [(i, j) for i in range(nr) for j in range(nc) if rng.random() < 0.55]
        g = nx.Graph(); g.add_nodes_from([("r", i) for i in range(nr)] + [("c", j) for j in range(nc)])
        g.add_edges_from((("r", i), ("c", j)) for i, j in ed)
        if nx.is_connected(g): return ("rand", (nr, nc, ed))
    return None

def config():
    k = rng.choice([1, 2, 2, 3, 3])
    pcs = []
    for _ in range(k):
        nm = rng.choice(NAMESW)
        pcs.append((nm, rand_piece() if nm == "rand" else PIECES[nm]))
    diff = 1 - sum(nc - nr for _, (nr, nc, _) in pcs)          # need sum(cols - rows) = 1
    if diff != 0:
        if abs(diff) > 3: return None
        f = filler(diff)
        if f is None: return None
        pcs.append(f)
    # the two u's: choose rows of pieces
    allrows = [(a, i) for a, (_, (nr, nc, ed)) in enumerate(pcs) for i in range(nr)]
    if len(allrows) < 2: return None
    us = rng.sample(allrows, 2)
    att = []
    for a, (nm, (nr, nc, ed)) in enumerate(pcs):
        hasu = any(b == a for b, _ in us)
        while True:                                  # attached to at least two of p, w0, w1
            w0 = subset(nc); w1 = subset(nc)
            if hasu + (len(w0) > 0) + (len(w1) > 0) >= 2: break
        r = rng.random()
        if nm in THETA_HUB and r < 0.5:            # theta (1,3): p at the hub, a w at the hub's neighbours
            hub, nb = THETA_HUB[nm]
            if rng.random() < 0.5: w0, w1 = nb, ()
            else: w0, w1 = (), nb
        elif nm == "spider" and r < 0.6:           # a w becomes the hub of a theta
            if rng.random() < 0.5: w1 = (1, 2, 3); w0 = subset(nc)
            else: w0 = (1, 2, 3); w1 = subset(nc)
        elif nm == "K2" and r < 0.6:
            if rng.random() < 0.5: w0, w1 = (0,), ()
            else: w0, w1 = (), (0,)
        att.append((w0, w1))
    # bias: put a theta's hub among the u's
    for a, (nm, _) in enumerate(pcs):
        if nm in THETA_HUB and att[a][0] in ((1, 2, 3), (0, 1, 2)) or nm in THETA_HUB and att[a][1] in ((1, 2, 3), (0, 1, 2)):
            if rng.random() < 0.7 and (a, THETA_HUB[nm][0]) not in us:
                us[rng.randrange(2)] = (a, THETA_HUB[nm][0])
    if us[0] == us[1]: return None
    H = nx.Graph()
    H.add_edges_from([("x", "p"), ("x", "q"), ("w0", "q"), ("w1", "q")])
    for a, (nm, (nr, nc, ed)) in enumerate(pcs):
        for i in range(nr): H.add_node(("r", a, i))
        for j in range(nc): H.add_node(("c", a, j))
        H.add_edges_from((("r", a, i), ("c", a, j)) for i, j in ed)
        w0, w1 = att[a]
        H.add_edges_from(("w0", ("c", a, j)) for j in w0)
        H.add_edges_from(("w1", ("c", a, j)) for j in w1)
    U = [("r",) + u for u in us]
    H.add_edges_from((u, "p") for u in U)
    return H, U, pcs

# ---------------------------------------------------------------- rules
ROWS = lambda H: {v for v in H if v in ("x", "w0", "w1") or (isinstance(v, tuple) and v[0] == "r")}
def p4star(H):
    deg = dict(H.degree()); edges = [tuple(sorted(e, key=str)) for e in H.edges()]
    cuts = set()
    for i, e1 in enumerate(edges):
        G1 = H.copy(); G1.remove_edge(*e1)
        for b in nx.bridges(G1): cuts.add(frozenset([e1, tuple(sorted(b, key=str))]))
        for e2 in edges[i + 1:]:
            G2 = G1.copy(); G2.remove_edge(*e2)
            for b in nx.bridges(G2): cuts.add(frozenset([e1, e2, tuple(sorted(b, key=str))]))
    seen = set()
    for F in cuts:
        G = H.copy(); G.remove_edges_from(F)
        for comp in nx.connected_components(G):
            Z = frozenset(comp)
            if Z in seen or len(Z) == H.number_of_nodes(): continue
            seen.add(Z)
            cut = [(a, b) for a, b in H.edges() if (a in Z) != (b in Z)]
            if len(cut) not in (2, 3): continue
            i = member_index(H.subgraph(Z))
            if i is None or i in (0, 2): continue
            outs = {a if a not in Z else b for a, b in cut}
            if any(deg[o] < 3 for o in outs): continue
            if len(outs) > (3 if i == 1 else 2): continue
            return True
    return False

def bcomp(K):
    i = member_index(K)
    if i is not None: return HE[i], i
    return (cs if min(d for _, d in K.degree()) <= 2 else D(1)), None

def grandchild(H, dele):
    G = H.copy(); G.remove_nodes_from(dele)
    comps = [G.subgraph(c).copy() for c in nx.connected_components(G)]
    return G, [(K, *bcomp(K)) for K in comps]

def bprime(comps):
    v = D(1)
    for _, b, _ in comps: v *= b
    return v

stats = collections.Counter(); worst = {}; worstT = (D(0), None); fails = []
def note(key, val, info):
    if key not in worst or val > worst[key][0]: worst[key] = (val, info)

def analyse_child(H, deg, wa, wb, U):
    """child H - x - p with grandchildren G_wa, G_wb (wa, wb high, at most one u low)."""
    Ga, ca = grandchild(H, ["x", "p", "q", wa]); Gb, cb = grandchild(H, ["x", "p", "q", wb])
    res = {}
    for (G, comps, w, wo) in ((Ga, ca, wa, wb), (Gb, cb, wb, wa)):
        for K, b, i in comps:
            if b > K2B: fails.append(("D", b, NAMES.get(i)))
            side = wo not in K
            if b > 1: stats[("side " if side else "main ") + str(NAMES.get(i)) + " b>1"] += 1
            if side and b > 1:
                if not any(deg[z] <= 2 for z in K if z in ROWSET): fails.append(("E", NAMES.get(i)))
            if not side and b > 1:
                if i != 3: fails.append(("F-not-theta", NAMES.get(i)))
                elif any(K.degree(z) > 2 for z in K if z in ROWSET and z != wo): fails.append(("F-rows",))
    sideU = {}
    for tag, comps, wo in (("a", ca, wb), ("b", cb, wa)):
        for K, b, i in comps:
            if wo not in K:
                for u in U:
                    if u in K: sideU.setdefault(u, []).append(tag)
    if any(len(v) > 1 for v in sideU.values()): fails.append(("C",))
    # Lemma G
    for (comps, wo, other, owo) in ((ca, wb, cb, wa), (cb, wa, ca, wb)):
        if any(wo not in K and b > 1 for K, b, _ in comps):
            mainb = [b for K, b, _ in other if owo in K][0]
            if mainb > M2B: fails.append(("G", mainb))
    S = bprime(ca) + bprime(cb)
    conn_a = len(ca) == 1; conn_b = len(cb) == 1
    if conn_a or conn_b:
        case = "alpha"; bound = K2B ** 3 + D("0.8753")
    else:
        sa = [b for K, b, _ in ca if wb not in K]; sb = [b for K, b, _ in cb if wa not in K]
        if len(sa) != 1 or len(sb) != 1: fails.append(("gamma-structure", len(sa), len(sb)))
        hiA = any(b > 1 for b in sa); hiB = any(b > 1 for b in sb)
        case = "gamma2" if hiA and hiB else ("gamma2'" if hiA or hiB else "gamma1")
        bound = {"gamma2": 2 * K2B * M2B, "gamma2'": K2B ** 2 + M2B, "gamma1": K2B + 1}[case]
    if S > bound: fails.append(("case-bound", case, S, bound))
    if S > SSTAR: fails.append(("S>2.07", S))
    n_hi = sum(1 for G in (ca, cb) for K, b, _ in G if b > 1)
    return S, case, n_hi, ca, cb

t0 = time.time(); ROWSET = set()
while time.time() - t0 < BUDGET:
    c = config()
    stats["generated"] += 1
    if c is None: continue
    H, U, pcs = c
    ROWSET = ROWS(H)
    if len(ROWSET) != H.number_of_nodes() - len(ROWSET): continue
    stats["balanced"] += 1
    deg = dict(H.degree())
    if min(deg.values()) < 2 or not nx.is_connected(H): continue
    if len(list(nx.articulation_points(H))) > 0: continue
    if containment(H) is not None: continue
    hiU = [deg[u] >= 4 for u in U]; hiW = [deg["w0"] >= 4, deg["w1"] >= 4]
    if sum(hiU) + sum(hiW) < 3: continue
    stats["pre"] += 1
    if member_index(H) is not None: continue
    X1 = H.copy(); X1.remove_nodes_from(["x", "p"]); X2 = H.copy(); X2.remove_nodes_from(["x", "q"])
    if member_index(X1) is not None or member_index(X2) is not None: continue
    frame = False
    for dele in (["x", "p", "q", "w0"], ["x", "p", "q", "w1"], ["x", "p", "q", U[0]], ["x", "p", "q", U[1]]):
        G = H.copy(); G.remove_nodes_from(dele)
        if nx.is_connected(G) and member_index(G) is not None: frame = True
    if frame: stats["frame"] += 1; continue
    if p4star(H): stats["p4star"] += 1; continue
    stats["valid"] += 1
    PH = Psi(H); T = D(0); rec = []
    for (X, inner, outer) in ((X1, ["w0", "w1"], U), (X2, U, ["w0", "w1"])):
        bX = bprime([(K, *bcomp(K)) for K in (X.subgraph(cc).copy() for cc in nx.connected_components(X))])
        fX = bX * Psi(X)
        GA = H.copy(); GA.remove_nodes_from(["x", "p", "q", inner[0]]); GB = H.copy(); GB.remove_nodes_from(["x", "p", "q", inner[1]])
        _, cA = grandchild(H, ["x", "p", "q", inner[0]]); _, cB = grandchild(H, ["x", "p", "q", inner[1]])
        g = bprime(cA) * Psi(GA) + bprime(cB) * Psi(GB)
        T += min(fX, g)
        if deg[inner[0]] >= 4 and deg[inner[1]] >= 4:
            if inner == ["w0", "w1"]: S, case, nhi, ca, cb = analyse_child(H, deg, "w0", "w1", U)
            else:
                # the other child: exchange the roles of p and q (relabel)
                Hs = nx.relabel_nodes(H, {"p": "q", "q": "p", U[0]: "w0", U[1]: "w1", "w0": U[0], "w1": U[1]})
                S, case, nhi, ca, cb = analyse_child(Hs, dict(Hs.degree()), "w0", "w1", [U[0], U[1]])
            stats["case " + case] += 1
            note(case, S, (sorted(NAMES.get(i) or "-" for _, _, i in ca), sorted(NAMES.get(i) or "-" for _, _, i in cb), nhi))
            if nhi >= 2: stats["children with >= 2 components b > 1"] += 1
    T /= cs * PH
    if T > worstT[0]: worstT = (T, [nm for nm, _ in pcs])
    hdet = D(det_abs(H)) / PH / cs
    if hdet > 1: fails.append(("H exceptional", hdet))

print(f"time {time.time() - t0:.0f}s seed {SEED}")
for k, v in stats.items(): print(f"  {k}: {v}")
print("worst S per case:")
for k, (v, info) in sorted(worst.items()): print(f"  {k:8s} {float(v):.6f}  {info}")
print(f"worst T1 certificate (relative to c* Psi): {float(worstT[0]):.6f}  pieces {worstT[1]}")
print(f"lemma failures: {len(fails)}  {fails[:10]}")
