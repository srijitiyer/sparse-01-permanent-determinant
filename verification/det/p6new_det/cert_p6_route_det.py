"""NEW rule P6 (Lean route ABWStepP6Res) in the DETERMINANT setting (4-cycles allowed).

p0, q are joined by J+1 >= 2 threads of interior length exactly 2; P = p0 s0 t0 q is one of them.
Thread identity (Laplace along s0, then the forced column t0):  det H = +-det X1 +- det X2, so
    |det H| <= |det X1| + |det X2|,   X1 = H - s0 - t0,   X2 = X1 - p0 - q.
 * X1 is connected (the other J threads join p0, q) and keeps their degree-2 vertices: bound c*, or X1 in E_det and
   H is an L = 2 thread frame (checked exactly below, and in closure_det2).
 * X2 = J copies of K2 (exact: each costs mu^-2 theta^-2 including h(K2)) plus R.  p0 ~/~ q (else N(s0) = {p0,t0}
   is contained in N(q): R-subset).  Every component W of R attaches to p0 AND q (else C1), and contributes
       c(W) = b(W) * prod_{attachment vertices w} r(deg_H w),   b(W) = h(W) for members, <= 1 otherwise.
   Non-members: c(W) <= theta0^k (k = number of attachment edges); with an attachment of degree <= 3 (drops to <= 2)
   W is in C1 or a member, so c(W) <= c* theta theta0^(k-1).  Members: c(W) computed EXACTLY for every attachment
   pattern (A from p0, B from q) that no earlier rule pre-empts (P1, P3, C1, R-subset, P5, P4* on W itself).
 * ratio = f1 + f2 / c*,  f1 = mu^-2 theta^-2 r(a) r(b),  f2 = mu^-4 theta^-2 /(psi(a) psi(b)) (mu^-2 theta^-2)^J prod c(W),
   a = J+1+sum k_a, b = J+1+sum k_b.  With a, b >= 3:  f2 = base(J) prod g(W),  g(W) = c(W) theta0^{k(W)}.
 * Configuration-level P4*: J = 1 and <= 3 edges leave the thread C6 {p0,q,s0,t0,s1,t1}, every outside end of degree >= 3
   (C6 allows 3 ends); J = 2 and 2 edges leave the thread theta(3,3,3) (2 ends of degree >= 3)."""
import itertools, pickle, sys, collections, random, time
import networkx as nx
from decimal import Decimal as D, getcontext
import os; RUNS = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
import os; PERM = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "perm")
sys.path.insert(0, PERM); sys.path.insert(0, RUNS); sys.path.insert(0, RUNS + "/p6new_det")
from detexh import det_bip
from detcol import det_any
from containment import has_containment
from p6pred import threads
getcontext().prec = 40
mu = D(24) ** (D(1) / D(14)); th = D(22) / D(25); th0 = D(108) ** (D(-1) / D(42)); cs = mu ** 2 / (3 * th ** 4)
def psi(d): return th ** (3 - d) if d <= 3 else th0 ** (3 - d)
def r(d): return th if d <= 3 else th0
def Psi(G):
    P = mu ** G.number_of_nodes()
    for _, d in G.degree(): P *= psi(d)
    return P
def hv(X): return D(det_bip(X)) / Psi(X)
E = [nx.convert_node_labels_to_integers(X) for X in pickle.load(open(RUNS + "/E_det.pkl", "rb"))]
def name(X):
    ds = sorted(d for _, d in X.degree())
    known = {(1, 1): "K2", (2,) * 6: "C6", (1,) + (2,) * 6 + (3,): "M8", (2,) * 6 + (3, 3): "theta333",
             (2,) * 8 + (4, 4): "theta3333"}
    nm = known.get(tuple(ds))
    if nm: return nm
    i = next(j for j, Y in enumerate(E) if nx.is_isomorphic(X, Y))
    return "E%d(%d,%s)" % (i, X.number_of_nodes(), "C4" if any(len(set(X[a]) & set(X[b])) > 1 for u in X
                                                                for a, b in itertools.combinations(list(X[u]), 2)) else "noC4")
NAMES = [name(X) for X in E]; H_E = [hv(X) for X in E]
iso_E = lambda G: any(G.number_of_nodes() == X.number_of_nodes() and nx.is_isomorphic(G, X) for X in E)
THR = 10 ** 6
t0 = time.time()

# ---------------------------------------------------------------- 0. the identity, on random P6 graphs (sanity)
random.seed(1); bad = 0; tested = 0
for trial in range(3000):
    nL = random.randint(2, 6); G = nx.Graph()
    Lv = list(range(nL)); Rv = list(range(100, 100 + nL))
    for u in Lv:
        for w in Rv:
            if random.random() < 0.4: G.add_edge(u, w)
    p0, q = Lv[0], Rv[0]
    if G.has_edge(p0, q): G.remove_edge(p0, q)
    nth = random.randint(2, 3); nxt = 500
    for _ in range(nth):
        G.add_edges_from([(p0, nxt), (nxt, nxt + 1), (nxt + 1, q)]); nxt += 2   # p0 - s - t - q
    G.add_nodes_from(Lv + Rv)
    s0, t_0 = 500, 501
    X1 = G.copy(); X1.remove_nodes_from([s0, t_0]); X2 = X1.copy(); X2.remove_nodes_from([p0, q])
    # determinant with rows = side of p0 (L and the t's) -- use explicit matrices for a sign-free check
    rows = sorted(v for v in G if (v < 100) or (v >= 500 and (v - 500) % 2 == 1))
    cols = sorted(v for v in G if v not in rows)
    if len(rows) != len(cols): continue
    def detm(Gr, rw, cl):                         # signed integer determinant (fraction-free elimination)
        n = len(rw)
        if n == 0: return 1
        M = [[1 if Gr.has_edge(a, b) else 0 for b in cl] for a in rw]; sign = 1; prev = 1
        for k_ in range(n - 1):
            if M[k_][k_] == 0:
                sw = next((i for i in range(k_ + 1, n) if M[i][k_] != 0), None)
                if sw is None: return 0
                M[k_], M[sw] = M[sw], M[k_]; sign = -sign
            for i in range(k_ + 1, n):
                for j in range(k_ + 1, n):
                    M[i][j] = (M[i][j] * M[k_][k_] - M[i][k_] * M[k_][j]) // prev
            prev = M[k_][k_]
        return sign * M[n - 1][n - 1]
    dH = detm(G, rows, cols)
    d1 = detm(X1, [v for v in rows if v in X1], [v for v in cols if v in X1])
    d2 = detm(X2, [v for v in rows if v in X2], [v for v in cols if v in X2])
    tested += 1
    if abs(dH) > abs(d1) + abs(d2) or not (dH in (d1 + d2, d1 - d2, -d1 + d2, -d1 - d2)): bad += 1
print(f"[0] identity det H = +-det X1 +- det X2 on {tested} random P6 graphs: {bad} failures", flush=True)

# ---------------------------------------------------------------- 1. member components of R: exact attachment patterns
pats = []; pre = collections.Counter(); npat = 0
for idx, W in enumerate(E):
    nm = NAMES[idx]
    if nm == "K2": continue                       # a K2 component of R is another length-2 thread (counted in J)
    col = nx.bipartite.color(W); N = W.number_of_nodes()
    for c in (0, 1):                              # p0 attaches to colour class c of W, q to class 1-c
        Xc = [v for v in W if col[v] == c]; Yc = [v for v in W if col[v] != c]
        for ka in range(1, len(Xc) + 1):
            for A in itertools.combinations(Xc, ka):
                for kb in range(1, len(Yc) + 1):
                    for B in itertools.combinations(Yc, kb):
                        npat += 1
                        L = W.copy(); p0, q = N, N + 1
                        L.add_edges_from([(p0, a) for a in A] + [(q, b) for b in B])
                        L.add_edges_from([(p0, N + 2), (N + 2, N + 3), (N + 3, q), (p0, N + 4), (N + 4, N + 5), (N + 5, q)])
                        if any(L.degree(w) == 1 for w in W): pre["P1 leaf"] += 1; continue
                        if ka + kb <= 3 and nm != "M8": pre["P4* on the member"] += 1; continue
                        Lp = L.copy(); Lp.add_edges_from([(p0, THR), (q, THR + 1)])
                        if has_containment(Lp, THR): pre["R-subset"] += 1; continue
                        if nx.has_bridges(L): pre["P3 bridge"] += 1; continue
                        if any(True for _ in nx.articulation_points(L)): pre["C1 cut vertex"] += 1; continue
                        if any(e[0] == e[1] for e, n in threads(Lp)): pre["P5 loop"] += 1; continue
                        cW = H_E[idx]
                        for w in A + B: cW *= r(W.degree(w) + 1)
                        mindeg = min(W.degree(w) + 1 for w in A + B)
                        pats.append(dict(idx=idx, name=nm, ka=ka, kb=kb, c=cW, g=cW * th0 ** (ka + kb), A=A, B=B, mindeg=mindeg))
print(f"[1] member attachment patterns: {npat}; pre-empted {dict(pre)}; surviving {len(pats)} ({time.time()-t0:.0f}s)", flush=True)
bymem = collections.defaultdict(list)
for p in pats: bymem[p["name"]].append(p)
for nm in NAMES:
    if nm in bymem:
        P_ = bymem[nm]; kmin = min(p["ka"] + p["kb"] for p in P_); gm = max(p["g"] for p in P_)
        print(f"     {nm:18s} h={float(H_E[NAMES.index(nm)]):.5f}: {len(P_):6d} patterns, fewest edges {kmin}, max g = c*theta0^k = {float(gm):.5f}")
    elif nm != "K2":
        print(f"     {nm:18s} h={float(H_E[NAMES.index(nm)]):.5f}: no surviving pattern")

# ---------------------------------------------------------------- 2. the margin
def ratio(J, ka, kb, cprod):
    a = J + 1 + ka; b = J + 1 + kb
    f1 = mu ** -2 * th ** -2 * r(a) * r(b)
    f2 = mu ** -4 * th ** -2 / (psi(a) * psi(b)) * (mu ** -2 * th ** -2) ** J * cprod
    return f1 + f2 / cs
def base(J): return mu ** -4 * th ** -2 * (mu ** -2 * th ** -2) ** J * th0 ** (2 * J - 4)
JMAX, KMAX = 12, 16
rows = []      # (value, description, pre-emption or None)
# (A) R empty: H = theta(3^(J+1)), J >= 2 (J = 1 is a 6-cycle: P2)
for J in range(2, JMAX + 1):
    Ht = nx.Graph(); nxt = 2
    for _ in range(J + 1): Ht.add_edges_from([(0, nxt), (nxt, nxt + 1), (nxt + 1, 1)]); nxt += 2
    v = ratio(J, 0, 0, D(1)); mem = iso_E(Ht)
    rows.append((v, f"R empty, J={J}: H = theta(3^{J+1}), exact h/c* = {float(hv(Ht)/cs):.5f}", "member of E_det" if mem else None))
# (B1) one non-member component
for J in range(1, JMAX + 1):
    for ka in range(1, KMAX + 1):
        for kb in range(ka, KMAX + 1):
            k = ka + kb
            for typ, cW, p4ok in (("all ends deg>=4, b<=1", th0 ** k, True),
                                  ("an end of deg 2 or 3, b=c*", cs * th * th0 ** (k - 1), False)):
                v = ratio(J, ka, kb, cW); why = None
                if J == 1 and k <= 3 and p4ok: why = "P4* (thread C6 cut off by %d edges, ends of degree >= 3)" % k
                if J == 2 and k == 2 and p4ok: why = "P4* (thread theta(3,3,3) cut off by 2 edges)"
                rows.append((v, f"J={J} one non-member component, k_a={ka} k_b={kb} ({typ})", why))
# (B2) one member component, exact; keep, per pattern, the largest value over the J that no earlier rule pre-empts
memrows = []; pre_rows = []
for p in pats:
    k = p["ka"] + p["kb"]; best = None
    for J in range(1, JMAX + 1):
        v = ratio(J, p["ka"], p["kb"], p["c"]); why = None
        if J == 1 and k <= 3 and p["mindeg"] >= 3: why = "P4* (thread C6 cut off by %d edges)" % k
        if J == 2 and k == 2 and p["mindeg"] >= 3: why = "P4* (thread theta(3,3,3) cut off by 2 edges)"
        if why:
            if v > 1: pre_rows.append((v, J, p, why))
            continue
        if best is None or v > best[0]: best = (v, J)
    if best: memrows.append((best[0], best[1], p))
for v, J, p, why in pre_rows:
    rows.append((v, f"J={J} member {p['name']} A={p['A']} B={p['B']} (k_a={p['ka']}, k_b={p['kb']})", why))
memrows.sort(key=lambda x: -x[0])
for v, J, p in memrows[:50]:
    rows.append((v, f"J={J} member {p['name']} A={p['A']} B={p['B']} (k_a={p['ka']}, k_b={p['kb']})", None))
# (C) two or more components: f1 <= mu^-2 theta^-2 theta0^2, f2 <= base(J) Gmax^m
Gmax = max([th0 ** 4] + [p["g"] for p in pats])
f1max = mu ** -2 * th ** -2 * th0 ** 2
multi = max(f1max + base(J) * Gmax ** 2 / cs for J in range(1, JMAX + 1))
print(f"[2] Gmax = max_W c(W) theta0^k(W) = {float(Gmax):.5f} (non-member k=2: theta0^4 = {float(th0**4):.5f});"
      f" two or more components: ratio <= {float(multi):.5f}")
# monotonicity beyond the grid: one more J multiplies f2 by mu^-2 theta^-2 theta0^2 < 1, one more edge by <= theta0^2
print(f"     beyond J={JMAX}, k={KMAX}: f2 shrinks by mu^-2 theta^-2 theta0^2 = {float(mu**-2*th**-2*th0**2):.5f} per thread"
      f" and by <= theta0^2 = {float(th0**2):.5f} per edge, f1 <= {float(f1max):.5f}")
open_ = [x for x in rows if x[2] is None]
worst = max(open_, key=lambda x: x[0])
print(f"[3] worst factor over configurations no earlier rule pre-empts: {float(worst[0]):.5f}  at  {worst[1]}")
print("    configurations above 1 and how they are pre-empted:")
for v, d, why in sorted(rows, key=lambda x: -x[0]):
    if v <= 1: break
    print(f"      {float(v):.5f}  {d}  ->  {why if why else 'OPEN'}")
print("    largest member-component factors (not pre-empted), per member:")
seen_ = set()
for v, J, p in memrows:
    if p["name"] in seen_: continue
    seen_.add(p["name"])
    print(f"      {float(v):.5f}  J={J} {p['name']} k_a={p['ka']} k_b={p['kb']} A={p['A']} B={p['B']}")

# ---------------------------------------------------------------- 4. X1 in E_det: L = 2 thread frames, exactly
worstF = D(0); newexc = []
for idx, X in enumerate(E):
    col = nx.bipartite.color(X); N = X.number_of_nodes()
    for p, q in itertools.combinations(list(X), 2):
        if col[p] == col[q]: continue
        H = X.copy(); H.add_edges_from([(p, N), (N, N + 1), (N + 1, q)])
        if iso_E(H): newexc.append((NAMES[idx], p, q, "member")); continue
        val = hv(H) / cs
        worstF = max(worstF, val)
        if val > 1: newexc.append((NAMES[idx], p, q, float(val)))
print(f"[4] X1 a member (H = member + length-2 thread): worst h(H)/c* = {float(worstF):.5f}; above 1 or members: {newexc}")

# ---------------------------------------------------------------- 5. finite configurations: exact h(H)/c* vs the margin
random.seed(7); worstfin = D(0); cnt = 0; viol = []; worstfin_nonframe = D(0)
sample = pats if len(pats) <= 4000 else random.sample(pats, 4000)
for p in sample:
    W = E[p["idx"]]; N = W.number_of_nodes()
    for J in (1, 2, 3):
        H = W.copy(); p0, q = N, N + 1; nxt = N + 2
        H.add_edges_from([(p0, a) for a in p["A"]] + [(q, b) for b in p["B"]])
        for _ in range(J + 1): H.add_edges_from([(p0, nxt), (nxt, nxt + 1), (nxt + 1, q)]); nxt += 2
        ex = hv(H) / cs; mg = ratio(J, p["ka"], p["kb"], p["c"]); cnt += 1
        X1 = H.copy(); X1.remove_nodes_from([N + 2, N + 3]); x1mem = iso_E(X1)
        worstfin = max(worstfin, ex)
        if not x1mem: worstfin_nonframe = max(worstfin_nonframe, ex)
        if ex > mg + D("1e-30"): viol.append((p["name"], J, float(ex), float(mg), x1mem))
print(f"[5] {cnt} finite graphs (member + p0 + q + J+1 threads, J<=3, sample of patterns): worst exact h/c* = {float(worstfin):.5f}"
      f" ({float(worstfin_nonframe):.5f} when X1 is not a member); exact value above the margin bound: {len(viol)}"
      f" (all with X1 a member: {all(v[-1] for v in viol)})")
print(f"done ({time.time()-t0:.0f}s)")
