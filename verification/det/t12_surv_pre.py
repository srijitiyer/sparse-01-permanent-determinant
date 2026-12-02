"""T1 grandchildren with two exceptional components (pairs from K2, C6, theta(3,3,3)), 4-cycles allowed.
Local graph: x (deg 2) ~ u, y (deg 3); u ~ w1, w2; y ~ w3, w4; grandchild GC = H - {x, y, u, w1}.
Each component Z_i sits in GC; its boundary edges go to u (only via w2 in Z_i), y (via w3/w4 in Z_i) and w1.
w1, w2 have degree >= 4 (the two-level case).  A configuration survives if no earlier rule applies:
no good 4-cycle, no leaf, no bridge, no parallel threads, and no P4* cut (C6 / theta with <= 3 boundary edges
to vertices of degree >= 3 and <= 2 outside ends, or C6 with 3)."""
import itertools, pickle, sys
import networkx as nx
sys.path.insert(0, "../perm")
from containment import has_containment as _hc
has_good_c4 = lambda H: _hc(H, 2000)   # PATCHED: only the containment rule pre-empts
src = open("multicomp_det.py").read(); ns = {}; exec(src.split("worst = D(0); fails = []")[0], ns)
E = ns["E"]; hv = ns["hv"]; has_par = ns["has_parallel_or_loop"]
K2 = [X for X in E if X.number_of_nodes() == 2][0]; C6 = [X for X in E if sorted(d for _, d in X.degree()) == [2] * 6][0]
TH = [X for X in E if sorted(d for _, d in X.degree()) == [2] * 6 + [3, 3]][0]
members = {"K2": K2, "C6": C6, "theta": TH}
survivors = []; tried = 0; SURVH = []
for n1, n2 in itertools.combinations_with_replacement(members, 2):
    Z1 = nx.convert_node_labels_to_integers(members[n1]); Z2 = nx.convert_node_labels_to_integers(members[n2], first_label=100)
    base = nx.union(Z1, Z2)
    col = {}; col.update({k: v for k, v in nx.bipartite.color(Z1).items()}); col.update({k: 1 - v if False else v for k, v in nx.bipartite.color(Z2).items()})
    for flip in (0, 1):
        cc = dict(col)
        if flip:
            for v in Z2: cc[v] = 1 - cc[v]
        Avert = [v for v in base if cc[v] == 0]; Bvert = [v for v in base if cc[v] == 1]     # class A holds w's, class B holds u, y
        # choose w2 (in A or a dummy), w3, w4 (in A or dummies), w1-attachments (subset of B, size 1..4)
        candA = Avert + [902]; 
        for w2 in candA:
            for w3, w4 in itertools.combinations(Avert + [903, 904], 2):
                if w2 != 902 and w2 in (w3, w4): continue
                for k in range(1, 5):
                    for W1 in itertools.combinations(Bvert, k):
                        H = base.copy(); x, u, y, w1 = 950, 951, 952, 953
                        H.add_edges_from([(x, u), (x, y), (u, w1), (u, w2), (y, w3), (y, w4)] + [(w1, b) for b in W1])
                        # pad w1 to degree >= 4, dummies d2/d3/d4 to degree 4 (high) unless used
                        dm = 0
                        while H.degree(w1) < 4: H.add_edge(w1, 2000 + dm); dm += 1
                        for d_ in (902, 903, 904):
                            if d_ in H:
                                while H.degree(d_) < 4: H.add_edge(d_, 2000 + dm); dm += 1
                        if not nx.is_bipartite(H): continue
                        if H.degree(w2) < 4: continue                          # w2 must be high
                        if sum(1 for w_ in (w1, w2, w3, w4) if H.degree(w_) >= 4) < 3: continue   # T1 precondition
                        tried += 1
                        if has_good_c4(H) or has_par(H): continue
                        if any(H.degree(v) == 1 for v in base): continue
                        # each component needs >= 2 boundary edges; P4* for C6 / theta with <= 3 boundary edges
                        pre = False
                        for Z, nm in ((Z1, n1), (Z2, n2)):
                            bd = [(a, b) for a in Z for b in H[a] if b not in Z]
                            if len(bd) < 2: pre = True
                            ends = {b for a, b in bd}
                            if nm in ("C6", "theta") and len(bd) <= 3 and all(H.degree(e) >= 3 for e in ends) and (len(ends) <= 2 or nm == "C6"): pre = True
                        if pre: continue
                        SURVH.append(H.copy()); survivors.append((n1, n2, w2, w3, w4, W1, float(hv(members[n1]) * hv(members[n2]))))
print(f"tried {tried} configurations; survivors (not preempted): {len(survivors)}")
for s_ in survivors[:10]: print("  ", s_)

import pickle
pickle.dump(SURVH, open("t12_survivors.pkl", "wb"))
# analysis: outside attachments only via padding dummies (labels >= 2000)
from detcol import det_any
from decimal import Decimal as D
mu, th, th0, cs, psi = ns["mu"], ns["th"], ns["th0"], ns["cs"], ns["psi"]
via = {}; finite = []
for H in SURVH:
    dummy_hosts = {u for v in H if v >= 2000 for u in H[v]}
    real_hosts = {u for u in dummy_hosts if u < 2000}
    key = tuple(sorted(real_hosts)); via[key] = via.get(key, 0) + 1
    if not real_hosts:
        finite.append(H)
print("outside attachments of survivors (host vertices of padding):", via)
print("survivors whose whole graph is the local picture:", len(finite))
for H in finite:
    d = abs(det_any(H)); P = mu ** H.number_of_nodes()
    for v in H: P *= psi(H.degree(v))
    low = min(dd for _, dd in H.degree()) <= 2
    print("  finite survivor: |V| =", H.number_of_nodes(), "|det| =", d, "ratio/target =", float(D(d) / P / (cs if low else 1)))
