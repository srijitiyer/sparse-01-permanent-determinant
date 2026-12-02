"""T2 grandchildren (GC = H - {p1, p2, p0, w1}) -- adapted from T1;
T1 grandchildren with two exceptional components (pairs from K2, C6, theta(3,3,3)), 4-cycles allowed.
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
survivors = []; tried = 0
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
        for w2 in candA:                                   # p0 (class B) ~ w2 (class A)
            for qv in Bvert + [905]:                       # q (class A? no: p0 class B, p1 A, p2 B, q A) -> q in class A
                pass
            for qv in Avert + [905]:
                if qv == w2: continue
                for k in range(1, 5):
                    for W1 in itertools.combinations(Bvert, k):
                        H = base.copy(); p0, p1, p2, w1 = 950, 951, 952, 953
                        H.add_edges_from([(p0, p1), (p1, p2), (p2, qv), (p0, w1), (p0, w2)] + [(w1, b) for b in W1])
                        # pad w1 to degree >= 4, dummies d2/d3/d4 to degree 4 (high) unless used
                        dm = 0
                        while H.degree(w1) < 4: H.add_edge(w1, 2000 + dm); dm += 1
                        if 902 in H:
                            while H.degree(902) < 4: H.add_edge(902, 2000 + dm); dm += 1
                        if 905 in H:
                            while H.degree(905) < 3: H.add_edge(905, 2000 + dm); dm += 1
                        if qv != 905:
                            pass
                        if not nx.is_bipartite(H): continue
                        if H.degree(w2) < 4 or H.degree(qv) != 3: continue      # w2 high, q of degree 3 (pad dummies to 3 for q)
                        if any(H.degree(w_) < 4 and w_ < 2000 for w_ in [w1, w2] + [n_ for n_ in H[qv] if n_ != p2]): continue   # T2 precondition (padding = unknown, may be high)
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
                        survivors.append((n1, n2, w2, qv, W1, float(hv(members[n1]) * hv(members[n2]))))
print(f"tried {tried} configurations; survivors (not preempted): {len(survivors)}")
for s_ in survivors[:10]: print("  ", s_)
