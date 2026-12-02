"""(C, Y3) in the determinant setting: C (∋ w1) and Y3 = C + M + w3 both members, M ≠ ∅.
Step 1: C is a member component of Y3 - w3 (k_C = 1 inside Y3): P4* on C unless C ∈ {K2, M8}.
Step 2: every attachment S ⊆ P-side(M) of w4 (nonempty), with R⊆ in place of C4-freeness: containment among
        M ∪ {w3, w4, y} (the only vertices whose neighbourhoods meet M), leaves, P5/P6 among threads inside M ∪ {w3, w4}.
Step 3: worst T1 over the unknown D (non-member, or a member with k_D >= 3: h(D) <= 1.05083), d2, d4, neighbour types."""
import sys; sys.path.insert(0, '.')
from common_det import *
from halves_cut import halves_cut
print("== step 1 ==")
surv = []
for (i3, w3, Cset, Mset, wo) in halves_cut():
    Y = E[i3]; jC = member_index(Y.subgraph(Cset))
    if jC is None: continue
    kC = sum(1 for z in Y[w3] if z in Cset); d3 = Y.degree(w3) + 1
    p4 = jC not in (0, 2) and kC <= 2 and d3 >= 3
    if not p4:
        surv.append((i3, w3, Cset, Mset, wo)); print(f"  survives: Y3={NAMES[i3]} w3={w3} C={NAMES[jC]} w1={wo} k_C={kC} d3={d3}")
print(f"  (all other member-C cases: P4* on C)")
print("\n== step 2 ==")
cases = []
for (i3, w3, Cset, Mset, wo) in surv:
    Y = E[i3]; col = nx.bipartite.color(Y)
    Pside = [v for v in Mset if col[v] != col[w3]]
    for kk in range(1, len(Pside) + 1):
        for S in itertools.combinations(Pside, kk):
            G = nx.Graph(Y); G.add_edges_from(('w4', v) for v in S)
            G.add_edges_from([('y', w3), ('y', 'w4'), ('y', 'x'), ('w4', 'Dpad1'), ('w4', 'Dpad2')])
            # neighbourhoods are exact for M ∪ {w3, w4, y}; pads stand for D (distinct new vertices)
            NH = {v: set(G[v]) for v in G}
            bad = None
            for a in list(Mset) + [w3, 'w4', 'y']:
                if len(NH[a]) < 2: bad = 'leaf'; break
                for b in G:
                    if b == a or col.get(b, None) is None and b not in ('w4', 'y', 'x'): pass
                    if b != a and b in G and len(NH[a]) >= 2 and NH[a] <= NH[b] and not str(b).startswith('Dpad'):
                        bad = ('contain', a, b); break
                if bad: break
            degH = {v: G.degree(v) for v in Mset}
            # threads with interior in M (degree-2 M vertices)
            deg2 = [v for v in Mset if degH[v] == 2]
            Gm = nx.Graph(); Gm.add_nodes_from(deg2); Gm.add_edges_from(Y.subgraph(deg2).edges())
            ends = []
            for comp in nx.connected_components(Gm):
                o = []
                for v in comp: o += [z for z in G[v] if z not in comp]
                ends.append(tuple(sorted(map(str, o))))
            cnt = collections.Counter(ends)
            p6 = [e for e, c in cnt.items() if c >= 2 and e[0] != e[1]]; p5 = [e for e in ends if e[0] == e[1]]
            print(f"  Y3={NAMES[i3]} w3={w3} S={S}: {'R⊆/leaf '+str(bad) if bad else 'ok'}; threads {ends}; P6 {p6} P5 {p5}")
            if not bad: cases.append((i3, w3, Cset, Mset, wo, S, bool(p6 or p5)))
print("\n== step 3 ==")
fl = float
for (i3, w3, Cset, Mset, wo, S, p56) in cases:
    Y = E[i3]
    degH = {v: Y.degree(v) + (1 if v in S else 0) for v in Y}; degH[w3] = Y.degree(w3) + 1; degH[wo] = Y.degree(wo) + 1
    d1 = degH[wo]; d3 = degH[w3]
    worst = (D(0), None)
    for Dmember in (False, True):
        for d2 in range(4, 9):
            for kD in range(1, 7):
                if Dmember and kD < 3: continue
                d4 = 1 + len(S) + kD
                if d4 < 4: continue
                for tD in itertools.product((3, 4), repeat=kD):
                    f_u = mu ** -2 * r(d1) * r(d2); f_y = mu ** -2 * r(d3) * r(d4)
                    F3 = mu ** -2 / psi(2) / psi(d3) * r(d4)
                    for z in Y[w3]: F3 *= r(degH[z])
                    F4 = mu ** -2 / psi(2) / psi(d4) * r(d3)
                    for v in S: F4 *= r(degH[v])
                    for t in tD: F4 *= r(t)
                    bY4 = cs                                   # Y4 holds M-neighbours of w3 that dropped to <= 2
                    bD = HE[3] if Dmember else (cs if any(t <= 3 for t in tD) else D(1))
                    alpha = (F3 * HE[0] * bY4 + F4 * bD * HE[i3]) / cs
                    T = f_u * min(D(1), alpha) + f_y           # w1 has degree 2: B capped at its class bound
                    if T > worst[0]: worst = (T, (Dmember, d2, d4, tD, round(fl(alpha), 5)))
    print(f"  Y3={NAMES[i3]} w4~{S} (P5/P6: {p56}): d1={d1} d3={d3}  worst T1 = {fl(worst[0]):.6f}  at (Dmember,d2,d4,types,alpha) = {worst[1]}")
