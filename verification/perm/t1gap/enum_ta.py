"""Type (T-a): C (contains w1) and Y3 = C + M + w3 both members, M != empty.
1. every (Y3, w3, C) with C a member component of Y3 - w3: k_C, d3, does P4* (side C, endpoints u, w3) apply?
2. survivors: every legal attachment set S of w4 into M (P-side, nonempty, pairwise no common neighbour,
   disjoint from N(w3) because w3, w4 already share y), the forced degrees, P5/P6 inside Y3 + w4.
3. exact worst case of the T1 certificate over the unknown part D (degrees d2, d4 >= 4, unknown neighbour types)."""
from rules import *
from enum_td_halves import halves

def r_(d): return r(d)
print("== step 1: member C inside member Y3 ==")
surv = []
for (i3, w3, Cset, Mset, wo) in halves():
    Y = E[i3]; jC = member_index(Y.subgraph(Cset))
    if jC is None: continue
    kC = sum(1 for z in Y[w3] if z in Cset); d3min = Y.degree(w3) + 1
    p4 = jC not in (0, 2) and kC <= 2 and d3min >= 3
    print(f"Y3={NAMES[i3]:18s} w3={w3} C={NAMES[jC]:9s} w1={wo} k_C={kC} d3={d3min} deg_C(w1)={Y.subgraph(Cset).degree(wo)}"
          f" -> {'P4* on C' if p4 else 'survives'}")
    if not p4: surv.append((i3, w3, Cset, Mset, wo))

print("\n== step 2: attachments of w4 into M ==")
cases = []
for (i3, w3, Cset, Mset, wo) in surv:
    Y = E[i3]; col = nx.bipartite.color(Y)
    Pside = [v for v in Mset if col[v] != col[w3]]
    for k in range(1, len(Pside) + 1):
        for S in itertools.combinations(Pside, k):
            if any(v in Y[w3] for v in S): continue                      # common neighbour of w3, w4 besides y
            if any(set(Y[a]) & set(Y[b]) for a, b in itertools.combinations(S, 2)): continue
            G = Y.copy(); G.add_edges_from(('w4', v) for v in S); G.add_edge('w3y', w3)
            # local degrees in H: vertices of Y3 as in Y3 (+1 if in S); w3 gets y; w1 gets u
            degH = {v: Y.degree(v) + (1 if v in S else 0) for v in Y}; degH[w3] += 1; degH[wo] += 1
            # threads inside the M part: maximal paths of degree-2 vertices of M, with their ends
            deg2 = [v for v in Mset if degH[v] == 2]
            Gm = nx.Graph(); Gm.add_nodes_from(deg2)
            Gm.add_edges_from((a, b) for a, b in Y.subgraph(deg2).edges())
            ends = []
            for comp in nx.connected_components(Gm):
                outs = []
                for v in comp:
                    nb = list(Y[v]) + (['w4'] if v in S else [])
                    outs += [z for z in nb if z not in comp]
                ends.append(tuple(sorted(map(str, outs))))
            par = [e for e, c in collections.Counter(ends).items() if c >= 2 and e[0] != e[1]]
            loops = [e for e in ends if e[0] == e[1]]
            print(f"Y3={NAMES[i3]} w3={w3} w4~{S}: thread ends {ends} -> P6 {par} P5 {loops}")
            cases.append((i3, w3, Cset, Mset, wo, S, degH))

print("\n== step 3: exact worst-case T1 for each case (unknown D: d2,d4 in 4..9, unknown neighbours low/high) ==")
for (i3, w3, Cset, Mset, wo, S, degH) in cases:
    Y = E[i3]; hC = HE[0]; hY3 = HE[i3]
    d1 = degH[wo]; d3 = degH[w3]
    nb3 = [degH[z] for z in Y[w3]]                       # w3's neighbours other than y (all inside Y3)
    worst = (D(0), None)
    for d2 in range(4, 10):
        for d4 in range(4, 10):
            nD = d4 - 1 - len(S)                         # w4's neighbours in D
            if nD < 1: continue
            for tD in itertools.product((3, 4), repeat=nD):     # degree type of w4's D-neighbours
                f_u = mu ** -2 * r_(d1) * r_(d2); f_y = mu ** -2 * r_(d3) * r_(d4)
                F3 = mu ** -2 / psi(2) / psi(d3) * r_(d4)
                for z in nb3: F3 *= r_(z)
                F4 = mu ** -2 / psi(2) / psi(d4) * r_(d3)
                for v in S: F4 *= r_(degH[v])
                for t in tD: F4 *= r_(t)
                bY4 = cs                                   # Y4 contains M-vertices that lost w3: degree <= 2
                bD = cs if any(t <= 3 for t in tD) else D(1)    # a low D-neighbour of w4 drops to <= 2
                alpha = (F3 * hC * bY4 + F4 * bD * hY3) / cs
                T = f_u * min(D(1), alpha) + f_y * D(1)    # B capped at its class bound (beta >= 1 allowed)
                if T > worst[0]: worst = (T, (d2, d4, tD, float(alpha)))
    print(f"Y3={NAMES[i3]} w3={w3} w4~{S}: d1={d1} d3={d3} worst T1 = {float(worst[0]):.6f} at (d2,d4,D-types,alpha)={worst[1]}")
