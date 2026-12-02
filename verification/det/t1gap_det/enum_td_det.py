"""(Y4, Y3), determinant setting: Y3 = C + M + w3 and Y4 = D + M + w4 both members, glued along the common component M.
Every gluing is built and classified (R⊆ replaces C4-freeness).  Survivors get the exact T1 and h(H)."""
import sys; sys.path.insert(0, '.')
from rules_det import *
from halves_cut import halves_cut
H3 = halves_cut()
stats = collections.Counter(); surv = []
for (i3, w3, C3, M3, wo3) in H3:
    Y3 = E[i3]; col3 = nx.bipartite.color(Y3)
    for (i4, w4, C4, M4, wo4) in H3:
        Y4 = E[i4]; col4 = nx.bipartite.color(Y4)
        if len(M3) != len(M4): continue
        Ma = Y3.subgraph(M3); Mb = Y4.subgraph(M4)
        if not nx.is_isomorphic(Ma, Mb): continue
        jm = member_index(Ma); Mname = NAMES[jm] if jm is not None else f"{len(M3)}v-nonmember"
        for phi in nx.isomorphism.GraphMatcher(Ma, Mb).isomorphisms_iter():
            if any((col3[v] == col3[w3]) != (col4[phi[v]] == col4[w4]) for v in M3): continue
            H = nx.Graph()
            rn3 = {v: ('Y3', v) for v in Y3}; rn3[w3] = 'w3'; rn3[wo3] = 'w1'
            for v in M3: rn3[v] = ('M', v)
            rn4 = {v: ('Y4', v) for v in Y4}; rn4[w4] = 'w4'; rn4[wo4] = 'w2'
            inv = {phi[v]: v for v in M3}
            for v in M4: rn4[v] = ('M', inv[v])
            H.add_edges_from((rn3[a], rn3[b]) for a, b in Y3.edges())
            H.add_edges_from((rn4[a], rn4[b]) for a, b in Y4.edges())
            H.add_edges_from([('x', 'u'), ('x', 'y'), ('u', 'w1'), ('u', 'w2'), ('y', 'w3'), ('y', 'w4')])
            stats['gluings'] += 1
            if not nx.is_bipartite(H): stats['not bipartite'] += 1; continue
            if min(d for _, d in H.degree()) < 2: stats[f'leaf (M={Mname})'] += 1; continue
            if containment(H): stats[f'R⊆ (M={Mname})'] += 1; continue
            degs = [H.degree(w) for w in ('w1', 'w2', 'w3', 'w4')]
            if sum(d >= 4 for d in degs) < 3: stats[f'not T1 (M={Mname})'] += 1; continue
            if nx.has_bridges(H): stats['bridge'] += 1; continue
            if list(nx.articulation_points(H)): stats['cut vertex'] += 1; continue
            if p4star(H): stats[f'P4* (M={Mname})'] += 1; continue
            stats['SURVIVOR'] += 1
            res = t1_value(H, 'x', 'u', 'y'); surv.append((float(res['T']), float(res['h/c*']), NAMES[i3], NAMES[i4], Mname))
for k_, v in sorted(stats.items()): print(f"{k_:40s} {v}")
print("survivors:", len(surv), " worst:", max(surv) if surv else None)
