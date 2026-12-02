"""Type (T-d): Z3 = Y4 = D + M + w4 and Z4 = Y3 = C + M + w3 both members (M != empty, shared).
Enumerate every H = {x,u,y} + Y3 + Y4 glued along M, exactly, and evaluate rules, T1 and h(H)."""
from rules import *
import sys

def halves():
    """(Y index, w, C vertex set, M vertex set, w_outer) : member Y with cut vertex w, C = component of Y-w holding
    the outer vertex wo (same side as w, attached to u in H), M = the other component."""
    out = []
    for i, Y in enumerate(E):
        col = nx.bipartite.color(Y)
        for w in nx.articulation_points(Y):
            comps = [set(c) for c in nx.connected_components(Y.subgraph(set(Y) - {w}))]
            assert len(comps) == 2
            for a in range(2):
                Cset, Mset = comps[a], comps[1 - a]
                for wo in Cset:
                    if col[wo] != col[w]: continue
                    # vertices of C other than wo get no edge in H outside Y: need degree >= 2 already
                    if any(Y.degree(v) < 2 for v in Cset if v != wo): continue
                    out.append((i, w, frozenset(Cset), frozenset(Mset), wo))
    return out

H3 = halves()
print("half-configurations:", len(H3))
seen = set(); rows = []
for (i3, w3, C3, M3, wo3) in H3:
    Y3 = E[i3]; col3 = nx.bipartite.color(Y3)
    for (i4, w4, C4, M4, wo4) in H3:
        Y4 = E[i4]; col4 = nx.bipartite.color(Y4)
        if len(M3) != len(M4): continue
        Ma = Y3.subgraph(M3); Mb = Y4.subgraph(M4)
        if not nx.is_isomorphic(Ma, Mb): continue
        for phi in nx.isomorphism.GraphMatcher(Ma, Mb).isomorphisms_iter():
            # sides: M-vertices on w3's side must map to M-vertices on w4's side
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
            if not nx.is_bipartite(H) or not c4free(H): continue
            if min(d for _, d in H.degree()) < 2: continue
            key = nx.weisfeiler_lehman_graph_hash(H, iterations=5) + str(sorted(H.degree(w) for w in ('w1','w2','w3','w4')))
            degs = [H.degree(w) for w in ('w1', 'w2', 'w3', 'w4')]
            high = sum(d >= 4 for d in degs)
            rep = rule_report(H)
            res = t1_value(H, 'x', 'u', 'y')
            rows.append(dict(Y3=NAMES[i3], w3=w3, Y4=NAMES[i4], w4=w4, nM=len(M3), degs=degs, high=high,
                             rep=rep, res=res, H=H))
print("glued C4-free bipartite min-degree-2 graphs:", len(rows))
t1rows = [r for r in rows if r['high'] >= 3]
print("of which T1 (>= 3 of w1..w4 of degree >= 4):", len(t1rows))
def flag(r):
    rep = r['rep']
    return ''.join(k[0] if (rep[k] if isinstance(rep[k], bool) else len(rep[k]) > 0) else '.' for k in
                   ('leaf', 'bridge', 'cutvertex')) + (' P4*' if rep['P4*'] else '') + (' P5' if rep['P5'] else '') + \
           (' P6' if rep['P6'] else '')
for r in sorted(t1rows, key=lambda r: -r['res']['T']):
    res = r['res']
    print(f"Y3={r['Y3']}(w3={r['w3']}) Y4={r['Y4']}(w4={r['w4']}) |M|={r['nM']} degs(w1..w4)={r['degs']} "
          f"rules:[{flag(r)}] Amem={[[NAMES[i] for i in m] for m in res['A']['mems']]} "
          f"Bmem={[[NAMES[i] for i in m] for m in res['B']['mems']]} T1={float(res['T']):.5f} h/c*={float(res['h/c*']):.5f}")
surv = [r for r in t1rows if not preempted(r['rep'], use_p56=False)]
print("\nT1 graphs with no leaf/bridge/cut vertex/P4*:", len(surv), " max T1 =",
      max((float(r['res']['T']) for r in surv), default=None))
surv56 = [r for r in surv if not preempted(r['rep'], use_p56=True)]
print("... and also no P5/P6:", len(surv56))
import pickle
pickle.dump([(r['H'], r['degs']) for r in t1rows], open('td_graphs.pkl', 'wb'))
