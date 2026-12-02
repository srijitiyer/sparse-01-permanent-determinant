"""Explicit determinant-setting graphs of type (C, Y3): C = K2 pendant of Y3 = M8 (w3 = c0), w4 attached to M at S,
D = Desargues graph piece (w2 of degree 3 in D; w4's D-neighbours chosen to avoid R⊆)."""
import sys; sys.path.insert(0, '.')
from rules_det import *
M8 = E[2]   # edges (0,1),(0,4),(1,2),(1,3),(2,6),(3,7),(4,5),(7,5): c0=1, pendant 1-2-6, cycle 1-0-4-5-7-3
def build(S, Dg, w2, Datt):
    H = nx.Graph()
    H.add_edges_from([('x', 'u'), ('x', 'y'), ('u', 'w1'), ('u', 'w2'), ('y', 'w3'), ('y', 'w4')])
    rn = {v: ('Y', v) for v in M8}; rn[1] = 'w3'; rn[6] = 'w1'
    H.add_edges_from((rn[a], rn[b]) for a, b in M8.edges())
    H.add_edges_from(('w4', rn[v]) for v in S)
    rd = {v: ('D', v) for v in Dg}; rd[w2] = 'w2'
    H.add_edges_from((rd[a], rd[b]) for a, b in Dg.edges())
    H.add_edges_from(('w4', rd[v]) for v in Datt)
    return H
Dg = nx.desargues_graph(); col = nx.bipartite.color(Dg); w2 = 0
for S, k in (((0,), 2), ((0, 3), 1), ((0, 3), 2), ((5,), 2)):
    opp = [v for v in Dg if col[v] != col[w2] and v not in Dg[w2]]
    att = None
    for T in itertools.combinations(opp, k):
        H = build(S, Dg, w2, T)
        if not containment(H): att = T; break
    H = build(S, Dg, w2, att); rep = rule_report(H); res = t1_value(H, 'x', 'u', 'y')
    flags = [kk for kk in ('leaf', 'bridge', 'cutvertex', 'contain', 'P4*', 'P5', 'P6') if rep[kk]]
    print(f"S={S} (M8 labels; 0=c1, 3=c5, 5=c3) Datt={att}: |V|={H.number_of_nodes()} degs={[H.degree(w) for w in ('w1','w2','w3','w4')]}"
          f" rules applying: {flags or 'none'}")
    print(f"   A members {[[NAMES[i] for i in m] for m in res['A']['mems']]}  f_u={float(res['A']['f']):.6f} alpha={float(res['A']['inner']):.6f}"
          f"  f_y={float(res['B']['f']):.6f} beta={float(res['B']['inner']):.6f}  T1={float(res['T']):.6f}  h(H)/c*={float(res['h/c*']):.4f}")
