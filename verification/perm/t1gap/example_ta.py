"""Explicit realisations of the type (T-a): C = K2 pendant of Y3 in {M8, E11}, w3 = attachment vertex,
M = rest of Y3, D = a cubic girth-6 graph (Desargues) or Heawood-type piece."""
from rules import *

def build(Y3kind, w4_on, Dgraph, w2, Datt):
    H = nx.Graph()
    H.add_edges_from([('x', 'u'), ('x', 'y'), ('u', 'w1'), ('u', 'w2'), ('y', 'w3'), ('y', 'w4')])
    if Y3kind == 'M8':     # w3 = c0, pendant c0-p1-w1, cycle c0 c1 c2 c3 c4 c5
        H.add_edges_from([('w3', 'p1'), ('p1', 'w1'), ('w3', 'c1'), ('c1', 'c2'), ('c2', 'c3'), ('c3', 'c4'),
                          ('c4', 'c5'), ('c5', 'w3')])
    else:                  # E11: w3 = pole of theta(3,3,3) of degree 4, pendant w3-p1-w1, spider s6 with legs
        H.add_edges_from([('w3', 'p1'), ('p1', 'w1'), ('w3', 'a0'), ('a0', 'a5'), ('a5', 's6'), ('w3', 'a3'),
                          ('a3', 'a8'), ('a8', 's6'), ('w3', 'a4'), ('a4', 'a9'), ('a9', 's6')])
    H.add_edge('w4', w4_on)
    for a, b in Dgraph.edges(): H.add_edge(('D', a), ('D', b))
    H = nx.relabel_nodes(H, {('D', w2): 'w2'})
    for a in Datt: H.add_edge('w4', ('D', a))
    return H

Dg = nx.desargues_graph()
col = nx.bipartite.color(Dg)
w2 = 0
dist = dict(nx.shortest_path_length(Dg, w2))
# w4's D-neighbours: on the side opposite to w2, pairwise at distance >= 4, not adjacent to w2
opp = [v for v in Dg if col[v] != col[w2] and v not in Dg[w2]]
pair = None
for a, b in itertools.combinations(opp, 2):
    if nx.shortest_path_length(Dg, a, b) >= 4: pair = (a, b); break
print("Desargues: w2 =", w2, " w4 attaches to", pair)
for Y3kind, on in (('M8', 'c1'), ('M8', 'c3'), ('E11', 'a0'), ('E11', 's6')):
    H = build(Y3kind, on, Dg, w2, pair)
    rep = rule_report(H)
    flags = {k: (bool(v) if not isinstance(v, bool) else v) for k, v in rep.items()}
    degs = {w: H.degree(w) for w in ('w1', 'w2', 'w3', 'w4')}
    res = t1_value(H, 'x', 'u', 'y')
    print(f"\nY3={Y3kind}, w4~{on}: |V|={H.number_of_nodes()} degs={degs}")
    print("  rules:", flags, " P6 detail:", rep['P6'][:2])
    print("  A grandchildren member comps:", [[NAMES[i] for i in m] for m in res['A']['mems']],
          " B:", [[NAMES[i] for i in m] for m in res['B']['mems']])
    print(f"  f_u={float(res['A']['f']):.6f} alpha={float(res['A']['inner']):.6f} f_y={float(res['B']['f']):.6f} "
          f"beta={float(res['B']['inner']):.6f}  T1={float(res['T']):.6f}   exact h(H)/c*={float(res['h/c*']):.6f}")
