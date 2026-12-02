"""Determinant-setting rule checkers on a concrete H (leaf, bridge, cut vertex, R⊆, P4*, P5, P6) and the exact T1
certificate with b' from E_det (|det| values)."""
import sys; sys.path.insert(0, '.')
from common_det import *

def threads(G):
    deg = dict(G.degree()); seen = set(); out = []
    for v in G:
        if deg[v] != 2 or v in seen: continue
        comp = [v]; seen.add(v); stack = [v]
        while stack:
            a = stack.pop()
            for b in G[a]:
                if deg[b] == 2 and b not in seen: seen.add(b); comp.append(b); stack.append(b)
        ends = []
        for a in comp: ends += [b for b in G[a] if b not in comp]
        if not ends: continue                    # a cycle component
        out.append((tuple(sorted(map(str, ends))), comp))
    return out

def p4star(G):
    edges = list(G.edges()); found = []; seen = set(); deg = dict(G.degree())
    for kk in (2, 3):
        for F in itertools.combinations(edges, kk):
            Hh = G.copy(); Hh.remove_edges_from(F)
            if nx.is_connected(Hh): continue
            for comp in nx.connected_components(Hh):
                Z = frozenset(comp)
                if Z in seen or len(Z) == G.number_of_nodes(): continue
                cut = [(a, b) for a, b in G.edges() if (a in Z) != (b in Z)]
                if len(cut) not in (2, 3): continue
                seen.add(Z)
                i = member_index(G.subgraph(Z))
                if i is None or i in (0, 2): continue
                outs = {a if a not in Z else b for a, b in cut}
                if any(deg[o] < 3 for o in outs): continue
                if len(outs) > (3 if i == 1 else 2): continue
                found.append((i, sorted(Z, key=str), cut, sorted(outs, key=str)))
    return found

def rule_report(G, full_p4=True):
    rep = {}; deg = dict(G.degree())
    rep['leaf'] = any(d <= 1 for d in deg.values())
    rep['bridge'] = nx.has_bridges(G)
    rep['cutvertex'] = len(list(nx.articulation_points(G))) > 0
    rep['contain'] = containment(G)
    rep['P4*'] = p4star(G) if full_p4 else None
    th = threads(G)
    rep['P5'] = [t for t in th if len(set(t[0])) == 1]
    cnt = collections.Counter(t[0] for t in th if len(set(t[0])) == 2)
    rep['P6'] = [e for e, c in cnt.items() if c >= 2]
    rep['bipartite'] = nx.is_bipartite(G)
    return rep

def preempted(rep, use_p56=True):
    if rep['leaf'] or rep['bridge'] or rep['cutvertex'] or rep['contain'] or rep['P4*']: return True
    if use_p56 and (rep['P5'] or rep['P6']): return True
    return False

def t1_value(G, x, u, y):
    PH = Psi(G)
    w12 = [w for w in G[u] if w != x]; w34 = [w for w in G[y] if w != x]
    res = {}; tot = D(0)
    for child_del, mid, outer, name in ((u, y, w34, 'A'), (y, u, w12, 'B')):
        Ach = G.copy(); Ach.remove_nodes_from([x, child_del])
        f = Psi(Ach) / PH
        inner = D(0); mems = []
        for w in outer:
            Gc = Ach.copy(); Gc.remove_nodes_from([mid, w])
            b, mem = bprime(Gc)
            inner += Psi(Gc) / PH * b; mems.append(mem)
        res[name] = dict(f=f, inner=inner / (cs * f), mems=mems)
        tot += min(cs * f, inner)
    res['T'] = tot / cs
    res['h/c*'] = hval(G) / cs
    return res

def glue_CD(sC, sD):
    """H = S ∪ C ∪ D ∪ {w3, w4} (M = ∅) from two halves."""
    H = nx.Graph()
    H.add_edges_from([('x', 'u'), ('x', 'y'), ('u', 'w1'), ('u', 'w2'), ('y', 'w3'), ('y', 'w4')])
    for tag, s, wo, wy in (('C', sC, 'w1', 'w3'), ('D', sD, 'w2', 'w4')):
        Z = E[s['i']]; rn = {v: (tag, v) for v in Z}; rn[s['w1']] = wo
        H.add_edges_from((rn[a], rn[b]) for a, b in Z.edges())
        H.add_edges_from((wy, rn[v]) for v in s['N3'])
    return H
