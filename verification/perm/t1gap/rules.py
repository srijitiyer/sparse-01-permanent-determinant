"""Rule checkers (leaf, cycle, bridge, cut vertex, P4*, P5, P6) and the exact T1 certificate on a concrete H."""
from common import *

def threads(G):
    """maximal threads: (ends tuple, interior list). Interior = maximal path of degree-2 vertices."""
    deg = dict(G.degree()); seen = set(); out = []
    for v in G:
        if deg[v] != 2 or v in seen: continue
        path = [v]; seen.add(v)
        ends = []
        for start in list(G[v]):
            prev, cur = v, start
            ext = []
            while deg[cur] == 2 and cur not in seen:
                seen.add(cur); ext.append(cur)
                nxt = [w for w in G[cur] if w != prev][0]
                prev, cur = cur, nxt
            ends.append((ext, cur))
        (e1, a), (e2, b) = ends
        out.append(((a, b), list(reversed(e1)) + path + e2))
    return out

def p4star(G):
    """list of P4* configurations: (member index, side vertex set, cut edges, endpoints)."""
    edges = list(G.edges()); found = []; seen = set()
    deg = dict(G.degree())
    for k in (2, 3):
        for F in itertools.combinations(edges, k):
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

def rule_report(G):
    """which earlier rules apply (all of them, not only the first)."""
    rep = {}
    deg = dict(G.degree())
    rep['leaf'] = any(d <= 1 for d in deg.values())
    rep['cycle'] = all(d == 2 for d in deg.values())
    rep['bridge'] = nx.has_bridges(G)
    rep['cutvertex'] = len(list(nx.articulation_points(G))) > 0
    rep['P4*'] = p4star(G)
    th = threads(G)
    rep['P5'] = [t for t in th if t[0][0] == t[0][1]]
    pairs = collections.defaultdict(list)
    for (a, b), I in th:
        if a != b: pairs[frozenset((a, b))].append(I)
    rep['P6'] = [(tuple(k), v) for k, v in pairs.items() if len(v) >= 2]
    rep['C4free'] = c4free(G)
    rep['bipartite'] = nx.is_bipartite(G)
    return rep

def preempted(rep, use_p56=True):
    if rep['leaf'] or rep['cycle'] or rep['bridge'] or rep['cutvertex'] or rep['P4*']: return True
    if use_p56 and (rep['P5'] or rep['P6']): return True
    return False

def t1_value(G, x, u, y):
    """exact T1 certificate (relative to c*), using the induction-hypothesis bound b' on every component of every
    grandchild (h for members, class bound otherwise) and the cap min(c*, inner) on each child.
    Returns dict with T, alpha, beta, f_u, f_y, member info."""
    PH = Psi(G)
    w12 = [w for w in G[u] if w != x]; w34 = [w for w in G[y] if w != x]
    res = {}
    tot = D(0)
    for child_del, mid, outer, name in ((u, y, w34, 'A'), (y, u, w12, 'B')):
        Ach = G.copy(); Ach.remove_nodes_from([x, child_del])
        f = Psi(Ach) / PH
        inner = D(0); mems = []
        for w in outer:
            Gc = Ach.copy(); Gc.remove_nodes_from([mid, w])
            b, mem = bprime(Gc)
            inner += Psi(Gc) / PH * b
            mems.append(mem)
        res[name] = dict(f=f, inner=inner / (cs * f), mems=mems)
        tot += min(cs * f, inner)
    res['T'] = tot / cs
    res['h/c*'] = hval(G) / cs
    return res
