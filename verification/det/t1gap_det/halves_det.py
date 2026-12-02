"""Half-configurations for the determinant T1 analysis.
A half (Z, w1, N3): member Z = C, the vertex w1 of C attached to u, the set N3 ⊆ P-side(C) of w3's neighbours in C.
Local checks (independent of the rest of H): no leaf; no containment inside C ∪ {w3}; no cut vertex in C and no bridge
(the rest of H is connected and contains u and w3: modelled by an edge u'-w3'); P5/P6 among threads with interior in C
(their ends lie in C ∪ {u, w3}; no thread outside C can share both ends with them)."""
import sys; sys.path.insert(0, '.')
from common_det import *
from attach_k_det import valid

def local_graph(Z, w1, N3):
    L = nx.relabel_nodes(Z, {v: ('c', v) for v in Z})
    L.add_edge('u', ('c', w1)); L.add_edges_from(('w3', ('c', v)) for v in N3); L.add_edge('u', 'w3')
    return L

def local_threads(Z, w1, N3):
    """threads with interior in C: list of (frozenset of ends, interior)"""
    degH = {v: Z.degree(v) + (v == w1) + (v in N3) for v in Z}
    out = []; seen = set()
    for v in Z:
        if degH[v] != 2 or v in seen: continue
        comp = [v]; seen.add(v); stack = [v]
        while stack:
            a = stack.pop()
            for b in Z[a]:
                if degH[b] == 2 and b not in seen: seen.add(b); comp.append(b); stack.append(b)
        ends = []
        for a in comp:
            nb = list(Z[a]) + (['u'] if a == w1 else []) + (['w3'] if a in N3 else [])
            ends += [b for b in nb if b not in comp]
        out.append((tuple(sorted(map(str, ends))), comp))
    return out

def halves(require_valid=True):
    res = []
    for i, Z in enumerate(E):
        col = nx.bipartite.color(Z)
        for w1 in Z:
            Pside = [v for v in Z if col[v] != col[w1]]
            for k in range(1, len(Pside) + 1):
                for N3 in itertools.combinations(Pside, k):
                    N3 = frozenset(N3)
                    if not valid(Z, col, w1, N3): continue
                    L = local_graph(Z, w1, N3)
                    cut = any(isinstance(a, tuple) for a in nx.articulation_points(L))
                    bridge = nx.has_bridges(L)
                    th = local_threads(Z, w1, N3)
                    cnt = collections.Counter(e for e, _ in th)
                    p5 = any(e[0] == e[1] for e, _ in th)
                    p6 = any(c >= 2 and e[0] != e[1] for e, c in cnt.items())
                    res.append(dict(i=i, w1=w1, N3=N3, k=k, dC1=Z.degree(w1), cut=cut, bridge=bridge, p5=p5, p6=p6))
    return res

if __name__ == "__main__":
    H = halves()
    print("locally valid halves (no leaf, no containment):", len(H))
    ok = [h for h in H if not h['cut'] and not h['bridge']]
    print("  ... and no local cut vertex / bridge:", len(ok))
    ok56 = [h for h in ok if not h['p5'] and not h['p6']]
    print("  ... and no local P5/P6:", len(ok56))
    # P4* on C itself (endpoints u, w3; needs d3 >= 3): C not in {K2, M8} and k_C <= 2
    def cls(h):
        low1 = h['dC1'] + 1 <= 3
        return ('K2/M8' if h['i'] in (0, 2) else 'other') + f" k={'1' if h['k']==1 else '2' if h['k']==2 else '>=3'}" + (" w1low" if low1 else " w1high")
    c = collections.Counter(cls(h) for h in ok); c56 = collections.Counter(cls(h) for h in ok56)
    for k_ in sorted(c): print(f"   {k_:28s} {c[k_]:6d}   (no P5/P6: {c56.get(k_, 0)})")
