"""Fast exact P4* test: all edge cuts of size 2 or 3 via bridges of H - e and H - e - f (iterative Tarjan), then the
P4* side test (member of E_det other than K2, M8; 2-3 cut edges; outside endpoints of degree >= 3; <= 2 endpoints, 3 for C6)."""
import sys; sys.path.insert(0, '.')
from common_det import *
MSIZES = {E[i].number_of_nodes() for i in range(len(E)) if i not in (0, 2)}
def _bridges(n, adj, rem):
    disc = [-1] * n; low = [0] * n; t = 0; out = []
    for s in range(n):
        if disc[s] != -1: continue
        if s != 0: return None                       # disconnected
        disc[s] = low[s] = t; t += 1
        stack = [(s, -1, iter(adj[s]))]
        while stack:
            v, pe, it = stack[-1]
            adv = False
            for (w, eid) in it:
                if eid in rem or eid == pe: continue
                if disc[w] == -1:
                    disc[w] = low[w] = t; t += 1
                    stack.append((w, eid, iter(adj[w]))); adv = True; break
                elif disc[w] < low[v]: low[v] = disc[w]
            if not adv:
                stack.pop()
                if stack:
                    u = stack[-1][0]
                    if low[v] < low[u]: low[u] = low[v]
                    if low[v] > disc[u]: out.append(pe)
    return out
def p4star_fast(G):
    nodes = list(G); idx = {v: i for i, v in enumerate(nodes)}; n = len(nodes)
    edges = [(idx[a], idx[b]) for a, b in G.edges()]; m = len(edges)
    adj = [[] for _ in range(n)]
    for eid, (a, b) in enumerate(edges): adj[a].append((b, eid)); adj[b].append((a, eid))
    deg = [len(x) for x in adj]
    cuts = set()
    for e in range(m):
        br = _bridges(n, adj, {e})
        if br is None: continue
        for g in br: cuts.add(frozenset((e, g)))
        for f in range(e + 1, m):
            br2 = _bridges(n, adj, {e, f})
            if br2 is None: continue
            for g in br2: cuts.add(frozenset((e, f, g)))
    seen = set(); found = []
    for F in cuts:
        # components of H - F
        comp = [-1] * n; c = 0
        for s in range(n):
            if comp[s] != -1: continue
            comp[s] = c; st = [s]
            while st:
                v = st.pop()
                for (w, eid) in adj[v]:
                    if eid in F or comp[w] != -1: continue
                    comp[w] = c; st.append(w)
            c += 1
        for cc in range(c):
            Z = frozenset(v for v in range(n) if comp[v] == cc)
            if Z in seen or len(Z) not in MSIZES: continue
            seen.add(Z)
            cut = [eid for eid, (a, b) in enumerate(edges) if (a in Z) != (b in Z)]
            if len(cut) not in (2, 3): continue
            i = member_index(G.subgraph([nodes[v] for v in Z]))
            if i is None or i in (0, 2): continue
            outs = {edges[eid][0] if edges[eid][0] not in Z else edges[eid][1] for eid in cut}
            if any(deg[o] < 3 for o in outs): continue
            if len(outs) > (3 if i == 1 else 2): continue
            found.append((i, sorted((nodes[v] for v in Z), key=str)))
    return found
