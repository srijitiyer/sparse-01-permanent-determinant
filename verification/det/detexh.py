"""Exhaustive connected bipartite graphs WITH C4 allowed (max degree <= 4) up to maxv vertices; for each balanced one
compute |det| of the biadjacency matrix and test the general potential bound (c* for min degree <= 2, 1 otherwise),
reporting exceptions that contain a C4."""
import sys, itertools, collections, time, pickle
import networkx as nx, numpy as np
sys.path.insert(0, "../perm")
from exactg import exc1, exc2, hval
def det_bip(G):
    A, B = nx.bipartite.sets(G)
    if len(A) != len(B): return 0
    A = sorted(A); B = sorted(B); M = np.zeros((len(A), len(B)), dtype=object)
    for i, a in enumerate(A):
        for j, b in enumerate(B):
            if G.has_edge(a, b): M[i, j] = 1
    # exact integer determinant by fraction-free elimination (Bareiss)
    n = len(A); M = [[int(x) for x in row] for row in M]; sign = 1; prev = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            sw = next((i for i in range(k + 1, n) if M[i][k] != 0), None)
            if sw is None: return 0
            M[k], M[sw] = M[sw], M[k]; sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // prev
        prev = M[k][k]
    return abs(sign * M[n - 1][n - 1])
def has_c4(G): return any(len(set(G[a]) & set(G[b])) > 1 for u in G for a, b in itertools.combinations(list(G[u]), 2))
def grow(maxv, Dmax=4):
    Dmax = int(__import__("os").environ.get("DMAX", Dmax))
    cur = [nx.empty_graph(1)]
    for m in range(1, maxv):
        buckets = collections.defaultdict(list)
        for G in cur:
            col = nx.bipartite.color(G) if G.number_of_nodes() > 1 else {0: 0}
            for c in (0, 1):
                avail = [u for u in G if G.degree(u) < Dmax and col[u] == c]
                for r in range(1, Dmax + 1):
                    for S in itertools.combinations(avail, r):
                        H = G.copy(); H.add_node(m); H.add_edges_from((m, u) for u in S)
                        key = nx.weisfeiler_lehman_graph_hash(H, iterations=4)
                        if any(nx.is_isomorphic(H, X) for X in buckets[key]): continue
                        buckets[key].append(H)
        cur = [G for l in buckets.values() for G in l]
        yield m + 1, cur
def _main():
  t0 = time.time(); exc = []
  for v, gs in grow(int(sys.argv[1])):
      if v % 2: continue
      nexc = 0; worst = 0
      for G in gs:
          if not has_c4(G): continue
          d = det_bip(G)
          if d == 0: continue
          n = v // 2; degs = [x for _, x in G.degree()]
          cls = 1 if min(degs) <= 2 else 2
          bad = exc1(d, n, degs) if cls == 1 else exc2(d, n, degs)
          worst = max(worst, hval(d, n, degs, cls))
          if bad: nexc += 1; exc.append((v, tuple(sorted(degs)), d))
      print(f"v={v}: {len(gs)} graphs; C4-containing exceptions for det: {nexc}; worst h_det/bound {worst:.4f} ({time.time()-t0:.0f}s)", flush=True)
  print(exc[:20])

if __name__ == "__main__": _main()
