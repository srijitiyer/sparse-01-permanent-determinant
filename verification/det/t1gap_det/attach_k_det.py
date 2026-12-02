"""Fact K, determinant version.  C is a member component of a T1 grandchild with N_H(C) = {u, w3}: the vertex w1 of C
(side Q, attached to u) gets one outside edge, the P-side vertices N3 ⊆ C get an edge to w3, nothing else.
Local validity: no leaf; no containment N(a) ⊆ N(b) (|N(a)| >= 2) among C ∪ {w3} (u, y, M, D cannot take part: see
analysis).  Report the largest |N3| per member and every valid N3 with |N3| >= 3."""
import sys; sys.path.insert(0, '.')
from common_det import *

def valid(Z, col, w1, N3):
    side_q = col[w1]
    NH = {}
    for a in Z:
        s = set(Z[a])
        if a == w1: s = s | {'u'}
        if a in N3: s = s | {'w3'}
        NH[a] = s
    NH['w3'] = set(N3) | {'y'}
    for a in Z:
        if len(NH[a]) < 2: return False                         # leaf in H
    # containment among same-side vertices of Z ∪ {w3} (w3 is on side Q)
    Q = [a for a in Z if col[a] == side_q] + ['w3']; P = [a for a in Z if col[a] != side_q]
    for grp in (Q, P):
        for a in grp:
            for b in grp:
                if a != b and len(NH[a]) >= 2 and NH[a] <= NH[b]: return False
    return True

if __name__ == "__main__":
  best = {}; big = []
  for i, Z in enumerate(E):
      col = nx.bipartite.color(Z)
      for w1 in Z:
          Pside = [v for v in Z if col[v] != col[w1]]
          for k in range(1, len(Pside) + 1):
              for N3 in itertools.combinations(Pside, k):
                  if valid(Z, col, w1, set(N3)):
                      if k > best.get(i, (0,))[0]: best[i] = (k, w1, N3)
                      if k >= 3: big.append((i, w1, N3))
  for i in range(len(E)):
      print(f"{i:2d} {NAMES[i]:20s} max k_C = {best.get(i, (0,))[0]}   example {best.get(i)}")
  print("\nvalid attachments with k_C >= 3:", len(big))
  for i, w1, N3 in big[:40]: print("  ", NAMES[i], "w1 =", w1, "N3 =", N3, "deg_C(w1) =", E[i].degree(w1))
