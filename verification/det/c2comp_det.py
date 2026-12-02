"""Determinant version of final_checks (6): can a member Z of E_det be a component of a child G - v - w (v ~ w) of a
graph G of minimum degree >= 3, with 4-cycles allowed?  Every vertex of Z of degree <= 2 needs one edge to {v, w}
(degree-1 vertices would need two: impossible without a triangle).  We enumerate the forced attachments, pad v and w
to every degree up to 6, and report configurations without a good 4-cycle."""
import itertools, pickle, sys
import networkx as nx
sys.path.insert(0, "../perm")
from goodc4 import has_good_c4
E = pickle.load(open("E_det.pkl", "rb")); unpre = []
for Z in E:
    Z = nx.convert_node_labels_to_integers(Z); col = nx.bipartite.color(Z)
    if any(Z.degree(v) <= 1 for v in Z): continue
    lows = [v for v in Z if Z.degree(v) == 2]
    for c in (0, 1):
        Av = [z for z in lows if col[z] == c]        # attached to v (v in the other class)
        Aw = [z for z in lows if col[z] != c]        # attached to w
        optv = [z for z in Z if col[z] == c and Z.degree(z) >= 3]; optw = [z for z in Z if col[z] != c and Z.degree(z) >= 3]
        for kv in range(0, len(optv) + 1):
          for Ov in itertools.combinations(optv, kv):
            for kw in range(0, len(optw) + 1):
              for Ow in itertools.combinations(optw, kw):
               for dv in range(max(3, len(Av) + len(Ov) + 1), 7):
                for dw in range(max(3, len(Aw) + len(Ow) + 1), 7):
                  H = Z.copy(); v, w = 1000, 1001; H.add_edge(v, w)
                  H.add_edges_from([(v, z) for z in list(Av) + list(Ov)] + [(w, z) for z in list(Aw) + list(Ow)])
                  dm = 5000
                  while H.degree(v) < dv: H.add_edge(v, dm); dm += 1
                  while H.degree(w) < dw: H.add_edge(w, dm); dm += 1
                  if not nx.is_bipartite(H): continue
                  if not has_good_c4(H): unpre.append((Z.number_of_nodes(), sorted(d for _, d in Z.degree()), dv, dw))
print("configurations not preempted by a good 4-cycle:", unpre[:10], len(unpre))
