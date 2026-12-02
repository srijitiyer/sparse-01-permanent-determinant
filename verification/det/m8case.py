"""The remaining determinant split failures: M8 as a component of C2 for L=2 threads with ends (3,3) / (3,4).
For each, test the cut rule P4* exactly on that specific attachment pattern (M8 side exact, other side worst case)."""
import itertools, pickle, sys
import networkx as nx
sys.path.insert(0, "../perm")
from decimal import Decimal as D
import multicomp_det as MD
from goodc4 import has_good_c4
E = MD.E
M8 = [X for X in E if sorted(d for _, d in X.degree()) == [1, 2, 2, 2, 2, 2, 2, 3]][0]
Z = nx.convert_node_labels_to_integers(M8); col = nx.bipartite.color(Z); N = 8
print("M8 edges:", sorted(Z.edges()), "degrees:", dict(Z.degree()))
