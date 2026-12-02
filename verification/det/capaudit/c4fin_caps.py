import os
"""Cap audit: c4fin_c2.py caps.  (a) two members: c's optional attachments limited to min(|optc|, 6) -- vacuous iff
|optc| <= 6 for every pair/orientation; (b) at most two members -- every member of min degree 2 has >= 3 degree-2
vertices on each side, each forcing an edge to r (deg r <= 6 on a good 4-cycle)."""
import pickle, itertools
import networkx as nx
E = [nx.convert_node_labels_to_integers(X) for X in pickle.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "E_det.pkl"), "rb"))]
E2 = [X for X in E if min(d for _, d in X.degree()) >= 2]
def side_counts(Z, o):
    col = nx.bipartite.color(Z); rows = [v for v in Z if col[v] == o]; cols = [v for v in Z if col[v] != o]
    return sum(1 for v in rows if Z.degree(v) > 2), sum(1 for v in cols if Z.degree(v) == 2)
mx = 0; minforced = 99
for Z1, Z2 in itertools.combinations_with_replacement(E2, 2):
    for o1 in (0, 1):
        for o2 in (0, 1):
            mx = max(mx, side_counts(Z1, o1)[0] + side_counts(Z2, o2)[0])
for Z in E2:
    for o in (0, 1): minforced = min(minforced, side_counts(Z, o)[1])
print(f"max |optc| over two-member configurations: {mx} (cap 6 is vacuous iff <= 6)")
print(f"min number of forced r-edges per member (degree-2 columns): {minforced} -> at most {6 // minforced} members with deg r <= 6")
