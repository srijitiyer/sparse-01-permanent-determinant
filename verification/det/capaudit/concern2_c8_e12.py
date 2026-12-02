import os
"""Cap audit, concern 2: the permanent members that are NOT in E_det (|det| = 0 and |det| = 3).
Exact test of the class bound |det| <= b*Psi (b = c* for min degree <= 2, else 1) by 42nd powers (exactg.exc1/exc2),
plus the strong form |det| <= mu^{2n} theta0^{D} used for Theorem A."""
import pickle, sys
import networkx as nx
from fractions import Fraction as F
PERM = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "perm")
RUNS = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
sys.path.insert(0, PERM); sys.path.insert(0, RUNS)
from exactg import exc1, exc2, strong, hval
from detexh import det_bip
from bplib import pm
Ep = [nx.convert_node_labels_to_integers(X) for X in pickle.load(open(PERM + "/E_general.pkl", "rb"))]
Ed = [nx.convert_node_labels_to_integers(X) for X in pickle.load(open(RUNS + "/E_det.pkl", "rb"))]
inEd = lambda X: any(X.number_of_nodes() == Y.number_of_nodes() and nx.is_isomorphic(X, Y) for Y in Ed)
print(f"permanent E: {len(Ep)} members; E_det: {len(Ed)} members")
for X in Ep:
    d = det_bip(X); p = pm(X); n = X.number_of_nodes() // 2; degs = [k for _, k in X.degree()]
    cls = 1 if min(degs) <= 2 else 2
    exc_det = exc1(d, n, degs) if cls == 1 else exc2(d, n, degs)
    tag = "in E_det" if inEd(X) else "NOT in E_det"
    if not inEd(X) or not exc_det:
        hd = hval(d, n, degs, cls)
        print(f"|V|={X.number_of_nodes()} degs={sorted(degs)} pm={p} |det|={d} -> {tag}; class C{cls}; "
              f"det-exceptional (exact 42nd-power test): {exc_det}; |det|/(class bound*Psi) = {hd:.5f}; strong form holds: {strong(d, n, degs)}")
# the 10-vertex 4-cycle member of E_det must be the only E_det graph outside the permanent E
extra = [Y for Y in Ed if not any(Y.number_of_nodes() == X.number_of_nodes() and nx.is_isomorphic(X, Y) for X in Ep)]
print("E_det members not in the permanent E:", [(Y.number_of_nodes(), sorted(k for _, k in Y.degree()), det_bip(Y)) for Y in extra])
