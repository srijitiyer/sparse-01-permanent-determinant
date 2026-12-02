"""Which members of the permanent exceptional set remain exceptional for |det|?  (|det| <= pm always.)"""
import pickle, sys
import networkx as nx
sys.path.insert(0, "../perm")
from bplib import pm
from exactg import exc1, exc2, hval
from detexh import det_bip
E = pickle.load(open("../perm/E_general.pkl", "rb"))
for X in E:
    n = X.number_of_nodes() // 2; degs = [d for _, d in X.degree()]
    d = det_bip(X); p = pm(X)
    print(X.number_of_nodes(), sorted(degs), "pm", p, "|det|", d, "det-exceptional", exc1(d, n, degs), round(hval(d, n, degs, 1), 4))
