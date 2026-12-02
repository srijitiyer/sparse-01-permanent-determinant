"""Shared tools for the determinant T1 two-member-grandchild analysis (4-cycles allowed, containment rule R⊆)."""
import pickle, itertools, collections
import networkx as nx
from decimal import Decimal as D, getcontext
getcontext().prec = 50
import os; EPATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "E_det.pkl")
E = pickle.load(open(EPATH, "rb"))
mu = D(24) ** (D(1) / D(14)); th = D(22) / D(25); th0 = D(108) ** (D(-1) / D(42))
cs = mu ** 2 / (3 * th ** 4)
def psi(d): return th ** (3 - d) if d <= 3 else th0 ** (3 - d)
def r(d): return th if d <= 3 else th0
NAMES = {0: "K2", 1: "C6", 2: "M8", 3: "theta333", 4: "E4(10,3^4)", 5: "E5(12)", 6: "E6(C6-C6)", 7: "E7(14)",
         8: "E8(C6-thetaInt)", 9: "E9(theta+P2)", 10: "theta3333", 11: "E11(C6-thetaPole)", 12: "E12(theta-theta)",
         13: "E13(new10,C4)"}
_buckets = collections.defaultdict(list)
for i, G in enumerate(E):
    _buckets[(G.number_of_nodes(), G.number_of_edges(), tuple(sorted(d for _, d in G.degree())))].append(i)
def member_index(G):
    key = (G.number_of_nodes(), G.number_of_edges(), tuple(sorted(d for _, d in G.degree())))
    for i in _buckets.get(key, []):
        if nx.is_isomorphic(G, E[i]): return i
    return None
def det_abs(G):
    """|det| of the biadjacency matrix (0 if unbalanced / not bipartite-balanced); product over components."""
    if G.number_of_nodes() == 0: return 1
    tot = 1
    for comp in nx.connected_components(G):
        K = G.subgraph(comp)
        if len(comp) == 1: return 0
        A, B = nx.bipartite.sets(K)
        if len(A) != len(B): return 0
        A = sorted(A, key=str); B = sorted(B, key=str); n = len(A)
        M = [[1 if K.has_edge(a, b) else 0 for b in B] for a in A]
        sign = 1; prev = 1
        for k in range(n - 1):
            if M[k][k] == 0:
                sw = next((i for i in range(k + 1, n) if M[i][k] != 0), None)
                if sw is None: return 0
                M[k], M[sw] = M[sw], M[k]; sign = -sign
            for i in range(k + 1, n):
                for j in range(k + 1, n):
                    M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // prev
            prev = M[k][k]
        tot *= abs(M[n - 1][n - 1])
        if tot == 0: return 0
    return tot
def Psi(G):
    p = mu ** G.number_of_nodes()
    for _, d in G.degree(): p *= psi(d)
    return p
def hval(G): return D(det_abs(G)) / Psi(G)
HE = [hval(G) for G in E]
def bprime(G):
    val = D(1); mem = []
    for comp in nx.connected_components(G):
        K = G.subgraph(comp)
        i = member_index(K)
        if i is not None: val *= HE[i]; mem.append(i)
        elif min(d for _, d in K.degree()) <= 2: val *= cs
    return val, mem
def containment(G):
    """R⊆ on a complete graph: distinct same-side a, b with |N(a)| >= 2 and N(a) ⊆ N(b). Returns a witness or None."""
    for a in G:
        Na = set(G[a])
        if len(Na) < 2: continue
        cand = None
        for v in Na:
            s = set(G[v]) - {a}
            cand = s if cand is None else cand & s
            if not cand: break
        if cand: return (a, next(iter(cand)))
    return None
