"""Shared tools for the T1 two-member-grandchild analysis."""
import pickle, itertools, collections
import networkx as nx
from decimal import Decimal as D, getcontext
getcontext().prec = 50
import os; EPATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "E_general.pkl")
E = pickle.load(open(EPATH, "rb"))
mu = D(24) ** (D(1) / D(14)); th = D(22) / D(25); th0 = D(108) ** (D(-1) / D(42))
cs = mu ** 2 / (3 * th ** 4)
def psi(d): return th ** (3 - d) if d <= 3 else th0 ** (3 - d)
def r(d): return th if d <= 3 else th0
NAMES = {0: "K2", 1: "C6", 2: "M8", 3: "theta333", 4: "C8", 5: "E5(10)", 6: "E6(12)", 7: "E7(C6-C6)",
         8: "E8(12)", 9: "E9(14)", 10: "E10(C6-thetaInt)", 11: "E11(theta+P2)", 12: "theta3333",
         13: "E13(C6-thetaPole)", 14: "E14(theta-theta)"}
_buckets = collections.defaultdict(list)
for i, G in enumerate(E):
    _buckets[(G.number_of_nodes(), G.number_of_edges(), tuple(sorted(d for _, d in G.degree())))].append(i)
def member_index(G):
    """index in E of a graph isomorphic to G, or None"""
    key = (G.number_of_nodes(), G.number_of_edges(), tuple(sorted(d for _, d in G.degree())))
    for i in _buckets.get(key, []):
        if nx.is_isomorphic(G, E[i]): return i
    return None
def pm(G):
    if G.number_of_nodes() % 2: return 0
    tot = 1
    for comp in nx.connected_components(G):
        H = G.subgraph(comp)
        if len(comp) == 1: return 0
        A, B = nx.bipartite.sets(H)
        if len(A) != len(B): return 0
        Bl = {b: i for i, b in enumerate(B)}
        order = [v for v in nx.bfs_tree(H, next(iter(A))) if v in A]
        dp = {0: 1}
        for a in order:
            nb = [Bl[b] for b in H[a]]; nd = collections.defaultdict(int)
            for m, c in dp.items():
                for j in nb:
                    if not (m >> j) & 1: nd[m | (1 << j)] += c
            dp = nd
            if not dp: return 0
        tot *= sum(dp.values())
    return tot
def Psi(G):
    p = mu ** G.number_of_nodes()
    for _, d in G.degree(): p *= psi(d)
    return p
def hval(G): return D(pm(G)) / Psi(G)
HE = [hval(G) for G in E]
def bprime(G):
    """induction-hypothesis bound b'(G) = prod over components: h if member, c* if min deg <= 2, else 1.
    Returns (value, list of member indices among components)."""
    val = D(1); mem = []
    for comp in nx.connected_components(G):
        K = G.subgraph(comp)
        i = member_index(K)
        if i is not None: val *= HE[i]; mem.append(i)
        elif min(d for _, d in K.degree()) <= 2: val *= cs
        else: val *= 1
    return val, mem
def c4free(G):
    for v in G:
        nb = list(G[v])
        for a, b in itertools.combinations(nb, 2):
            if len((set(G[a]) & set(G[b])) - {v}) > 0: return False
    return True
