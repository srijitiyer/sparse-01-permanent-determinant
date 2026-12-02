"""Exhaustive check of graphs H = Z + R + F, Z, R in E, F a set of k in {2,3} cut edges (all patterns, including
shared endpoints), C4-free, min degree >= 2.  Reports h(H)/bound and any exceptional H not isomorphic to a member.
Exact test via 42nd powers (own implementation)."""
import itertools, pickle, sys, time, collections
from fractions import Fraction as F
import networkx as nx
sys.path.insert(0, "..")
from bplib import pm
from identities import pm_bf

TH = F(22, 25)


def dpm(degs):
    return sum(3 - d for d in degs if d <= 3), sum(d - 3 for d in degs if d >= 4)


def exceptional(p, nverts, degs):
    n = nverts // 2; Dp, Dm = dpm(degs)
    if min(degs) <= 2:   # pm > c* Psi  <=>  (3p)^42 > 24^(6n+6) 108^Dm theta^(42(Dp-4))
        return F(3 * p) ** 42 > F(24) ** (6 * n + 6) * F(108) ** Dm * TH ** (42 * (Dp - 4))
    return F(p) ** 42 > F(24) ** (6 * n) * F(108) ** Dm * TH ** (42 * Dp)


def ratio(p, nverts, degs):
    mu = 24 ** (1 / 14); th0 = 108 ** (-1 / 42); Dp, Dm = dpm(degs)
    P = mu ** nverts * 0.88 ** Dp * th0 ** (-Dm)
    b = mu ** 2 / (3 * 0.88 ** 4) if min(degs) <= 2 else 1.0
    return p / P / b


def c4free(H):
    for u in H:
        nb = list(H[u])
        for a, b in itertools.combinations(nb, 2):
            if len(set(H[a]) & set(H[b])) > 1: return False
    return True


E = pickle.load(open("../E_general.pkl", "rb"))
E = [nx.convert_node_labels_to_integers(X) for X in E]


def inE(H):
    return any(X.number_of_nodes() == H.number_of_nodes() and nx.is_isomorphic(H, X) for X in E)


def run(zi, ri, k, budget):
    Z, R = E[zi], E[ri]
    nz = Z.number_of_nodes()
    G0 = nx.disjoint_union(Z, R)
    cz = nx.bipartite.color(Z); cr = nx.bipartite.color(R)
    seen = collections.defaultdict(list); worst = (0, None); newexc = []; cnt = 0; t0 = time.time()
    for orient in (0, 1):
        cand = [(z, nz + r) for z in Z for r in R if (cz[z] ^ cr[r]) == (1 - orient)]
        for Fs in itertools.combinations(cand, k):
            if time.time() - t0 > budget: return worst, newexc, cnt, True
            H = G0.copy(); H.add_edges_from(Fs)
            degs = [d for _, d in H.degree()]
            if min(degs) < 2 or max(degs) > 6: continue
            if not c4free(H): continue
            key = nx.weisfeiler_lehman_graph_hash(H, iterations=3)
            if any(nx.is_isomorphic(H, X) for X in seen[key]): continue
            seen[key].append(H); cnt += 1
            p = pm(H)
            v = ratio(p, H.number_of_nodes(), degs)
            if v > worst[0]: worst = (v, sorted(Fs))
            if exceptional(p, H.number_of_nodes(), degs) and not inE(H):
                newexc.append((H.number_of_nodes(), p, sorted(degs), sorted(Fs)))
    return worst, newexc, cnt, False


if __name__ == "__main__":
    # sanity: bplib.pm vs brute force
    import random
    rng = random.Random(3)
    for X in E:
        assert pm(X) == pm_bf(X)
    print("bplib.pm agrees with brute force on all members of E")
    zs = [int(x) for x in sys.argv[1].split(",")]; rs = [int(x) for x in sys.argv[2].split(",")]
    ks = [int(x) for x in sys.argv[3].split(",")]; budget = float(sys.argv[4])
    for k in ks:
        for zi in zs:
            for ri in rs:
                if ri < zi and ri in zs and zi in rs: continue
                w, ne, cnt, cut = run(zi, ri, k, budget)
                print(f"k={k} Z#{zi}({E[zi].number_of_nodes()}v) R#{ri}({E[ri].number_of_nodes()}v): {cnt} graphs{' (TIME CUT)' if cut else ''}, worst h/bound {w[0]:.5f}, new exceptional {ne[:3]}", flush=True)
