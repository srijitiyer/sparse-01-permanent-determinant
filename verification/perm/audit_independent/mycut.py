"""Own re-implementation of the P4* margin (exact Z side, worst-case R side), comparing the component count used in
cutgadget_full1.py (max(1, bd//2)) with the correct maximum u_N + (bd - u_N)//2, where u_N = number of unused
outside endpoints (a component of R - X_U containing an unused endpoint needs only ONE edge from X_U, since R is
connected and that component also reaches Z through the unused endpoint)."""
import itertools, pickle, sys
from decimal import Decimal as D, getcontext
import networkx as nx
sys.path.insert(0, "..")
from bplib import pm
from myfactors import MU, TH, TH0, CS, psi
getcontext().prec = 40
HE = D("1.10310")


def partitions(s):
    if not s: yield []; return
    f, rest = s[0], s[1:]
    for p in partitions(rest):
        yield [[f]] + p
        for i in range(len(p)): yield p[:i] + [[f] + p[i]] + p[i + 1:]


def check(Z, maxblocks, maxdeg=6):
    Z = nx.convert_node_labels_to_integers(Z); col = nx.bipartite.color(Z)
    dist = dict(nx.all_pairs_shortest_path_length(Z)); V = list(Z)
    cache = {}

    def pmz(rem):
        k = frozenset(rem)
        if k not in cache:
            W = Z.copy(); W.remove_nodes_from(rem); cache[k] = pm(W) if W.number_of_nodes() else 1
        return cache[k]
    worst_old = (D(0), None); worst_new = (D(0), None); always_low = True
    for k in (1, 2, 3):
        for zs in itertools.combinations_with_replacement(V, k):
            if any(Z.degree(z) + zs.count(z) > maxdeg for z in set(zs)): continue
            for part in partitions(list(range(k))):
                if len(part) > maxblocks: continue
                good = True
                for blk in part:
                    ends = [zs[i] for i in blk]
                    if len(set(ends)) < len(ends) or len({col[e] for e in ends}) > 1 or \
                       any(dist[a][b] == 2 for a, b in itertools.combinations(ends, 2)):
                        good = False; break
                if not good: continue
                degH = {z: Z.degree(z) + zs.count(z) for z in V}
                PsiZ = MU ** len(V)
                for z in V: PsiZ *= psi(degH[z])
                low = any(degH[z] <= 2 for z in V)
                always_low &= low
                target = CS if low else D(1)
                cdeg = [len(b) for b in part]
                for dx in itertools.product(*[range(max(3, c + 1), maxdeg + 1) for c in cdeg]):
                    tot_old = D(0); tot_new = D(0)
                    for U in itertools.product(*[[None] + list(b) for b in part]):
                        used = [u for u in U if u is not None]
                        zu = [zs[u] for u in used]
                        if len(set(zu)) < len(zu): continue
                        p = pmz(zu)
                        if p == 0: continue
                        rf = D(1)
                        for j in range(len(part)):
                            if U[j] is None:
                                rf *= psi(dx[j] - cdeg[j]) / psi(dx[j])
                            else:
                                rf *= MU ** -1 / psi(dx[j]) * TH0 ** (dx[j] - cdeg[j])
                        base = D(p) / PsiZ * rf
                        if not used:
                            m_old = m_new = D(1)
                        else:
                            bd = sum(dx[j] - cdeg[j] for j in range(len(part)) if U[j] is not None)
                            uN = sum(1 for j in range(len(part)) if U[j] is None)
                            m_old = HE ** max(1, bd // 2)
                            m_new = HE ** max(1, uN + (bd - uN) // 2 if bd >= uN else bd)
                        tot_old += base * m_old; tot_new += base * m_new
                    vo, vn = tot_old / target, tot_new / target
                    if vo > worst_old[0]: worst_old = (vo, (zs, part, dx))
                    if vn > worst_new[0]: worst_new = (vn, (zs, part, dx))
    return worst_old, worst_new, always_low


if __name__ == "__main__":
    E = pickle.load(open("../E_general.pkl", "rb"))
    for i, Z in enumerate(E):
        if i in (0, 2): continue          # K2, M8 excluded from P4*
        mb = 3 if (Z.number_of_nodes() == 6) else 2
        wo, wn, al = check(Z, mb)
        flag = "FAIL" if wn[0] > 1 else "ok"
        print(f"#{i} |Z|={Z.number_of_nodes()} h-target-low-always={al}: script-count {float(wo[0]):.5f}  corrected {float(wn[0]):.5f} {flag} {wn[1] if wn[0] > 1 else ''}", flush=True)
