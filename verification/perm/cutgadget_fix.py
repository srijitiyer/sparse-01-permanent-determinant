"""Corrected P4* gadget (30 Nov 2026), for both the permanent (C4-free) and the determinant setting.
Fixes found by the second determinant audit:
 (1) outside endpoints may be adjacent (to each other); a used endpoint's R-neighbours that are other used endpoints are
     deleted, not 'dropping'; an unused endpoint adjacent to a used one loses one more edge;
 (2) component bound for R - O_U: at most floor(b/2) components (b = edges from R - O_U to O_U, plus unused endpoints'
     cut edges), each exceptional at worst (h <= 1.1031);
 (3) refinement for the term with no cut edge used: R = H - Z is connected (else a bridge, P3) and is a member only if H is
     a join of two members (checked exactly by pairjoin); so its bound is c* if an endpoint drops to degree <= 2, else 1.
Usage: cutgadget_fix.py perm|det NBLK"""
import itertools, pickle, sys
import networkx as nx
from decimal import Decimal as D, getcontext
getcontext().prec = 40
MODE = sys.argv[1]; NBLK = int(sys.argv[2]); REFINE = len(sys.argv) < 4 or sys.argv[3] != 'norefine'; KMIN = 2 if 'k2' in sys.argv else 1
sys.path.insert(0, ".")
sys.path.insert(0, "../det")
if MODE == "perm":
    from bplib import pm as count
    Epath = "./E_general.pkl"
    def excluded(H):
        for u in H:
            for a, b in itertools.combinations(list(H[u]), 2):
                if len(set(H[a]) & set(H[b])) > 1: return True      # not C4-free
        return False
else:
    from detcol import det_any as count
    from containment import has_containment
    Epath = "../det/E_det.pkl"
    def excluded(H): return has_containment(H, 5000)                 # containment rule pre-empts
mu = D(24) ** (D(1) / D(14)); th = D(22) / D(25); th0 = D(108) ** (D(-1) / D(42)); cs = mu ** 2 / (3 * th ** 4)
def psi(d): return th ** (3 - d) if d <= 3 else th0 ** (3 - d)
hE = D("1.10310")
def set_partitions(s):
    if not s: yield []; return
    first, rest = s[0], s[1:]
    for p in set_partitions(rest):
        yield [[first]] + p
        for i in range(len(p)): yield p[:i] + [[first] + p[i]] + p[i + 1:]
def check(Z, nblk, kmax=3):
    Z = nx.convert_node_labels_to_integers(Z); col = nx.bipartite.color(Z); V = list(Z)
    cache = {}
    def cZ(rem):
        k = frozenset(rem)
        if k not in cache:
            W = Z.copy(); W.remove_nodes_from(rem); cache[k] = abs(count(W)) if W.number_of_nodes() else 1
        return cache[k]
    worst = D(0); warg = None
    for k in range(KMIN, kmax + 1):
        for zs in itertools.combinations_with_replacement(V, k):
            if any(Z.degree(z) + zs.count(z) > 6 for z in set(zs)): continue
            for part in [p for p in set_partitions(list(range(k))) if len(p) <= nblk]:
                ok = True
                for blk in part:
                    ends = [zs[i] for i in blk]
                    if len(set(ends)) < len(ends) or len({col[e] for e in ends}) > 1: ok = False; break
                if not ok: continue
                degZ = {z: Z.degree(z) + zs.count(z) for z in V}
                PsiZ = mu ** len(V)
                for z in V: PsiZ *= psi(degZ[z])
                target = cs if any(degZ[z] <= 2 for z in V) else D(1)
                oside = [1 - col[zs[b[0]]] for b in part]
                pairs = [(i, j) for i, j in itertools.combinations(range(len(part)), 2) if oside[i] != oside[j]]
                cdeg = [len(b) for b in part]
                for adjmask in range(1 << len(pairs)):
                    adj = [pairs[t] for t in range(len(pairs)) if adjmask >> t & 1]
                    nadj = [0] * len(part)
                    for i, j in adj: nadj[i] += 1; nadj[j] += 1
                    for dx in itertools.product(*[range(max(3, cdeg[j] + nadj[j] + 1), 7) for j in range(len(part))]):
                        H = Z.copy(); dm = 5000
                        for jb, blk in enumerate(part):
                            for i in blk: H.add_edge(1000 + jb, zs[i])
                        for i, j in adj: H.add_edge(1000 + i, 1000 + j)
                        for jb in range(len(part)):
                            while H.degree(1000 + jb) < dx[jb]: H.add_edge(1000 + jb, dm); dm += 1
                        if excluded(H): continue
                        tot = D(0)
                        for U in itertools.product(*[[None] + list(b) for b in part]):
                            used = [u for u in U if u is not None]; zu = [zs[u] for u in used]
                            if len(set(zu)) < len(zu): continue
                            pz = cZ(zu)
                            if pz == 0: continue
                            usedj = [j for j in range(len(part)) if U[j] is not None]
                            rfac = D(1); bnd = 0
                            for j in range(len(part)):
                                d = dx[j]; c = cdeg[j]
                                if U[j] is None:
                                    lost = c + sum(1 for (a, b) in adj if (a == j and b in usedj) or (b == j and a in usedj))
                                    rfac *= psi(d - lost) / psi(d) if d - lost >= 0 else D(0)
                                    bnd += c
                                else:
                                    au = sum(1 for (a, b) in adj if (a == j and b in usedj) or (b == j and a in usedj))
                                    an = sum(1 for (a, b) in adj if (a == j and b not in usedj) or (b == j and a not in usedj))
                                    rfac *= mu ** -1 / psi(d) * th0 ** (d - c - au - an)
                                    bnd += d - c - au
                            if not used:
                                mult = (cs if any(dx[j] - cdeg[j] <= 2 for j in range(len(part))) else D(1)) if REFINE else D(1)
                            else:
                                mult = hE ** max(1, bnd // 2)
                            tot += D(pz) / PsiZ * rfac * mult
                        val = tot / target
                        if val > worst: worst, warg = val, (k, zs, part, dx, adj)
    return worst, warg
E = pickle.load(open(Epath, "rb"))
for Z in E:
    ds = sorted(d for _, d in Z.degree())
    if ds in ([1, 1], [1, 2, 2, 2, 2, 2, 2, 3]): continue          # K2, M8: excluded from P4*
    if not REFINE and ds in ([2] * 6, [2] * 6 + [3, 3]): continue   # C6, theta: refinement needed, joins checked by pairjoin
    nb = 3 if ds == [2] * 6 else NBLK
    w, a = check(Z, nb)
    print(f"{MODE} |Z|={Z.number_of_nodes():2d} {ds}: worst refined gadget {float(w):.5f} {'ok' if w <= 1 else 'BAD'} {a if w > 1 else ''}", flush=True)
