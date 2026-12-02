"""Cut rules with one exceptional side: H has an edge cut of size k in {1,2,3} whose side Z is (isomorphic to) an
exceptional graph; the other side R is arbitrary.  pm(H) = sum over valid sets U of used cut edges of
pm(Z - V_Z(U)) pm(R - V_R(U)).  Z-parts are exact; R-parts are bounded by (class bound) * Psi with the worst
choice of outside degrees (2..6) and neighbour types.  Prints the worst h(H)/target per exceptional graph."""
import itertools, pickle, sys
import networkx as nx
from decimal import Decimal as D, getcontext
import sys as _s; _s.path.insert(0, '../perm')
from detcol import det_any as pm
from containment import has_containment as _hc
has_good_c4 = lambda H: _hc(H, 5000)   # PATCHED: only the containment rule pre-empts
getcontext().prec = 40
mu = D(24) ** (D(1) / D(14)); th = D(22) / D(25); th0 = D(108) ** (D(-1) / D(42)); cs = mu ** 2 / (3 * th ** 4)
def psi(d): return th ** (3 - d) if d <= 3 else th0 ** (3 - d)
def r(d): return th if d <= 3 else th0
WB = {}
def check(Z, kmax=3):
    Z = nx.convert_node_labels_to_integers(Z); col = nx.bipartite.color(Z); dist = dict(nx.all_pairs_shortest_path_length(Z))
    V = list(Z.nodes()); worst = (D(0), None); WB.clear()
    pmcache = {}
    def pmZ(rem):
        key = frozenset(rem)
        if key not in pmcache:
            W = Z.copy(); W.remove_nodes_from(rem); pmcache[key] = pm(W) if W.number_of_nodes() else 1
        return pmcache[key]
    for k in range(1, kmax + 1):
        for zs in itertools.combinations_with_replacement(V, k):          # Z-ends of the cut edges (with repetition)
            if any(Z.degree(z) + zs.count(z) > 6 for z in set(zs)): continue
            # outside ends: a set partition of the k edges into outside vertices; edges sharing an outside vertex
            # must have Z-ends of the same class, pairwise not at distance 2 (and distinct)
            for part in [p for p in set_partitions(list(range(k))) if len(p) <= NBLK]:
                okp = True
                for blk in part:
                    ends = [zs[i] for i in blk]
                    if len(set(ends)) < len(ends) or len({col[e] for e in ends}) > 1: okp = False; break
                    pass
                if not okp: continue
                # a Z-vertex with two cut edges must go to two different outside vertices that... fine (no C4: they are
                # distinct outside vertices adjacent to the same z; C4 would need another common neighbour - ignored, worst case)
                degZ = {z: Z.degree(z) + zs.count(z) for z in V}
                PsiZ = mu ** len(V)
                for z in V: PsiZ *= psi(degZ[z])
                zlow = any(degZ[z] <= 2 for z in V)
                target = cs if zlow else D(1)
                xs = part   # outside vertex j owns edges in block j
                cdeg = [len(b) for b in xs]
                for dx in itertools.product(*[range(max(3, c + 1), 7) for c in cdeg]):
                    Hloc = Z.copy(); _o = 1000; _dum = 5000
                    for jb, blk in enumerate(part):
                        for i in blk: Hloc.add_edge(_o, zs[i])
                        for _ in range(dx[jb] - len(blk)): Hloc.add_edge(_o, _dum); _dum += 1
                        _o += 1
                    if has_good_c4(Hloc): continue
                    tot_a = D(0)
                    # used sets U: matchings in the cut (each outside vertex at most one used edge, each z at most once)
                    for U in itertools.product(*[[None] + list(b) for b in xs]):
                        used = [u for u in U if u is not None]
                        zu = [zs[u] for u in used]
                        if len(set(zu)) < len(zu): continue
                        pz = pmZ(zu)
                        if pz == 0: continue
                        WZ = mu ** (len(V) - len(zu))
                        W = Z.copy(); W.remove_nodes_from(zu)
                        # Psi of Z - zu uses degrees inside H minus removed: vertices keep their cut edges to unused outside ends?
                        # In R-part accounting we bound pm(R - used outside) only; Z-part pm(Z - zu) counts matchings of Z - zu
                        # (cut edges not used).  Normalise by PsiZ (H-degrees), as Psi(H) = PsiZ * PsiR.
                        zfac = D(pz) / PsiZ
                        rfac = D(1)
                        for j, b in enumerate(xs):
                            d = dx[j]; c = cdeg[j]
                            if U[j] is None:
                                rem = d - c
                                if rem <= 0: rfac = D(0); break
                                rfac *= psi(rem) / psi(d)
                            else:
                                rfac *= mu ** -1 / psi(d)
                                for _ in range(d - c): rfac *= th0        # its other R-neighbours drop (worst: high)
                        # multiplier: the R-piece may have exceptional components (each h <= hE); a piece with removed outside
                        # vertices has at most floor(boundary/2) components; the piece with nothing removed is connected
                        if not used: mult = D(1)
                        else:
                            bd = sum(dx[j] - cdeg[j] for j in range(len(xs)) if U[j] is not None)
                            mult = D("1.10310") ** max(1, bd // 2)
                        tot_a += zfac * rfac * mult
                    val = tot_a / target
                    if val > worst[0]: worst = (val, (k, zs, xs, dx))
                    nb = (len(xs), max(len(b) for b in xs))
                    if val > WB.get(nb, (D(0), None))[0]: WB[nb] = (val, (k, zs, xs, dx))
    return worst
def set_partitions(s):
    if not s: yield []; return
    first, rest = s[0], s[1:]
    for p in set_partitions(rest):
        yield [[first]] + p
        for i in range(len(p)): yield p[:i] + [[first] + p[i]] + p[i + 1:]
NBLK = int(sys.argv[2]) if len(sys.argv) > 2 else 2
if __name__ == "__main__":
    E = pickle.load(open(sys.argv[1], "rb"))
    allw = []
    for Z in E:
        w, arg = check(Z)
        allw.append(w)
        print("   worst by number of outside endpoints:", {nb: (round(float(v[0]), 5), v[1]) for nb, v in sorted(WB.items())})
        print(f"|Z|={Z.number_of_nodes():2d} degrees {sorted(d for _, d in Z.degree())}: worst h(H)/target = {float(w):.5f}  {'BAD' if w > 1 else 'ok'}  {arg if w > 1 else ''}", flush=True)
    print("max:", float(max(allw)))
