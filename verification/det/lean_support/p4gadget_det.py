"""The P4* cut gadget for |det|, exactly as the Lean frame model (ABWClosure4 `CutCheck`, with
`Cfg.gadgetD` of ABWDetRulesCut): a member G (one orientation; the transpose is covered by
transposing the whole configuration), a row endpoints (row endpoint i adjacent to the Z-columns
T i, 1..3 of them), b column endpoints (column endpoint j adjacent to the Z-rows S j), a + b <= nblk
(3 for C6 = E02, else 2), 2 or 3 cut edges in all, endpoint adjacencies D, endpoint degrees
d in [max(3, c + n), 6] (c cut edges, n adjacent endpoints).

gadget = sum over matchings U of cut edges of |det(Z - V(U))| * prod fac * mult(U), over psiZ * c*:
  fac(used, d, c, n, au) = mu^-1 psi(d)^-1 th0^(d-c-n)  if used,  psi(d-(c+au)) / psi(d) if not
  mult(U) = (c* if some endpoint has d - c <= 2 else 1) if U = {} else hE^max(1, bnd(U) // 2)
  bnd(U)  = sum over endpoints of (d - c - au if used else c).

Filters reported (each one valid in the determinant step):
  cont : no containment N(x) <= N(y), |N(x)| >= 2, where x is a vertex of Z or an endpoint with
         d = c + n (its whole neighbourhood is in the frame) and y any vertex of the frame
         (its frame neighbourhood is part of its neighbourhood);
  nout : the number of edges from the endpoints to the rest, sum (d - c - n); nout = 1 is a bridge,
         nout = 0 means H = Z + endpoints.
Usage: python3 p4gadget_det.py [member ...]"""
import itertools, sys
from fractions import Fraction
import os as _os; _LS = _os.path.dirname(_os.path.abspath(__file__))  # this folder: det/lean_support
sys.path.insert(0, _LS)
from detframes import M, T as transpose

mu = 24 ** (1 / 14); th = 22 / 25; th0 = 108 ** (-1 / 42); cs = mu ** 2 / (3 * th ** 4); hE = 1.1031
def psi(d): return th ** (3 - d) if d <= 3 else th0 ** (3 - d)

def det(F):
    n = len(F)
    if n == 0: return 1
    a = [[Fraction(x) for x in r] for r in F]; d = Fraction(1)
    for c in range(n):
        p = next((r for r in range(c, n) if a[r][c] != 0), None)
        if p is None: return 0
        if p != c: a[c], a[p] = a[p], a[c]; d = -d
        d *= a[c][c]
        for r in range(c + 1, n):
            f = a[r][c] / a[c][c]
            if f:
                for k in range(c, n): a[r][k] -= f * a[c][k]
    return abs(int(d))

PZ = {"E02", "E03", "E06", "E07", "E08", "E16", "E09", "E11", "E12", "E13", "E14", "E15"}

def subsets(n, sizes):
    for k in sizes:
        for s in itertools.combinations(range(n), k): yield frozenset(s)

def frames(G, nblk):
    n = len(G)
    for a in range(nblk + 1):
        for b in range(nblk + 1 - a):
            if a + b == 0: continue
            for Ts in itertools.product(list(subsets(n, (1, 2, 3))), repeat=a):
                ca = sum(len(t) for t in Ts)
                if ca > 3: continue
                for Ss in itertools.product(list(subsets(n, (1, 2, 3))), repeat=b):
                    k = ca + sum(len(s) for s in Ss)
                    if k not in (2, 3): continue
                    pairs = [(i, j) for i in range(a) for j in range(b)]
                    for dm in range(1 << len(pairs)):
                        D = {pairs[t] for t in range(len(pairs)) if dm >> t & 1}
                        nR = [sum(1 for j in range(b) if (i, j) in D) for i in range(a)]
                        nC = [sum(1 for i in range(a) if (i, j) in D) for j in range(b)]
                        rngR = [range(max(3, len(Ts[i]) + nR[i]), 7) for i in range(a)]
                        rngC = [range(max(3, len(Ss[j]) + nC[j]), 7) for j in range(b)]
                        for dr in itertools.product(*rngR):
                            for dc in itertools.product(*rngC):
                                yield a, b, Ts, Ss, D, nR, nC, dr, dc

def gadget(G, a, b, Ts, Ss, D, nR, nC, dr, dc, cache):
    n = len(G)
    edges = [("r", i, z) for i in range(a) for z in Ts[i]] + [("c", j, z) for j in range(b) for z in Ss[j]]
    # Z degrees in H
    zdR = [sum(G[z]) + sum(1 for j in range(b) if z in Ss[j]) for z in range(n)]
    zdC = [sum(G[x][z] for x in range(n)) + sum(1 for i in range(a) if z in Ts[i]) for z in range(n)]
    psiZ = mu ** (2 * n)
    for d in zdR + zdC: psiZ *= psi(d)
    low = any(dr[i] - len(Ts[i]) <= 2 for i in range(a)) or any(dc[j] - len(Ss[j]) <= 2 for j in range(b))
    tot = 0.0
    for r in range(len(edges) + 1):
        for U in itertools.combinations(edges, r):
            usedRe = [e[1] for e in U if e[0] == "r"]; usedCe = [e[1] for e in U if e[0] == "c"]
            zc_used = [e[2] for e in U if e[0] == "r"]; zr_used = [e[2] for e in U if e[0] == "c"]
            if len(set(usedRe)) < len(usedRe) or len(set(usedCe)) < len(usedCe): continue
            if len(set(zc_used)) < len(zc_used) or len(set(zr_used)) < len(zr_used): continue
            key = (frozenset(zr_used), frozenset(zc_used))
            if key not in cache:
                rows = [x for x in range(n) if x not in key[0]]; cols = [y for y in range(n) if y not in key[1]]
                cache[key] = det([[G[x][y] for y in cols] for x in rows]) if len(rows) == len(cols) else 0
            dz = cache[key]
            if dz == 0: continue
            fac = 1.0; bnd = 0
            for i in range(a):
                c = len(Ts[i]); used = i in usedRe
                au = sum(1 for j in range(b) if (i, j) in D and j in usedCe)
                if used:
                    fac *= mu ** -1 / psi(dr[i]) * th0 ** (dr[i] - c - nR[i]); bnd += dr[i] - c - au
                else:
                    dd = dr[i] - (c + au); fac *= psi(max(dd, 0)) / psi(dr[i]); bnd += c
            for j in range(b):
                c = len(Ss[j]); used = j in usedCe
                au = sum(1 for i in range(a) if (i, j) in D and i in usedRe)
                if used:
                    fac *= mu ** -1 / psi(dc[j]) * th0 ** (dc[j] - c - nC[j]); bnd += dc[j] - c - au
                else:
                    dd = dc[j] - (c + au); fac *= psi(max(dd, 0)) / psi(dc[j]); bnd += c
            mult = (cs if low else 1.0) if not U else hE ** max(1, bnd // 2)
            tot += dz * fac * mult
    return tot / (psiZ * cs)

def contained(G, a, b, Ts, Ss, D, nR, nC, dr, dc):
    """local containment: x (fully known) with |N(x)| >= 2 inside the frame neighbourhood of y"""
    n = len(G)
    rows = {("z", x): {("z", y) for y in range(n) if G[x][y]} | {("e", j) for j in range(b) if x in Ss[j]} for x in range(n)}
    full = {("z", x): True for x in range(n)}
    for i in range(a):
        rows[("e", i)] = {("z", z) for z in Ts[i]} | {("e", j) for j in range(b) if (i, j) in D}
        full[("e", i)] = dr[i] == len(Ts[i]) + nR[i]
    cols = {("z", y): {("z", x) for x in range(n) if G[x][y]} | {("e", i) for i in range(a) if y in Ts[i]} for y in range(n)}
    fullc = {("z", y): True for y in range(n)}
    for j in range(b):
        cols[("e", j)] = {("z", z) for z in Ss[j]} | {("e", i) for i in range(a) if (i, j) in D}
        fullc[("e", j)] = dc[j] == len(Ss[j]) + nC[j]
    for X, Fl in ((rows, full), (cols, fullc)):
        for x in X:
            if not Fl[x] or len(X[x]) < 2: continue
            for y in X:
                if y != x and X[x] <= X[y]: return True
    return False

if __name__ == "__main__":
    names = sys.argv[1:] or ["E02", "E03", "E06", "E07", "E08", "E16", "E09", "E11", "E12", "E13", "E14", "E15"]
    for name in names:
        for orient in ("",):
            G = M[name] if not orient else transpose(M[name])
            nblk = 3 if name == "E02" else 2
            cache = {}
            st = dict(frames=0, cont=0); worst = dict(all=0.0, cont=0.0, cont_nb=0.0, cont_nb0=0.0)
            bad = []
            for fr in frames(G, nblk):
                a, b, Ts, Ss, D, nR, nC, dr, dc = fr
                g = gadget(G, *fr, cache)
                st["frames"] += 1
                worst["all"] = max(worst["all"], g)
                if contained(G, *fr): continue
                st["cont"] += 1
                worst["cont"] = max(worst["cont"], g)
                nout = sum(dr[i] - len(Ts[i]) - nR[i] for i in range(a)) + sum(dc[j] - len(Ss[j]) - nC[j] for j in range(b))
                if nout != 1: worst["cont_nb"] = max(worst["cont_nb"], g)
                if nout >= 2: worst["cont_nb0"] = max(worst["cont_nb0"], g)
                if g > 1: bad.append((round(g, 5), nout, a, b, [sorted(t) for t in Ts], [sorted(s) for s in Ss], sorted(D), dr, dc))
            print(f"{name}{orient}: {st} worst " + ", ".join(f"{k} {v:.5f}" for k, v in worst.items()), flush=True)
            for x in sorted(bad, reverse=True)[:8]: print("   >1:", x)
