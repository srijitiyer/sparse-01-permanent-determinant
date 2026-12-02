"""Pair joins for |det| (P4* with the outside R a member), in the Lean parameterization of the permanent's
`PJAll`/`PJClosed` (ABWClosure12/13): G1 an admitted member of E_det (pjZDOfSize, one orientation), G2 any member
of E_det in both orientations; cut edges P (rows of G1 -> columns of G2) and Q (rows of G2 -> columns of G1),
|P| + |Q| in {2, 3}; endpoints (the vertices of G2 with cut edges) at most nblk (3 for C6, else 2).
Hypotheses of the determinant step: minimum degree >= 2, endpoints of degree >= 3, no containment (NoContainM).

Values: perm = the permanent of the join by the permanent's formula pm1 pm2 + sum minors (an upper bound for |det|);
udet = |det G1||det G2| + sum |det minors| (an upper bound, from the cut inequality); det = the exact |det|.
For each oriented pair: frames, frames passing the hypotheses, and the exceptional counts for the three values;
the exceptional frames (exact) are classified: isomorphic to a member of E_det, a former member (E04, E10), or new.
Usage: python3 pairjoin_lean.py [--quick]"""
import itertools, sys
from fractions import Fraction
import os as _os; _LS = _os.path.dirname(_os.path.abspath(__file__))  # this folder: det/lean_support
sys.path.insert(0, _LS)
from detframes import M, ORDER, T, noContain, det
import networkx as nx

FORMER = {"E04": [[1,1,0,0],[1,0,1,0],[0,1,0,1],[0,0,1,1]],
          "E10": [[1,1,1,0,0,0],[1,0,0,1,0,0],[1,0,0,0,1,0],[0,1,0,0,0,1],[0,0,1,0,0,1],[0,0,0,1,1,1]]}
PZ = ["E02", "E03", "E06", "E07", "E08", "E16", "E09", "E11", "E12", "E13", "E14", "E15"]

def perm(F):
    n = len(F)
    if n == 0: return 1
    return sum(perm([r[:c] + r[c+1:] for r in F[1:]]) for c in range(n) if F[0][c])
def minor(F, i, j): return [r[:j] + r[j+1:] for k, r in enumerate(F) if k != i]
def excTest(n, p, Dp, Dm):
    return 24 ** (6 * n + 6) * 108 ** Dm * 22 ** (42 * Dp) * 25 ** 168 < (3 * p) ** 42 * 25 ** (42 * Dp) * 22 ** 168
def defs(F):
    n = len(F); rd = [sum(r) for r in F]; cd = [sum(F[i][j] for i in range(n)) for j in range(n)]
    return sum(max(0, 3 - d) for d in rd + cd), sum(max(0, d - 3) for d in rd + cd)
def graph(F):
    g = nx.Graph(); n = len(F)
    for i in range(n): g.add_node(("r", i), s=0)
    for j in range(n): g.add_node(("c", j), s=1)
    for i in range(n):
        for j in range(n):
            if F[i][j]: g.add_edge(("r", i), ("c", j))
    return g
def iso_to(F, mats):
    gF = graph(F); gFt = graph(T(F))
    for name, G in mats.items():
        if len(G) != len(F): continue
        gG = graph(G)
        for g in (gF, gFt):
            if nx.is_isomorphic(g, gG, node_match=lambda a, b: a["s"] == b["s"]): return name
    return None

def join(G1, G2, P, Q):
    n1, n2 = len(G1), len(G2); N = n1 + n2
    F = [[0] * N for _ in range(N)]
    for a in range(n1):
        for b in range(n1): F[a][b] = G1[a][b]
    for r in range(n2):
        for c in range(n2): F[n1 + r][n1 + c] = G2[r][c]
    for (a, c) in P: F[a][n1 + c] = 1
    for (r, b) in Q: F[n1 + r][b] = 1
    return F

def run_pair(G1, G2, nblk, stats, excl):
    n1, n2 = len(G1), len(G2); N = n1 + n2
    pm1, pm2 = perm(G1), perm(G2); d1, d2 = det(G1), det(G2)
    mp1 = [[perm(minor(G1, i, j)) for j in range(n1)] for i in range(n1)]
    mp2 = [[perm(minor(G2, i, j)) for j in range(n2)] for i in range(n2)]
    md1 = [[det(minor(G1, i, j)) for j in range(n1)] for i in range(n1)]
    md2 = [[det(minor(G2, i, j)) for j in range(n2)] for i in range(n2)]
    rd1 = [sum(r) for r in G1]; cd1 = [sum(G1[i][j] for i in range(n1)) for j in range(n1)]
    rd2 = [sum(r) for r in G2]; cd2 = [sum(G2[i][j] for i in range(n2)) for j in range(n2)]
    Pall = [(a, c) for a in range(n1) for c in range(n2)]; Qall = [(r, b) for r in range(n2) for b in range(n1)]
    for kp in range(4):
        for kq in range(4):
            if kp + kq not in (2, 3): continue
            for P in itertools.combinations(Pall, kp):
                for Q in itertools.combinations(Qall, kq):
                    ends = {("c", c) for (_, c) in P} | {("r", r) for (r, _) in Q}
                    if len(ends) > nblk: continue
                    stats["frames"] += 1
                    # degrees
                    rdeg = rd1[:] + rd2[:]; cdeg = cd1[:] + cd2[:]
                    for (a, c) in P: rdeg[a] += 1; cdeg[n1 + c] += 1
                    for (r, b) in Q: rdeg[n1 + r] += 1; cdeg[b] += 1
                    if min(rdeg + cdeg) < 2: continue
                    if any(cdeg[n1 + c] < 3 for (_, c) in P) or any(rdeg[n1 + r] < 3 for (r, _) in Q): continue
                    Dp = sum(max(0, 3 - d) for d in rdeg + cdeg); Dm = sum(max(0, d - 3) for d in rdeg + cdeg)
                    pv = pm1 * pm2 + sum(mp1[a][b] * mp2[r][c] for (a, c) in P for (r, b) in Q)
                    uv = d1 * d2 + sum(md1[a][b] * md2[r][c] for (a, c) in P for (r, b) in Q)
                    ep = excTest(N, pv, Dp, Dm); eu = excTest(N, uv, Dp, Dm)
                    if not ep and not eu: stats["hyp_ok_fast"] += 1; continue
                    F = join(G1, G2, P, Q)
                    if not noContain(F): continue
                    stats["hyp"] += 1
                    if ep: stats["exc_perm"] += 1
                    if eu: stats["exc_udet"] += 1
                    if eu:
                        dv = det(F)
                        if excTest(N, dv, Dp, Dm):
                            stats["exc_det"] += 1
                            name = iso_to(F, {k: M[k] for k in ORDER})
                            if name:
                                stats["iso_member"] += 1; excl.add(name)
                                if CERTS is not None:
                                    from detframes import cert as mkcert, lean_cert
                                    c = mkcert(F)
                                    CERTS.setdefault(n2, [])
                                    lc = lean_cert(c)
                                    if lc not in CERTS[n2]: CERTS[n2].append(lc)
                            else:
                                fname = iso_to(F, FORMER)
                                if fname: stats["iso_former"] += 1
                                else: stats["NEW"] += 1; print("  !! new exceptional join", F)
                        else:
                            stats["udet_exc_det_not"] += 1

CERTS = None

if __name__ == "__main__":
    tot = {}
    LEAN = "--lean" in sys.argv
    zs = [a for a in sys.argv[1:] if a.startswith("E")] or PZ
    out = []
    for z in zs:
        CERTS = {} if LEAN else None
        G1 = M[z]; nblk = 3 if z == "E02" else 2
        zst = dict(frames=0, hyp_ok_fast=0, hyp=0, exc_perm=0, exc_udet=0, exc_det=0, iso_member=0, iso_former=0, NEW=0, udet_exc_det_not=0)
        excl = set()
        for r in ORDER:
            for tr in (False, True):
                G2 = T(M[r]) if tr else M[r]
                run_pair(G1, G2, nblk, zst, excl)
        print(z, zst, "members:", sorted(excl), flush=True)
        if LEAN:
            n1 = len(M[z])
            lines = [f"/-- The certificates for the joins of `{z}` with members of order `m` (determinant). -/",
                     f"def pjCertsD_{z} : (m : ℕ) → List (IsoCert ({n1} + m))"]
            for m in sorted(CERTS):
                lines.append(f"  | {m} => [" + ",\n      ".join(CERTS[m]) + "]")
            lines.append("  | _ => []")
            out.append("\n".join(lines))
        for k, v in zst.items(): tot[k] = tot.get(k, 0) + v
    print("TOTAL", tot)
    if LEAN: open("lean_pjcerts.txt", "w").write("\n\n".join(out) + "\n")
