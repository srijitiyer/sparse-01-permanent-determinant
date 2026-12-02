"""Det frame families exactly as the Lean definitions (ABWDetClosure*.lean): rcFrame (ABWClosure2),
pathFrame (ABWClosure6), t12Frame (ABWClosure8), over both orientations of the 14 members of E_det
(Lean matrices E01..E15 without E04, E10, plus E16).  Filter: no containment (NoContainM); with
--c4 also a 4-cycle (the Lean checks use no 4-cycle filter: a superset).  For every frame passing the filter: the exceptional test ExcTest (exact
integers, |det| by fraction-free elimination) and, for exceptional frames, an IsoBy certificate
(sigma, tau, tr) to a member of E_det of the same size, in Lean syntax.

Usage: python3 detframes.py rc|path|t12 [maxS0 maxS1]   (prints counts, worst ratio, certificates)
IsoBy F G s t tr:  F i j = (G (t j) (s i) if tr else G (s i) (t j)),  s, t injective."""
import itertools, sys
from fractions import Fraction
import networkx as nx
from networkx.algorithms import isomorphism as iso

M = {
 "E01": [[1]],
 "E02": [[1,1,0],[1,0,1],[0,1,1]],
 "E03": [[1,1,0,0],[1,0,1,0],[1,0,0,1],[0,1,1,1]],
 "E05": [[1,1,0,0],[1,0,1,0],[1,0,0,1],[0,1,0,1]],
 "E06": [[1,1,0,0,0],[1,0,1,0,0],[1,0,0,1,0],[1,0,0,0,1],[0,1,1,1,1]],
 "E07": [[1,1,0,0,0],[1,0,1,1,0],[1,0,0,0,1],[0,1,1,0,1],[0,1,0,1,0]],
 "E08": [[1,1,0,0,0],[1,0,1,0,0],[1,0,0,1,0],[1,0,0,0,1],[0,1,0,1,1]],
 "E16": [[1,1,1,0,0],[1,0,0,1,0],[0,1,0,0,1],[0,0,1,1,0],[1,0,1,0,1]],
 "E09": [[1,1,1,0,0,0],[1,0,0,1,0,0],[1,0,0,0,1,0],[0,1,0,0,0,1],[0,0,1,0,0,1],[0,0,0,1,1,0]],
 "E11": [[1,1,1,0,0,0],[1,0,0,1,1,0],[1,0,0,0,0,1],[0,1,0,1,0,0],[0,1,0,0,1,0],[0,0,1,0,0,1]],
 "E12": [[1,1,1,0,0,0,0],[1,0,0,1,1,0,0],[1,0,0,0,0,1,1],[0,1,0,1,0,0,0],[0,1,0,0,1,0,0],[0,0,1,0,0,1,0],[0,0,1,0,0,0,1]],
 "E13": [[1,1,1,0,0,0,0],[1,0,0,1,0,0,0],[1,0,0,0,1,0,0],[1,0,0,0,0,1,0],[0,1,0,0,0,0,1],[0,0,1,0,0,0,1],[0,0,0,1,1,1,0]],
 "E14": [[1,1,1,0,0,0,0],[1,0,0,1,0,0,0],[1,0,0,0,1,0,0],[0,1,0,0,0,1,0],[0,1,0,0,0,0,1],[0,0,1,0,0,1,1],[0,0,0,1,1,0,0]],
 "E15": [[1,1,1,1,0,0,0,0],[1,0,0,0,1,0,0,0],[1,0,0,0,0,1,0,0],[1,0,0,0,0,0,1,0],[0,1,0,0,0,0,0,1],[0,0,1,0,0,0,0,1],[0,0,0,1,0,0,0,1],[0,0,0,0,1,1,1,0]],
}
ORDER = ["E01","E02","E03","E05","E06","E07","E08","E16","E09","E11","E12","E13","E14","E15"]
def T(X): return [list(r) for r in zip(*X)]

def det(F):
    n = len(F); a = [[Fraction(x) for x in r] for r in F]; d = Fraction(1)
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

def degs(F):
    n = len(F); return [sum(F[i]) for i in range(n)], [sum(F[i][j] for i in range(n)) for j in range(n)]
def excTest(F):
    n = len(F); rd, cd = degs(F); Dp = sum(max(0, 3 - d) for d in rd + cd); Dm = sum(max(0, d - 3) for d in rd + cd)
    p = det(F)
    return 24 ** (6 * n + 6) * 108 ** Dm * 22 ** (42 * Dp) * 25 ** 168 < (3 * p) ** 42 * 25 ** (42 * Dp) * 22 ** 168
def ratio(F):  # |det| / (c* Psi), float
    import math
    n = len(F); rd, cd = degs(F)
    mu = 24 ** (1 / 14); th = 22 / 25; th0 = 108 ** (-1 / 42); cs = mu ** 2 / (3 * th ** 4)
    psi = lambda d: th ** (3 - d) if d <= 3 else th0 ** (3 - d)
    P = mu ** (2 * n)
    for d in rd + cd: P *= psi(d)
    return det(F) / P / cs

def isC4Free(F):
    n = len(F)
    for i1, i2 in itertools.combinations(range(n), 2):
        if sum(1 for j in range(n) if F[i1][j] and F[i2][j]) >= 2: return False
    return True
def noContain(F):
    n = len(F)
    for G in (F, T(F)):
        for x in range(n):
            if sum(G[x]) < 2: continue
            for y in range(n):
                if y != x and all(G[x][j] <= G[y][j] for j in range(n)): return False
    return True

def graph(F, transpose=False):
    g = nx.Graph(); n = len(F)
    for i in range(n): g.add_node(("r", i), s=0 if not transpose else 1)
    for j in range(n): g.add_node(("c", j), s=1 if not transpose else 0)
    for i in range(n):
        for j in range(n):
            if F[i][j]: g.add_edge(("r", i), ("c", j))
    return g
def cert(F):
    n = len(F)
    for name in ORDER:
        G = M[name]
        if len(G) != n: continue
        gG = graph(G)
        for tr in (False, True):
            gF = graph(F, transpose=tr)
            gm = iso.GraphMatcher(gF, gG, node_match=lambda a, b: a["s"] == b["s"])
            if gm.is_isomorphic():
                mp = gm.mapping; s = [None] * n; t = [None] * n
                for i in range(n):
                    v = mp[("r", i)]; s[i] = v[1]
                for j in range(n):
                    v = mp[("c", j)]; t[j] = v[1]
                # check IsoBy
                for i in range(n):
                    for j in range(n):
                        want = G[t[j]][s[i]] if tr else G[s[i]][t[j]]
                        assert F[i][j] == want
                return (name, s, t, tr)
    return None

def rcFrame(X, Tb, Sb):
    m = len(X)
    return [[X[i][j] for j in range(m)] + [1 if Sb[i] else 0] for i in range(m)] + [[1 if Tb[j] else 0 for j in range(m)] + [1]]
def pathFrame(X, S0, S1):
    m = len(X); F = [[0] * (m + 2) for _ in range(m + 2)]
    for i in range(m):
        for j in range(m): F[i][j] = X[i][j]
        F[i][m] = 1 if S0[i] else 0
    for j in range(m): F[m + 1][j] = 1 if S1[j] else 0
    F[m][m] = 1; F[m][m + 1] = 1; F[m + 1][m] = 0; F[m + 1][m + 1] = 1
    return F
def t12Frame(X, Sp, sq, W):
    m = len(X); F = [[0] * (m + 2) for _ in range(m + 2)]
    for i in range(m):
        for j in range(m): F[i][j] = X[i][j]
        F[i][m] = 1 if Sp[i] else 0; F[i][m + 1] = 1 if i == sq else 0
    for j in range(m): F[m + 1][j] = 1 if W[j] else 0
    F[m][m] = 1; F[m][m + 1] = 1; F[m + 1][m] = 0; F[m + 1][m + 1] = 1
    return F

def bools(m, ks):
    for k in ks:
        for S in itertools.combinations(range(m), k):
            yield [i in S for i in range(m)]

def lean_cert(c):
    name, s, t, tr = c
    return f"⟨{name}, ![{', '.join(map(str, s))}], ![{', '.join(map(str, t))}], {'true' if tr else 'false'}⟩"

if __name__ == "__main__":
    fam = sys.argv[1]
    C4FILTER = "--c4" in sys.argv; LEAN = "--lean" in sys.argv; LEAN_LINES = []
    sys.argv = [a for a in sys.argv if a not in ("--c4", "--lean")]
    mx0 = int(sys.argv[2]) if len(sys.argv) > 2 else 99
    mx1 = int(sys.argv[3]) if len(sys.argv) > 3 else 99
    tot = dict(frames=0, c4=0, pass_=0, exc=0); worst = 0.0
    for name in ORDER:
        for orient in ("", "T"):
            X = M[name] if orient == "" else T(M[name]); m = len(X)
            certs = []; cnt = dict(frames=0, c4=0, pass_=0, exc=0)
            if fam == "rc":
                gen = ((rcFrame(X, Tb, Sb)) for Tb in bools(m, [1]) for Sb in bools(m, range(0, min(m, mx0) + 1)))
            elif fam == "path":
                gen = (pathFrame(X, S0, S1) for S0 in bools(m, range(1, min(m, mx0) + 1)) for S1 in bools(m, range(1, min(m, mx1) + 1)))
            elif fam == "t12":
                gen = (t12Frame(X, Sp, sq, W) for Sp in bools(m, [1, 2]) for sq in range(m) if not Sp[sq]
                       for W in bools(m, range(1, min(m, mx1) + 1)))
            for F in gen:
                cnt["frames"] += 1
                if not isC4Free(F): cnt["c4"] += 1
                elif C4FILTER: continue
                if not noContain(F): continue
                cnt["pass_"] += 1
                if excTest(F):
                    cnt["exc"] += 1
                    c = cert(F)
                    if c is None: print("  !! NON-MEMBER EXCEPTIONAL FRAME", name + orient, F); continue
                    lc = lean_cert(c)
                    if lc not in certs: certs.append(lc)
                else:
                    worst = max(worst, ratio(F))
            for k in tot: tot[k] += cnt[k]
            if LEAN:
                lname = {"rc": "rcClosedD", "path": "pathClosedD", "t12": "t12ClosedD"}[fam]
                lpred = {"rc": "RCClosedD", "path": "PathClosedD", "t12": "T12ClosedD"}[fam]
                mat = name + ("ᵀ" if orient else "")
                LEAN_LINES.append(f"/-- The {fam} frames of `{mat}` ({cnt['frames']} frames, {cnt['pass_']} without containment, "
                                  f"{cnt['exc']} exceptional). -/\ntheorem {lname}_{name}{orient} : {lpred} {mat} [{', '.join(certs)}] := by\n  native_decide\n")
            print(f"{name}{orient}: {cnt}  certs=[{', '.join(certs)}]")
    print("TOTAL", tot, "worst non-exceptional |det|/(c* Psi) =", round(worst, 5))
    if LEAN:
        open(f"lean_{fam}.txt", "w").write("\n".join(LEAN_LINES))
