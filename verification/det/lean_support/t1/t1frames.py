"""The T1 grandchild frames for |det| (the frame part of `C1T1ResD`).

A T1 frame is H = Z + {x, w, p, q} with Z = G_w = H - x - p - q - w a member part of E_det (either
orientation).  Layout = the permanent's `t12Frame X Sp sq W` (ABWClosure8; detframes.t12Frame):
rows 0..m-1 of Z, row m = x, row m+1 = w; columns 0..m-1 of Z, column m = p, column m+1 = q;
x ~ p, q;  w ~ q and the Z-columns W;  p ~ the Z-rows Sp;  q ~ the Z-row sq.

The T1 constraints, read off `C1T1ResD` (ABWDetStepThr2) and `T1Cfg`:
  * deg p = deg q = 3:  |Sp| = 2 (Sp = {u0, u1}),  sq = w' (the other outer neighbour of q), sq not in Sp
    (u != w' : no containment, N(x) = {p, q} would lie in N(u));  w !~ p (same reason);
  * |W| >= 1 (deg w >= 2);
  * at least three of deg u0 = deg_Z u0 + 1, deg u1 = deg_Z u1 + 1, deg w' = deg_Z w' + 1, deg w = |W| + 1
    are >= 4  ("HIGH3");
  * minimum degree >= 2 and no containment (`NoContainM`).
The same family (with the roles of p, q exchanged) covers the grandchildren H - x - q - p - u of the
other child, so one check serves all four grandchildren.

For every frame: the exact integer test `excTest` (= Lean `excDetB`: |det| > c* Psi) and, for exceptional
frames, an isomorphism certificate to a member (Lean `IsoCert`).

Usage:  python3 t1frames.py [--lean] [--all]
  --all   also report the family without the HIGH3 filter (the Lean check may omit the degree filter)
  --lean  write t1/lean_t1frames.txt (one `native_decide` theorem per oriented member)
"""
import itertools, sys, time
import os as _os; _LS = _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__)))  # this folder: det/lean_support
sys.path.insert(0, _LS)
import detframes as DF

LEAN = "--lean" in sys.argv
ALL = "--all" in sys.argv


def frames(X, high3):
    m = len(X)
    rdeg = [sum(X[i]) for i in range(m)]
    for Sp in itertools.combinations(range(m), 2):
        for sq in range(m):
            if sq in Sp:
                continue
            for k in range(1, m + 1):
                for W in itertools.combinations(range(m), k):
                    degs = [rdeg[Sp[0]] + 1, rdeg[Sp[1]] + 1, rdeg[sq] + 1, k + 1]
                    hi = sum(1 for d in degs if d >= 4)
                    if high3 and hi < 3:
                        continue
                    Spb = [i in Sp for i in range(m)]
                    Wb = [j in W for j in range(m)]
                    yield (Sp, sq, W, hi), DF.t12Frame(X, Spb, sq, Wb)


def mindeg2(F):
    n = len(F)
    return min(min(sum(r) for r in F), min(sum(F[i][j] for i in range(n)) for j in range(n))) >= 2


def run(high3):
    tot = dict(frames=0, mindeg=0, nocont=0, exc=0)
    worst = (0.0, None)
    per = {}
    lean_lines = []
    t0 = time.time()
    for name in DF.ORDER:
        for orient in ("", "T"):
            X = DF.M[name] if orient == "" else DF.T(DF.M[name])
            cnt = dict(frames=0, mindeg=0, nocont=0, exc=0)
            certs = []
            for meta, F in frames(X, high3):
                cnt["frames"] += 1
                if not mindeg2(F):
                    continue
                cnt["mindeg"] += 1
                if not DF.noContain(F):
                    continue
                cnt["nocont"] += 1
                if DF.excTest(F):
                    cnt["exc"] += 1
                    c = DF.cert(F)
                    if c is None:
                        print("  !! NON-MEMBER EXCEPTIONAL FRAME", name + orient, meta, F)
                        continue
                    lc = DF.lean_cert(c)
                    if lc not in certs:
                        certs.append(lc)
                    print(f"  exceptional {name}{orient} Sp={meta[0]} sq={meta[1]} W={meta[2]} high={meta[3]}"
                          f"  = member {c[0]}  ratio {DF.ratio(F):.5f}")
                else:
                    r = DF.ratio(F)
                    if r > worst[0]:
                        worst = (r, (name + orient, meta))
            per[name + orient] = cnt
            for k in tot:
                tot[k] += cnt[k]
            mat = name + ("ᵀ" if orient else "")
            lean_lines.append(f"/-- The T1 frames of `{mat}` ({cnt['frames']} frames, {cnt['nocont']} without "
                              f"containment, {cnt['exc']} exceptional). -/\n"
                              f"theorem t1ClosedD_{name}{orient} : T1ClosedD {mat} [{', '.join(certs)}] := by\n"
                              f"  native_decide\n")
    return tot, worst, per, lean_lines, time.time() - t0


def t2_family():
    """The T2 frames in the same layout (|Sp| = 1): x = x1, p = y, q = p0, w = u, Sp = {the Z-row q_Z},
    sq = u'.  Filter of C1T2FrameD: q_Z of Z-degree 2, its two Z-columns of degree >= 4 in H, u' of
    Z-degree >= 3, |W| >= 3.  Should reproduce t2frames.py: 90 frames, 10 valid, none exceptional."""
    tot = dict(frames=0, nocont=0, exc=0); worst = 0.0
    for name in DF.ORDER:
        for orient in ("", "T"):
            X = DF.M[name] if orient == "" else DF.T(DF.M[name]); m = len(X)
            rdeg = [sum(X[i]) for i in range(m)]; cdeg = [sum(X[i][j] for i in range(m)) for j in range(m)]
            for s in range(m):
                if rdeg[s] != 2: continue
                ws = [j for j in range(m) if X[s][j]]
                for sq in range(m):
                    if sq == s or rdeg[sq] < 3: continue
                    for k in range(3, m + 1):
                        for W in itertools.combinations(range(m), k):
                            if any(cdeg[j] + (j in W) < 4 for j in ws): continue
                            F = DF.t12Frame(X, [i == s for i in range(m)], sq, [j in W for j in range(m)])
                            tot["frames"] += 1
                            if not (mindeg2(F) and DF.noContain(F)): continue
                            tot["nocont"] += 1
                            if DF.excTest(F): tot["exc"] += 1
                            else: worst = max(worst, DF.ratio(F))
    return tot, worst


if "--t2" in sys.argv:
    t2, w2 = t2_family()
    print(f"T2 frames in the t12Frame layout: {t2}, worst {w2:.5f}")

if "--nofilter-exc" in sys.argv:
    # exceptional frames among the HIGH3 family when the no-containment filter is dropped
    exc = 0; tot = 0
    for name in DF.ORDER:
        for orient in ("", "T"):
            X = DF.M[name] if orient == "" else DF.T(DF.M[name])
            for meta, F in frames(X, True):
                tot += 1
                if DF.excTest(F):
                    exc += 1
                    c = DF.cert(F)
                    print("  exceptional without the containment filter:", name + orient, meta, c[0] if c else "NON-MEMBER")
    print(f"HIGH3 family without NoContainM: {tot} frames, {exc} exceptional")

for high3 in ([True, False] if ALL else [True]):
    tag = "with HIGH3" if high3 else "without the degree filter"
    tot, worst, per, lines, dt = run(high3)
    print(f"\n=== T1 frames ({tag}) ===")
    for k, v in per.items():
        if v["frames"]:
            print(f"  {k:5s} {v}")
    print(f"TOTAL {tot}")
    print(f"worst non-exceptional |det|/(c* Psi) = {worst[0]:.5f} at {worst[1]}")
    print(f"python time {dt:.1f}s")
    if LEAN and high3:
        open(_os.path.join(_LS, "t1", "lean_t1frames.txt"),
             "w").write("\n".join(lines))
