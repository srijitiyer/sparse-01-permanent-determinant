"""Re-run a determinant check from ../ with the NARROWED P5/P6 pre-emption, without editing it.

usage: run_patched.py SCRIPT [args]      (SCRIPT is a file name in bruhn-rautenbach/runs)

The script's source is read, patched in memory and exec'd with cwd = runs/ (it reads multicomp_det.py, E_det.pkl there):
 * every use of has_parallel_or_loop is wrapped: the original function is still called and must agree with
   p6pred.old_pred (cross-check of the thread extraction), and the value RETURNED is p6pred.new_pred
   (a loop thread, or >= 2 threads of interior length exactly 2 with the same ends);
 * each survivor / failure is tagged NEW when the old predicate would have pre-empted it;
 * output files (t12_survivors.pkl) are redirected into p6new_det/.
At the end a summary of the NEW survivors / failures is printed and pickled to p6new_det/<script>.new.pkl."""
import sys, os, pickle, collections
HERE = os.path.dirname(os.path.abspath(__file__))
import os; RUNS = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
import os; PERM = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "perm")
sys.path.insert(0, HERE)
from p6pred import old_pred, new_pred, why_old

STATE = {"calls": 0, "mismatch": 0, "old_true": 0, "new_true": 0, "freed": 0, "last_old": None, "last_why": None}
NEW = []          # (kind, old-predicate flag, why, H copy, extra info)


def WRAP(orig):
    def has_par_new(H):
        o = orig(H); oo = old_pred(H); n = new_pred(H)
        STATE["calls"] += 1
        if o != oo: STATE["mismatch"] += 1
        STATE["old_true"] += o; STATE["new_true"] += n
        if o and not n: STATE["freed"] += 1
        STATE["last_old"] = bool(o and not n)
        STATE["last_why"] = why_old(H) if (o and not n) else None
        return n
    return has_par_new


def record(kind, H, info):
    NEW.append((kind, STATE["last_old"], STATE["last_why"], H.copy(), info))


def patch_t12(src):
    """scripts that take has_par from multicomp_det.py's prefix"""
    a = 'has_par = ns["has_parallel_or_loop"]'
    assert src.count(a) == 1, "has_par line not found"
    src = src.replace(a, 'has_par = __P6NEW_WRAP__(ns["has_parallel_or_loop"])')
    b = "survivors.append(("
    assert src.count(b) >= 1
    src = src.replace(b, '__P6NEW_RECORD__("survivor", H, None); survivors.append((')
    return src


def patch_multicomp(src):
    a = "worst = D(0); fails = []; preempted = 0; checked = 0"
    assert src.count(a) == 1
    src = src.replace(a, "has_parallel_or_loop = __P6NEW_WRAP__(has_parallel_or_loop)\n" + a)
    b = "if val > 1: fails.append(("
    assert src.count(b) == 1
    src = src.replace(b, 'if val > 1: __P6NEW_RECORD__("fail", H, dict(Z=Z.copy(), L=L, a=a, b=b, S0=S0, S1=S1, fq=fq, '
                         'p0=p0, q=q, interior=interior, val=val, hZ=hZ)); fails.append((')
    # also keep every evaluated configuration that the old predicate pre-empted (for the worst-new statistic)
    c = "worst = max(worst, val)"
    assert src.count(c) == 1
    src = src.replace(c, 'worst = max(worst, val)\n                                    '
                         'if __P6NEW_STATE__["last_old"]: __P6NEW_FREED__.append((float(val), Z.number_of_nodes(), L, a, b, len(S0), len(S1), fq is not None, '
                         'tuple(sorted(tuple(v) for v in __P6NEW_STATE__["last_why"][1].values())), round(float(hZ), 4), H.copy()))')
    return src


def main():
    script = sys.argv[1]; args = sys.argv[2:]
    src = open(os.path.join(RUNS, script)).read()
    FREED = []
    g = {"__name__": "__main__", "__file__": os.path.join(RUNS, script), "__P6NEW_WRAP__": WRAP,
         "__P6NEW_RECORD__": record, "__P6NEW_STATE__": STATE, "__P6NEW_FREED__": FREED}
    if script.startswith("multicomp_det"):
        src = patch_multicomp(src)
    elif script == "t12c6_thread.py":
        a = "src = open(script).read()"
        assert src.count(a) == 1
        src = src.replace(a, "src = __P6NEW_PATCH__(open(script).read())")
        b = 'ns = {"__name__": "x"}'
        assert src.count(b) == 1
        src = src.replace(b, 'ns = {"__name__": "x", "__P6NEW_WRAP__": __P6NEW_WRAP__, "__P6NEW_RECORD__": __P6NEW_RECORD__}')
        if args:                                              # which survivor scripts to use (default: as in the original)
            c = 'for script in ("t1c6_det.py", "t2c6_det.py"):'
            assert src.count(c) == 1
            src = src.replace(c, "for script in %r:" % (tuple(args),))
        g["__P6NEW_PATCH__"] = patch_t12
    else:
        src = patch_t12(src)
        if 'open("t12_survivors.pkl", "wb")' in src:
            out = os.path.join(HERE, script.replace(".py", "") + "_survivors.pkl")
            src = src.replace('open("t12_survivors.pkl", "wb")', "open(%r, 'wb')" % out)
        assert "E_det.pkl\", \"wb\"" not in src
    sys.argv = [script] + args
    os.chdir(RUNS)
    sys.path.insert(0, PERM); sys.path.insert(0, RUNS)
    exec(compile(src, os.path.join(RUNS, script), "exec"), g)
    # ---- summary
    print("\n==== narrowed-predicate summary for", script, " ".join(args))
    print(f"predicate calls {STATE['calls']}; original vs re-implementation mismatches {STATE['mismatch']}; "
          f"old predicate fired {STATE['old_true']}, new fires {STATE['new_true']}; freed (old yes, new no) {STATE['freed']}")
    kinds = collections.Counter((k, flag) for k, flag, *_ in NEW)
    print("recorded survivors/failures (kind, previously pre-empted by the old predicate):", dict(kinds))
    if FREED:
        FREED.sort(key=lambda x: -x[0])
        print(f"configurations evaluated now but pre-empted before: {len(FREED)}; worst factor among them {FREED[0][0]:.5f}; "
              f"above 1: {sum(1 for x in FREED if x[0] > 1)}")
        cat = collections.defaultdict(list)
        for x in FREED: cat[(x[1], x[9], x[2], x[7], x[8])].append(x)
        print("  by (|Z|, h(Z), L, far end in Z, interior lengths of the parallel threads that used to pre-empt): count, worst")
        for k in sorted(cat, key=lambda k: -max(x[0] for x in cat[k])):
            w = max(cat[k], key=lambda x: x[0])
            print(f"    {k}: {len(cat[k])}, worst {w[0]:.5f} (a={w[3]}, b={w[4]}, m0={w[5]}, m1={w[6]})")
        pickle.dump([x[:10] + (sorted(x[10].edges()),) for x in FREED[:200]], open(os.path.join(HERE, "multicomp_freed_top200.pkl"), "wb"))
    whys = collections.Counter()
    for k, flag, why, H, info in NEW:
        if flag:
            loops, par = why
            whys[tuple(sorted(tuple(v) for v in par.values()))] += 1
    if whys: print("interior lengths of the parallel threads that used to pre-empt them:", dict(whys))
    pickle.dump([(k, flag, why, H, info) for k, flag, why, H, info in NEW],
                open(os.path.join(HERE, script.replace(".py", "") + ("_" + "_".join(a.replace(".py", "") for a in args) if args else "") + ".new.pkl"), "wb"))


if __name__ == "__main__":
    main()
