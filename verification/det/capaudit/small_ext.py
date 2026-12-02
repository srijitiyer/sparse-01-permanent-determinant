"""Cap audit: re-run small determinant checks with their caps raised.  Each ORIGINAL source is exec'd with only the cap
patched (asserting the patched line occurs exactly once); files the originals would write are redirected here.
  cd_pairs     t1gap_det/cd_pairs.py      edges from w3, w4 into M:  m3, m4 in {1,2,3}  ->  1..8
  enum_ta      t1gap_det/enum_ta_det.py   d2 in 4..8 -> 4..12;  k_D in 1..6 -> 1..10
  c2comp       c2comp_det.py              dv, dw <= 6 -> <= 8
  cutgadget    abw-permanent/runs/cutgadget_fix.py det 2 k2 bridgeskip:  outside endpoint degree <= 6 -> <= 9
usage: small_ext.py NAME"""
import sys, os, time
HERE = os.path.dirname(os.path.abspath(__file__))
RUNS = os.path.dirname(HERE)
PERM = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "perm")
name = sys.argv[1]
def run(path, cwd, patches, argv):
    src = open(path).read()
    for a, b in patches:
        assert src.count(a) == 1, (path, a)
        src = src.replace(a, b)
    sys.argv = argv
    os.chdir(cwd); sys.path.insert(0, cwd)
    t0 = time.time()
    exec(compile(src, path, "exec"), {"__name__": "__main__", "__file__": path})
    print(f"[capaudit] {name}: {time.time()-t0:.0f}s")
if name == "cd_pairs":
    run(os.path.join(RUNS, "t1gap_det", "cd_pairs.py"), os.path.join(RUNS, "t1gap_det"),
        [("for m3 in (1, 2, 3):", "for m3 in range(1, 9):"), ("for m4 in (1, 2, 3):", "for m4 in range(1, 9):"),
         ("open('halves_sig.pkl', 'wb')", "open(%r, 'wb')" % os.path.join(HERE, "halves_sig_capaudit.pkl"))], ["cd_pairs.py"])
elif name == "enum_ta":
    run(os.path.join(RUNS, "t1gap_det", "enum_ta_det.py"), os.path.join(RUNS, "t1gap_det"),
        [("for d2 in range(4, 9):", "for d2 in range(4, 13):"), ("for kD in range(1, 7):", "for kD in range(1, 11):")], ["enum_ta_det.py"])
elif name == "c2comp":
    run(os.path.join(RUNS, "c2comp_det.py"), RUNS,
        [("for dv in range(max(3, len(Av) + len(Ov) + 1), 7):", "for dv in range(max(3, len(Av) + len(Ov) + 1), 9):"),
         ("for dw in range(max(3, len(Aw) + len(Ow) + 1), 7):", "for dw in range(max(3, len(Aw) + len(Ow) + 1), 9):")], ["c2comp_det.py"])
elif name in ("cutgadget", "cutgadget_norefine"):
    # norefine: the no-cut-edge term bounds R by 1 (valid also when R is a member other than K2, C6, theta: h <= 0.9423);
    # pairjoin_det enumerates exactly the joins with K2, C6, theta, so this is what makes its member restriction safe.
    dx = int(sys.argv[2]) if len(sys.argv) > 2 else 9
    args = ["cutgadget_fix.py", "det", "2"] + (["norefine"] if name == "cutgadget_norefine" else []) + ["k2", "bridgeskip"]
    run(os.path.join(PERM, "cutgadget_fix.py"), PERM,
        [("for dx in itertools.product(*[range(max(3, cdeg[j] + nadj[j]), 7) for j in range(len(part))]):",
          "for dx in itertools.product(*[range(max(3, cdeg[j] + nadj[j]), %d) for j in range(len(part))]):" % (dx + 1))],
        args)
