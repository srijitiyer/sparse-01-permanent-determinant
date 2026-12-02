"""Which thread cases with an exceptional child (bound hE) need a frame, and the worst margin of the
others (model of e16margin.py / cert1.thread_children).  Used to restrict the det path frames to
1 <= |S0|, |S1| <= 3 (ABWDetClosure2/3)."""
import sys, io, contextlib
import os as _os; _LS = _os.path.dirname(_os.path.abspath(__file__))  # this folder: det/lean_support
sys.path.insert(0, _os.path.join(_LS, "..", "..", "perm"))
with contextlib.redirect_stdout(io.StringIO()):
    from cert1 import cs, thread_children, LOW, HIGH, D
hE = D("1.10310")
worst = {}
for L in range(1, 9):
    for a in range(3, 15):
        for b in range(a, 15):
            for adj in ([False, True] if (L % 2 == 0 and L >= 2) else [False]):
                for l0 in range(a):
                    N0 = (LOW,) * l0 + (HIGH,) * (a - 1 - l0)
                    for lq in range(b):
                        Nq = (LOW,) * lq + (HIGH,) * (b - 1 - lq)
                        ch = thread_children(L, a, b, N0, Nq, adj)
                        for i in range(len(ch)):
                            rest = sum(g * bb for j, (g, bb, _) in enumerate(ch) if j != i)
                            v = float((ch[i][0] * hE + rest) / cs)
                            k = (L, adj, i, "frame" if v > 1 else "margin")
                            worst[k] = max(worst.get(k, 0), v)
for k, v in sorted(worst.items()): print(k, round(v, 5))
