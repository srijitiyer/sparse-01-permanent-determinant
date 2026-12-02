import os
"""Cap audit: the frame caps of closure_det2.py (inherited from closure_general.frames: odd threads L in {1,3} with the
removed end of degree 3..5; L = 2 C2 children with ends 3..5; L = 2 C1 children; L = 4 C1 children with adjacent ends)
are justified by the margin table excmargin.py, which itself stops at L <= 8 and a, b <= 7.  This re-runs the same
margin (same thread_children from cert1.py, same hE = h(C6) = 1.1031, which is also the largest h on E_det) for
L <= 16 and 3 <= a <= b <= 14.  The value depends on the neighbour types only through their counts, so each end's
neighbour list is enumerated as (LOW)^l (HIGH)^(rest).  Also the leaf rule R1 for dy <= 14."""
import sys, io, contextlib, itertools
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "perm"))
with contextlib.redirect_stdout(io.StringIO()):
    from cert1 import mu, th, th0, cs, psi, r, thread_children, LOW, HIGH, D
hE = D("1.10310")
need = {}
for dy in range(2, 15):
    for l in range(dy):
        Ny = (LOW,) * l + (HIGH,) * (dy - 1 - l)
        f = mu ** -2 / (psi(1) * psi(dy))
        for d in Ny: f *= r(d)
        if f * hE > cs: need[("R1", dy)] = max(need.get(("R1", dy), 0), float(f * hE / cs))
for L in range(1, 17):
    for a in range(3, 15):
        for b in range(a, 15):
            for adj in ([False, True] if (L % 2 == 0 and L >= 2) else [False]):
                for l0 in range(a):
                    N0 = (LOW,) * l0 + (HIGH,) * (a - 1 - l0)
                    for lq in range(b):
                        Nq = (LOW,) * lq + (HIGH,) * (b - 1 - lq)
                        ch = thread_children(L, a, b, N0, Nq, adj)
                        for i in range(len(ch)):
                            val = (ch[i][0] * hE + sum(g * bb for j, (g, bb, _) in enumerate(ch) if j != i)) / cs
                            if val > 1:
                                key = ("R2", L, a, b, adj, i)
                                need[key] = max(need.get(key, 0), float(val))
print("frames needed (margin with one connected exceptional child > 1), L <= 16, 3 <= a <= b <= 14:")
for k, v in sorted(need.items(), key=str): print("   ", k, round(v, 4))
beyond = [k for k in need if k[0] == "R2" and (k[1] > 8 or k[3] > 7)]
print("entries beyond excmargin.py's own range (L > 8 or b > 7):", beyond)
odd = sorted({(k[1], k[2] if k[5] == 0 else k[3]) for k in need if k[0] == "R2" and k[1] % 2 == 1})
print("odd threads needing frames, as (L, degree of the removed end):", odd, " -- closure: L in {1,3}, removed end 3..5")
c2 = sorted({(k[1], k[2], k[3], k[4]) for k in need if k[0] == "R2" and k[1] % 2 == 0 and k[5] == 1})
c1 = sorted({(k[1], k[2], k[3], k[4]) for k in need if k[0] == "R2" and k[1] % 2 == 0 and k[5] == 0})
print("even threads, C2 child (H-P-p0-q) needing frames (L, a, b, adjacent):", c2, " -- closure: L = 2, ends 3..5")
print("even threads, C1 child (H-P) needing frames (L, a, b, adjacent):", c1,
      " -- closure: L = 2 for every pair p, q of the member; L = 4 for adjacent p, q")
