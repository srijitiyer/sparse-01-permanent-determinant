"""E16 margins: frames whose exceptional child contains a 4-cycle of H must be E16 (the only member of E_det with a
4-cycle).  Recompute excmargin's frame table with h(E16) = 0.88981 in place of hE for that child."""
import sys, io, contextlib
import os as _os; _LS = _os.path.dirname(_os.path.abspath(__file__))  # this folder: det/lean_support
sys.path.insert(0, _os.path.join(_LS, "..", "..", "perm"))
with contextlib.redirect_stdout(io.StringIO()):
    from cert1 import mu, th, th0, cs, psi, r, thread_children, LOW, HIGH, D
hE = D("1.10310"); h16 = D("0.88982")
need = {}
for dy in range(2, 15):
    for l in range(dy):
        Ny = (LOW,) * l + (HIGH,) * (dy - 1 - l)
        f = mu ** -2 / (psi(1) * psi(dy))
        for d in Ny: f *= r(d)
        for nm, h in (("hE", hE), ("E16", h16)):
            v = float(f * h / cs)
            if v > 1 or nm == "E16" and dy == 2: need[("R1", dy, nm)] = max(need.get(("R1", dy, nm), 0), v)
worstE16 = {}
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
                            rest = sum(g * bb for j, (g, bb, _) in enumerate(ch) if j != i)
                            vE = (ch[i][0] * hE + rest) / cs
                            v16 = (ch[i][0] * h16 + rest) / cs
                            if vE > 1:
                                key = (L, a, b, adj, i)
                                worstE16[key] = max(worstE16.get(key, 0), float(v16))
print("R1 (leaf):", {k: round(v, 4) for k, v in need.items()})
print("thread frames needed with hE; value with h(E16) instead (key = L, a, b, adjacent, child):")
for k, v in sorted(worstE16.items()): print("  ", k, round(v, 4), "" if v <= 1 else "  > 1 !")
print("max over non-containment cases (exclude L=2 adjacent):", max(v for k, v in worstE16.items() if not (k[0] == 2 and k[3])))
