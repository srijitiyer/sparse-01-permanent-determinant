"""Containment rule R⊆ for determinants: if N(x) ⊆ N(y) for distinct x, y with |N(x)| >= 2, replace y by y - x.
This keeps the determinant, gives a 0-1 matrix with |N(x)| fewer ones, and closes unconditionally:
  ratio <= 1.1031^(a+1) * theta0^(2a) <= 0.859 < c*   (a = |N(x)| >= 2; at most a+1 components, each exceptional at worst).
In a local configuration H, a vertex counts as 'x' only if none of its neighbours is a padding dummy (label >= thr):
then N_H(x) = N_G(x), and N_H(y) ⊆ N_G(y) for every y, so containment in H implies containment in G."""
def has_containment(H, thr):
    for x in H:
        if x >= thr: continue
        Nx = set(H[x])
        if len(Nx) < 2 or any(v >= thr for v in Nx): continue
        cand = None
        for v in Nx:
            s = set(H[v]) - {x}
            cand = s if cand is None else cand & s
            if not cand: break
        if cand: return True
    return False
