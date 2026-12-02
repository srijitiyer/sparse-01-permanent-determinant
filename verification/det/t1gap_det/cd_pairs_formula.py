import sys; sys.path.insert(0, '.')
from common_det import *
fl = lambda x: float(x)
MU2 = fl(mu ** -2); TH = fl(th); TH0 = fl(th0); CS = fl(cs)
def rf(d): return TH if d <= 3 else TH0
def psiinv(d): return fl(1 / psi(int(d)))
def T_pair(a, b):
    """exact T1 for M = ∅ from the C-half a and the D-half b, or None if excluded (lows > 1 or P4* on C / D)."""
    d1, d2 = a['d1'], b['d1']; d3, d4 = 1 + a['k'], 1 + b['k']
    if (d1 <= 3) + (d2 <= 3) + (d3 <= 3) + (d4 <= 3) > 1: return None
    if a['i'] not in (0, 2) and a['k'] <= 2 and d3 >= 3: return None
    if b['i'] not in (0, 2) and b['k'] <= 2 and d4 >= 3: return None
    fu = MU2 * rf(d1) * rf(d2); fy = MU2 * rf(d3) * rf(d4)
    w3low = a['k'] <= 2; w4low = b['k'] <= 2
    lowY3 = a['cl_A4'] or w3low; lowY4 = b['cl_A4'] or w4low
    F3 = MU2 / TH * psiinv(d3) * rf(d4) * a['rN3']; F4 = MU2 / TH * psiinv(d4) * rf(d3) * b['rN3']
    alpha = (F3 * a['hC'] * (CS if lowY4 else 1) + F4 * b['hC'] * (CS if lowY3 else 1)) / CS
    FB1 = MU2 / TH * psiinv(d1) * rf(d2) * a['rNw1']; FB2 = MU2 / TH * psiinv(d2) * rf(d1) * b['rNw1']
    bCp = a['hCp'] if a['hCp'] is not None else (CS if (a['cl_B1'] or w3low) else 1)
    bDp = b['hCp'] if b['hCp'] is not None else (CS if (b['cl_B1'] or w4low) else 1)
    beta = (FB1 * bCp * (CS if lowY4 else 1) + FB2 * (CS if lowY3 else 1) * bDp) / CS
    return fu * min(1, alpha) + fy * min(1, beta)
