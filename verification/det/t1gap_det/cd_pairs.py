"""Case (C, D): both C (∋ w1, attached to u and w3) and D (∋ w2, attached to u and w4) are members.
Possible in the determinant setting because w3 may have k_C >= 3 neighbours in C (no Fact K), so P4* need not apply.
T1 = f_u*min(1, alpha) + f_y*min(1, beta) is computed for every pair of locally valid halves:
  * M = ∅  : exact (H = S ∪ C ∪ D ∪ {w3, w4} is determined by the two halves);
  * M ≠ ∅  : supremum over the unknown M (m3, m4 >= 1 edges from w3, w4 into M, M-neighbours of degree >= 4,
             class bounds of pieces containing M taken as large as possible: upper bound).
Filters: at most one of d1..d4 <= 3 (T1); P4* on C (C ∉ {K2, M8}, k_C <= 2, d3 >= 3) and on D; optional local P5/P6."""
import sys; sys.path.insert(0, '.')
from common_det import *
from halves_det import halves
import numpy as np, time

fl = lambda x: float(x)
MU2 = fl(mu ** -2); TH = fl(th); TH0 = fl(th0); CS = fl(cs)
def rf(d): return TH if d <= 3 else TH0
def psiinv(d): return fl(1 / psi(int(d)))

def automorphisms(G):
    return list(nx.isomorphism.GraphMatcher(G, G).isomorphisms_iter())
AUT = {i: automorphisms(Z) for i, Z in enumerate(E)}

def signature(h):
    i, w1, N3 = h['i'], h['w1'], h['N3']; Z = E[i]
    degH = {v: Z.degree(v) + (1 if v in N3 else 0) for v in Z}; degH[w1] = Z.degree(w1) + 1
    s = dict(h)
    s['hC'] = fl(HE[i]); s['d1'] = Z.degree(w1) + 1
    s['rN3'] = float(np.prod([rf(degH[v]) for v in N3]))
    s['rNw1'] = float(np.prod([rf(degH[v]) for v in Z[w1]]))
    s['cl_A4'] = Z.degree(w1) <= 2 or any(degH[v] <= 2 for v in Z if v != w1)
    s['cl_B1'] = any(degH[v] - (1 if v in Z[w1] else 0) <= 2 for v in Z if v != w1)
    Cp = nx.Graph(Z.subgraph([v for v in Z if v != w1])); Cp.add_edges_from(('w3', v) for v in N3)
    j = member_index(Cp) if Cp.number_of_nodes() % 2 == 0 else None
    s['hCp'] = fl(HE[j]) if j is not None else None
    s['p56'] = h['p5'] or h['p6']
    return s

t0 = time.time()
HS = [h for h in halves() if not h['cut'] and not h['bridge']]
seen = set(); U = []
for h in HS:
    key = min((h['i'], s[h['w1']], tuple(sorted(s[v] for v in h['N3']))) for s in AUT[h['i']])
    if key in seen: continue
    seen.add(key); U.append(signature(h))
print(f"halves (no local cut/bridge): {len(HS)}, up to automorphism: {len(U)}  ({time.time()-t0:.0f}s)")

def arr(key): return np.array([s[key] for s in U], dtype=float)
d1 = arr('d1'); k = arr('k'); rN3 = arr('rN3'); rNw1 = arr('rNw1'); hC = arr('hC')
clA4 = np.array([s['cl_A4'] for s in U]); clB1 = np.array([s['cl_B1'] for s in U])
isK2M8 = np.array([s['i'] in (0, 2) for s in U]); isK2k1 = np.array([s['i'] == 0 and s['k'] == 1 for s in U])
hCp = np.array([s['hCp'] if s['hCp'] is not None else np.nan for s in U])
p56 = np.array([s['p56'] for s in U])
rvec = np.vectorize(rf); psiv = np.vectorize(psiinv)

def run(Mempty, m3=0, m4=0, use_p56=False):
    best = (-1, None)
    n = len(U)
    for a in range(n):
        if use_p56 and p56[a]: continue
        # C-half = a (index), D-halves vectorised
        D3 = 1 + k[a] + m3; D4 = 1 + k + m4
        lows = (d1[a] <= 3) + (d1 <= 3).astype(int) + (D3 <= 3) + (D4 <= 3).astype(int)
        ok = lows <= 1
        # P4* on C and on D (endpoints u and w3 / w4 of degree >= 3)
        if (not isK2M8[a]) and k[a] <= 2 and D3 >= 3: continue
        ok &= ~((~isK2M8) & (k <= 2) & (D4 >= 3))
        if use_p56: ok &= ~p56
        if not ok.any(): continue
        fu = MU2 * rf(d1[a]) * rvec(d1)
        fy = MU2 * rf(D3) * rvec(D4)
        F3 = MU2 / TH * psiinv(D3) * rvec(D4) * rN3[a] * (TH0 ** m3)
        F4 = MU2 / TH * psiv(D4) * rf(D3) * rN3 * (TH0 ** m4)
        w4low = (k + m4) <= 2; w3low = (k[a] + m3) <= 2
        lowY4 = clA4 | w4low          # Y4 = D + w4 (+M) in A3
        lowY3 = clA4[a] or w3low      # Y3 = C + w3 (+M) in A4
        if Mempty:
            bY4 = np.where(lowY4, CS, 1.0); bY3 = CS if lowY3 else 1.0
        else:                          # Y4 may be a member only if D = K2 with k_D = 1 (then h <= 0.9423)
            bY4 = np.where(isK2k1, np.maximum(np.where(lowY4, CS, 1.0), 0.94231), np.where(lowY4, CS, 1.0))
            bY3 = max(CS if lowY3 else 1.0, 0.94231 if isK2k1[a] else 0)
        alpha = (F3 * hC[a] * bY4 + F4 * hC * bY3) / CS
        FB1 = MU2 / TH * psiinv(d1[a]) * rvec(d1) * rNw1[a]
        FB2 = MU2 / TH * psiv(d1) * rf(d1[a]) * rNw1
        if Mempty:
            bCp = hCp[a] if not np.isnan(hCp[a]) else (CS if (clB1[a] or w3low) else 1.0)
            bDp = np.where(~np.isnan(hCp), hCp, np.where(clB1 | w4low, CS, 1.0))
            bB1 = bCp * np.where(lowY4, CS, 1.0)
            bB2 = (CS if lowY3 else 1.0) * bDp
        else:                          # B1, B2 connected (through M): class bounds
            bB1 = np.where(clB1[a] | w3low | lowY4, CS, 1.0)
            bB2 = np.where(lowY3 | clB1 | w4low, CS, 1.0)
        beta = (FB1 * bB1 + FB2 * bB2) / CS
        T = fu * np.minimum(1, alpha) + fy * np.minimum(1, beta)
        T = np.where(ok, T, -1)
        b = int(np.argmax(T))
        if T[b] > best[0]: best = (float(T[b]), (a, b, float(alpha[b]), float(beta[b]), float(fu[b]), float(fy[b])))
    return best

def desc(a):
    s = U[a]; return f"{NAMES[s['i']]} w1={s['w1']}(d1={int(s['d1'])}) N3={sorted(s['N3'])} k={s['k']}"
print("NOTE: with M = ∅ and C, D members (even order), |V(H)| = 5 + |C| + |D| is odd, so H is unbalanced (det 0):"
      "\n      the M = ∅ rows below are for completeness only; the case cannot occur for a square matrix.")
for use in (False, True):
    tag = "with P5/P6 pre-emption" if use else "without P5/P6"
    T0, info = run(True, use_p56=use)
    print(f"\nM = ∅ ({tag}): max T1 = {T0:.6f}")
    if info: a, b, al, be, fu, fy = info; print(f"   C: {desc(a)}\n   D: {desc(b)}\n   alpha={al:.5f} beta={be:.5f} f_u={fu:.5f} f_y={fy:.5f}")
    worst = (-1, None)
    for m3 in (1, 2, 3):
        for m4 in (1, 2, 3):
            Tm, inf = run(False, m3, m4, use_p56=use)
            if Tm > worst[0]: worst = (Tm, (m3, m4, inf))
    print(f"M ≠ ∅ ({tag}): sup T1 = {worst[0]:.6f} at (m3, m4) = {worst[1][:2]}")
    if worst[1][2]: a, b, al, be, fu, fy = worst[1][2]; print(f"   C: {desc(a)}\n   D: {desc(b)}\n   alpha={al:.5f} beta={be:.5f} f_u={fu:.5f} f_y={fy:.5f}")
import pickle; pickle.dump(U, open('halves_sig.pkl', 'wb'))
print(f"total {time.time()-t0:.0f}s")
