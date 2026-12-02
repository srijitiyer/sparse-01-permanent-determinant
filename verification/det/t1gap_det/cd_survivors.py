"""All (C, D) pairs with M = ∅ (unordered: H(a,b) ≅ H(b,a) with the same T1), full determinant rule checks."""
import sys, pickle, time; sys.path.insert(0, '.')
from rules_det import *
from fastp4 import p4star_fast
import cd_pairs_formula as F
U = pickle.load(open('halves_sig.pkl', 'rb'))
pairs = []
for a in range(len(U)):
    for b in range(a, len(U)):
        T = F.T_pair(U[a], U[b])
        if T is not None: pairs.append((T, a, b))
pairs.sort(reverse=True)
print("unordered admissible pairs:", len(pairs), " max T1:", round(pairs[0][0], 6), flush=True)
t0 = time.time(); surv = []; surv56 = []; stats = collections.Counter()
START = int(sys.argv[1]); END = min(int(sys.argv[2]), len(pairs))
LIMIT = END
for n_, (T, a, b) in enumerate(pairs[START:END], start=START):
    H = glue_CD(U[a], U[b])
    # local checks were done per half (leaf, R⊆, cut vertex, bridge); confirm cheaply, then global P4*, P5/P6
    if containment(H) or nx.has_bridges(H) or list(nx.articulation_points(H)): stats['local'] += 1; continue
    if p4star_fast(H): stats['P4*'] += 1; continue
    th = threads(H)
    cnt = collections.Counter(t[0] for t in th if len(set(t[0])) == 2)
    p56 = any(len(set(t[0])) == 1 for t in th) or any(c >= 2 for c in cnt.values())
    surv.append((T, a, b))
    if not p56: surv56.append((T, a, b))
    if n_ % 2000 == 0: print(f"  {n_} checked, {len(surv)} survivors so far ({time.time()-t0:.0f}s)", flush=True)
print(f"checked pairs [{START},{END}) in {time.time()-t0:.0f}s: {dict(stats)}")
def show(lst, tag):
    print(f"{tag}: {len(lst)} survivors; worst T1 = {lst[0][0]:.6f}" if lst else f"{tag}: 0 survivors")
    for T, a, b in lst[:3]:
        H = glue_CD(U[a], U[b]); res = t1_value(H, 'x', 'u', 'y')
        sa, sb = U[a], U[b]
        print(f"   T1={float(res['T']):.6f} h(H)/c*={float(res['h/c*']):.4f}  C={NAMES[sa['i']]} w1={sa['w1']} N3={sorted(sa['N3'])}"
              f"  D={NAMES[sb['i']]} w2={sb['w1']} N4={sorted(sb['N3'])}  A-members={[[NAMES[i] for i in m] for m in res['A']['mems']]}"
              f" B-members={[[NAMES[i] for i in m] for m in res['B']['mems']]}")
show(surv, "survivors without P5/P6 pre-emption"); show(surv56, "survivors with P5/P6 pre-emption")
pickle.dump((surv, surv56, dict(stats)), open(f'cd_survivors_{START}_{END}.pkl', 'wb'))
