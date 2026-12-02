"""Cross-check the (C, D), M = ∅ formula against the graph evaluator on random pairs and on the top pairs; run the
global rule checks on the top pairs."""
import sys, random, pickle; sys.path.insert(0, '.')
from rules_det import *
import cd_pairs_formula as F
U = pickle.load(open('halves_sig.pkl', 'rb'))
random.seed(1)
cand = [a for a in range(len(U))]
maxdiff = 0; n = 0; tested = 0
pairs = []
for a in cand:
    for b in cand:
        T = F.T_pair(U[a], U[b])
        if T is not None: pairs.append((T, a, b))
pairs.sort(reverse=True)
print("admissible M=∅ pairs (lows <= 1, no P4* on C/D):", len(pairs), " max formula T1 =", round(pairs[0][0], 6))
sample = pairs[:12] + random.sample(pairs, 40)
for T, a, b in sample:
    H = glue_CD(U[a], U[b])
    res = t1_value(H, 'x', 'u', 'y')
    maxdiff = max(maxdiff, abs(float(res['T']) - T)); tested += 1
print(f"formula vs graph evaluator on {tested} pairs: max |difference| = {maxdiff:.2e}")
print("\ntop pairs, global checks:")
for T, a, b in pairs[:12]:
    H = glue_CD(U[a], U[b]); rep = rule_report(H)
    res = t1_value(H, 'x', 'u', 'y')
    fl_ = [k for k in ('leaf', 'bridge', 'cutvertex', 'contain', 'P4*', 'P5', 'P6') if rep[k]]
    print(f"  T1={float(res['T']):.6f} h(H)/c*={float(res['h/c*']):.4f} preempted by {fl_}  "
          f"A-mems={[[NAMES[i] for i in m] for m in res['A']['mems']]} B-mems={[[NAMES[i] for i in m] for m in res['B']['mems']]}")
