"""Determinant closure, version 2: reuse every permanent frame (closure_general.frames / pair_frames, parallel-thread
gadgets) with the C4-free restriction removed, plus frames for the three 4-cycle-rule configurations that cannot
absorb an exceptional child: (deg r1, deg r2, t) = (2,5,2), (3,3,2), (4,6,3)."""
import itertools, pickle, sys, time
import networkx as nx
sys.path.insert(0, "../perm")
import closure_general as CG
from exactg import exc1, exc2, hval
from detexh import det_bip
MAXD = 6
def ok(H): return max(d for _, d in H.degree()) <= MAXD and nx.is_connected(H) and nx.is_bipartite(H)
def attach_sets(X, col, c, k, dist, cap):
    cand = [v for v in X if col[v] == c and X.degree(v) < cap]
    return itertools.combinations(cand, k)
CG.ok = ok; CG.attach_sets = attach_sets
def classify(H):
    n = H.number_of_nodes() // 2; degs = [d for _, d in H.degree()]; d = det_bip(H)
    if min(degs) <= 2: return (1 if exc1(d, n, degs) else 0), d, degs
    return (2 if exc2(d, n, degs) else 0), d, degs
CONF = [(2, 5, 2), (3, 3, 2), (4, 6, 3)]
def c4_frames(X, out):
    X = CG.fresh(X); N = X.number_of_nodes(); col = CG.colour(X)
    for (a, b, t) in CONF:
        for c in (0, 1):                     # rows = colour class c
            rows = [v for v in X if col[v] == c]; cols = [v for v in X if col[v] != c]
            for r1 in rows:
                # (i) adjacent child: r1 keeps degree a in X; r2 new with t columns of N(r1) and b-1-t others among cols \\ N(r1)
                if X.degree(r1) == a:
                    for T in itertools.combinations(list(X[r1]), t):
                        rest = [w for w in cols if w not in X[r1] and X.degree(w) < MAXD]
                        for R in itertools.combinations(rest, b - 1 - t):
                            for dc in (2, 3, 4, 5):
                                for Sc in itertools.combinations([v for v in rows if v != r1 and X.degree(v) < MAXD], dc - 1):
                                    H = X.copy(); r2, cc = N, N + 1
                                    H.add_edges_from([(r2, w) for w in T + R] + [(r2, cc)] + [(cc, v) for v in Sc])
                                    if ok(H): out.append(H)
                # (ii) non-adjacent child: r1 has degree a-1 in X (loses c); r2 new with t columns of N(r1) and b-t others
                if X.degree(r1) == a - 1 and a - t >= 1:
                    for T in itertools.combinations(list(X[r1]), t):
                        rest = [w for w in cols if w not in X[r1] and X.degree(w) < MAXD]
                        for R in itertools.combinations(rest, b - t):
                            for dc in (2, 3, 4, 5):
                                for Sc in itertools.combinations([v for v in rows if v != r1 and X.degree(v) < MAXD], dc - 1):
                                    H = X.copy(); r2, cc = N, N + 1
                                    H.add_edges_from([(r2, w) for w in T + R] + [(cc, r1)] + [(cc, v) for v in Sc])
                                    if ok(H): out.append(H)
def p6_frames(X, out):
    X = CG.fresh(X); N = X.number_of_nodes(); col = CG.colour(X)
    for c in (0, 1):
        for k0 in (1, 2, 3):
            for k1 in (1, 2, 3):
                for S0 in attach_sets(X, col, c, k0, None, 6):
                    for S1 in attach_sets(X, col, 1 - c, k1, None, 6):
                        for nth in (2, 3):
                            H = X.copy(); p0, q = N, N + 1; nxt = N + 2
                            H.add_edges_from([(p0, s) for s in S0] + [(q, s) for s in S1])
                            for _ in range(nth):
                                H.add_edges_from([(p0, nxt), (nxt, nxt + 1), (nxt + 1, q)]); nxt += 2
                            if ok(H): out.append(H)
def main():
    seeds = []
    for f in sys.argv[1:]: seeds += pickle.load(open(f, "rb"))
    store = CG.Store()
    for X in seeds:
        k, d, degs = classify(X)
        if k: store.add(X)
    print("det-exceptional seeds:", store.n, flush=True)
    checked = CG.Store(); t0 = time.time(); rnd = 0
    while True:
        rnd += 1; cur = store.all(); cands = []; new = []
        for X in cur:
            CG.frames(X, cands); c4_frames(X, cands); p6_frames(X, cands)
        for X, Y in itertools.combinations_with_replacement(cur, 2):
            CG.pair_frames(X, Y, cands)
            if X is not Y: CG.pair_frames(Y, X, cands)
        worst = 0.0
        for H in cands:
            if not checked.add(H): continue
            k, d, degs = classify(H)
            if k:
                if store.add(H): new.append((H.number_of_nodes(), tuple(sorted(degs)), d, k))
            else: worst = max(worst, hval(d, H.number_of_nodes() // 2, degs, 1 if min(degs) <= 2 else 2))
        print(f"round {rnd}: {len(cands)} candidates, {checked.n} distinct, {len(new)} new {new[:8]}; worst non-exc {worst:.5f} ({time.time()-t0:.0f}s)", flush=True)
        if not new: break
    pickle.dump(store.all(), open("E_det.pkl", "wb")); print("E_det size", store.n)
if __name__ == "__main__": main()
