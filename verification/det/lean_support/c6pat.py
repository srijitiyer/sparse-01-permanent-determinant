"""C6 component Z of H - P - p0 - q, attached only to p0 (column, ~ Z-rows S0) and q (row, ~ Z-cols S1), p0 !~ q.
No containment among Z u {p0, q} (p0, q have further neighbours outside, so only N(z) <= N(p0)/N(q) and Z-internal
pairs matter).  List the (|S0|, |S1|) patterns with |S0|+|S1| >= 4."""
import itertools
rows = ["r0", "r1", "r2"]; cols = ["c0", "c1", "c2"]
E = {("r0","c0"),("r1","c0"),("r1","c1"),("r2","c1"),("r2","c2"),("r0","c2")}
pats = set()
for k0 in range(4):
    for S0 in itertools.combinations(rows, k0):
        for k1 in range(4):
            for S1 in itertools.combinations(cols, k1):
                if k0 + k1 < 4: continue
                N = {}
                for r in rows: N[r] = {c for c in cols if (r, c) in E} | ({"p0"} if r in S0 else set())
                for c in cols: N[c] = {r for r in rows if (r, c) in E} | ({"q"} if c in S1 else set())
                bad = any(N[a] <= N[b] for grp in (rows, cols) for a in grp for b in grp if a != b)
                bad |= any(N[c] <= set(S0) for c in cols)          # N(c) <= N(p0) (p0 !~ q)
                bad |= any(N[r] <= set(S1) for r in rows)          # N(r) <= N(q)
                if not bad: pats.add((k0, k1))
print("C6 patterns (|S0|, |S1|) with >= 4 edges and no containment:", sorted(pats))
