"""Good 4-cycles: a 4-cycle whose row pair (or column pair) (d1 <= d2, overlap t) lies in the region where the 4-cycle
rule closes, even with one exceptional child unless the configuration is one of the three framed ones."""
import itertools
GOOD = set()
for (d1, d2, t) in [(2, 3, 2), (2, 4, 2), (2, 5, 2), (3, 3, 2), (3, 4, 3), (3, 5, 3), (3, 6, 3), (4, 4, 3), (4, 5, 3),
                    (4, 5, 4), (4, 6, 3), (4, 6, 4), (5, 5, 4), (5, 6, 4), (5, 6, 5), (6, 6, 4), (6, 6, 5)]:
    GOOD.add((d1, d2, t))
def good_pair(d1, d2, t):
    a, b = min(d1, d2), max(d1, d2)
    if a == b == t: return True                                  # identical rows: det = 0
    return any((a, b, s) in GOOD for s in range(2, t + 1))       # the factor decreases as the overlap grows
def has_good_c4(H):
    deg = dict(H.degree())
    for u in H:
        nb = list(H[u])
        for a, b in itertools.combinations(nb, 2):
            common = set(H[a]) & set(H[b])
            if len(common) < 2: continue
            # rows a, b (overlap = common), or for the columns: u and any other common neighbour v
            if good_pair(deg[a], deg[b], len(common)): return True
            for v in common:
                if v == u: continue
                t2 = len(set(H[u]) & set(H[v]))
                if good_pair(deg[u], deg[v], t2): return True
    return False
