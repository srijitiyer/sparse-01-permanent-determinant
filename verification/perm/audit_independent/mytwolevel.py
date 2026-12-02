"""Independent two-level T1 / T2 values from explicit local graphs (second neighbours included)."""
import itertools
from decimal import Decimal as D
from myfactors import Local, CS, bound, MU, TH, TH0, psi

SECOND = (3, 4)          # second-neighbour types (degree 2 behaves exactly like 3 for r and forcing)
FIRST = (2, 3, 4, 5, 6)  # degrees of the four other neighbours of the ends


def build_T1(du, dw, su, sw):
    G = Local()
    G.v("p0", 3); G.v("q", 3); G.v("p1", 2)
    G.e("p0", "p1"); G.e("p1", "q")
    for i in range(2):
        G.v(f"u{i}", du[i]); G.e("p0", f"u{i}")
        for j, d in enumerate(su[i]):
            G.v(f"u{i}_{j}", d); G.e(f"u{i}", f"u{i}_{j}")
        G.v(f"w{i}", dw[i]); G.e("q", f"w{i}")
        for j, d in enumerate(sw[i]):
            G.v(f"w{i}_{j}", d); G.e(f"w{i}", f"w{i}_{j}")
    return G


def T1_value(du, dw, su, sw, cap=True):
    G = build_T1(du, dw, su, sw)
    tot1 = D(0); tot2 = D(0)
    for rem, newdeg2, inner in ((["p1", "p0"], "q", ["w0", "w1"]), (["p1", "q"], "p0", ["u0", "u1"])):
        r, low, _ = G.ratio(rem)
        one = r * bound(low)               # IH on the child (always c*: the end drops to 2)
        two = D(0)
        for x in inner:
            rr, ll, _ = G.ratio(rem + [newdeg2, x])
            two += rr * bound(ll)
        tot1 += one
        tot2 += min(one, two) if cap else two
    return tot1 / CS, tot2 / CS


def T2_value(du, dw, su):
    G = Local()
    G.v("p0", 3); G.v("q", 3); G.v("p1", 2); G.v("p2", 2)
    G.e("p0", "p1"); G.e("p1", "p2"); G.e("p2", "q")
    for i in range(2):
        G.v(f"u{i}", du[i]); G.e("p0", f"u{i}")
        for j, d in enumerate(su[i]):
            G.v(f"u{i}_{j}", d); G.e(f"u{i}", f"u{i}_{j}")
        G.v(f"w{i}", dw[i]); G.e("q", f"w{i}")
    r1, low1, _ = G.ratio(["p1", "p2"])
    r2, low2, _ = G.ratio(["p1", "p2", "p0", "q"])
    one = r1 * bound(low1)
    two = D(0)
    for x in ("u0", "u1"):
        rr, ll, _ = G.ratio(["p1", "p2", "p0", x])
        two += rr * bound(ll)
    single = (one + r2 * bound(low2)) / CS
    cert = (min(one, two) + r2 * bound(low2)) / CS
    return single, cert


def seconds(d):
    return list(itertools.combinations_with_replacement(SECOND, d - 1))


if __name__ == "__main__":
    worst = (D(0), None); worst_nocap = (D(0), None); n = 0
    worst_single_T1 = D(0)
    for du in itertools.combinations_with_replacement(FIRST, 2):
        for dw in itertools.combinations_with_replacement(FIRST, 2):
            if sum(1 for d in du + dw if d >= 4) < 3:
                continue
            for su in itertools.product(seconds(du[0]), seconds(du[1])):
                for sw in itertools.product(seconds(dw[0]), seconds(dw[1])):
                    s1, s2 = T1_value(du, dw, su, sw)
                    _, s2n = T1_value(du, dw, su, sw, cap=False)
                    n += 1
                    worst_single_T1 = max(worst_single_T1, s1)
                    if s2 > worst[0]: worst = (s2, (du, dw, su, sw, float(s1)))
                    if s2n > worst_nocap[0]: worst_nocap = (s2n, (du, dw, su, sw))
    print("T1 configurations:", n, " worst one-level", float(worst_single_T1))
    print("T1 worst certified (inner capped by IH):", float(worst[0]), worst[1])
    print("T1 worst if inner expansion forced (no cap):", float(worst_nocap[0]), worst_nocap[1])
    # T2
    w = (D(0), None); ws = D(0)
    for du in itertools.combinations_with_replacement((4, 5, 6), 2):
        for dw in itertools.combinations_with_replacement((4, 5, 6), 2):
            for su in itertools.product(seconds(du[0]), seconds(du[1])):
                s, c = T2_value(du, dw, su)
                ws = max(ws, s)
                if c > w[0]: w = (c, (du, dw, su, float(s)))
    print("T2 worst one-level", float(ws), " worst certified", float(w[0]), w[1])
    # which non-T1 L=1 (3,3) configurations exceed 1 at one level? (should be none)
    bad = []
    for du in itertools.combinations_with_replacement(FIRST, 2):
        for dw in itertools.combinations_with_replacement(FIRST, 2):
            if sum(1 for d in du + dw if d >= 4) >= 3: continue
            G = build_T1(du, dw, [seconds(d)[0] for d in du], [seconds(d)[0] for d in dw])
            tot = D(0)
            for rem in (["p1", "p0"], ["p1", "q"]):
                r, low, _ = G.ratio(rem); tot += r * bound(low)
            if tot / CS > 1: bad.append((du, dw, float(tot / CS)))
    print("non-T1 L=1 (3,3) configurations with one-level > 1:", bad)
