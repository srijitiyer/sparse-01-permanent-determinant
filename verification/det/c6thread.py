"""P4* exception for determinants: C6 = w-z1-p-q-r-z2-w cut off by three edges, one outside vertex o adjacent to z1 and z2
(w carries the third cut edge, to o1).  Apply the thread rule to the internal thread z1-p-q-r-z2 (L = 3, ends z1, z2 of
degree 3; both ends have other neighbours {w, o}).  The interior has two vertices on z's opposite side, so exactly one end
is matched into the thread:  |det G| <= |det(G - P - z1)| + |det(G - P - z2)|,  P = {p, q, r}.
Child G - P - z1: removed p, q, r (degree 2) and z1 (degree 3); w (degree 3) and o (degree dx) lose one edge each.
Both children are connected (every component of Y meets o1 or o's other neighbours) and have the degree-2 vertex w,
so they are bounded by c* Psi unless they are members (then G is a thread-frame parent, covered by the closure)."""
from decimal import Decimal as D, getcontext
getcontext().prec = 40
mu = D(24) ** (D(1) / D(14)); th = D(22) / D(25); th0 = D(108) ** (D(-1) / D(42)); cs = mu ** 2 / (3 * th ** 4)
def psi(d): return th ** (3 - d) if d <= 3 else th0 ** (3 - d)
def rr(d): return psi(d - 1) / psi(d)
worst = max(2 * mu ** -4 / (psi(2) ** 3 * psi(3)) * rr(3) * rr(dx) for dx in range(3, 12))
print(f"C6 internal-thread rule: factor <= {float(worst):.5f} (children bound c*, target c*)")
