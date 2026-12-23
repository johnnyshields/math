"""The Lagrange-inversion kernel of sec:scalar (section 10) is V(t)=t/h(t).

The relation displayed before the rank-one moment formula is
    chi(w) = w V(chi(w)),
V(t)=t/h(t) being defined in the same sentence and the display two lines later
written in V.  This checks that the relation holds with V, so V is the kernel and
no second object is involved.

The letter Phi is not available for it: Phi_n(w,p) = psi'(w) psi(w)^{-N}
W_E(psi(w),p) is the edge-packet numerator of sections 5 and 7, built on the Morse
inverse psi.

Three routes, all independent:
  (1) algebraic  -- chi inverts h, so w V(chi(w)) = w chi(w)/h(chi(w)) = chi(w).
  (2) numeric    -- evaluate both sides for the neutral model h(t) = 1 - cos(2 sqrt t).
  (3) the two displayed forms of m_ell agree, and match the r=1 formula the paper
      states independently elsewhere as [t^ell](t/h(t))^ell.
"""
import mpmath as mp

mp.mp.dps = 40


def h(t):
    """Neutral model: h = 1 - f with f(t) = cos(2 sqrt t), so h(0)=0, h'(0)=2."""
    return 1 - mp.cos(2 * mp.sqrt(t))


def V(t):
    return t / h(t)


def chi(w):
    """The principal inverse branch of h near 0: h(chi(w)) = w."""
    return mp.findroot(lambda t: h(t) - w, mp.mpf(w) / 2)


# ---- (1)/(2) the relation chi(w) = w V(chi(w)) ----------------------------
print("w            |chi - w V(chi)|      |h(chi(w)) - w|")
worst_rel = worst_inv = mp.mpf(0)
for w in ("0.001", "0.01", "0.05", "0.1", "0.3", "0.7"):
    w = mp.mpf(w)
    c = chi(w)
    rel = abs(c - w * V(c))
    inv = abs(h(c) - w)
    worst_rel, worst_inv = max(worst_rel, rel), max(worst_inv, inv)
    print(f"{mp.nstr(w, 4):12s} {mp.nstr(rel, 6):20s} {mp.nstr(inv, 6)}")
assert worst_rel < mp.mpf(10) ** -30, worst_rel
assert worst_inv < mp.mpf(10) ** -30, worst_inv
print(f"\nmax |chi - w V(chi)| = {mp.nstr(worst_rel, 6)}  -> the relation holds with V")

# ---- (3) the two displayed forms of m_ell agree --------------------------
# m_ell = [t^{ell-1}] V'(t) V(t)^{ell-1}  =  [t^ell] V(t)^ell
def taylor_coeff(fn, order, radius="0.05"):
    """Coefficient of t^order in fn, by Cauchy integral on a small circle."""
    R = mp.mpf(radius)
    return mp.quad(
        lambda th: fn(R * mp.exp(1j * th)) * mp.exp(-1j * order * th),
        [0, 2 * mp.pi],
    ) / (2 * mp.pi * R**order)


print("\nell   [t^{l-1}]V'V^{l-1}        [t^l]V^l              |diff|")
worst = mp.mpf(0)
for ell in range(1, 7):
    left = taylor_coeff(lambda t: mp.diff(V, t) * V(t) ** (ell - 1), ell - 1)
    right = taylor_coeff(lambda t: V(t) ** ell, ell)
    d = abs(left - right)
    worst = max(worst, d)
    print(f"{ell:3d}   {mp.nstr(left.real, 12):22s} {mp.nstr(right.real, 12):22s} {mp.nstr(d, 6)}")
assert worst < mp.mpf(10) ** -25, worst
print(f"\nmax |diff| = {mp.nstr(worst, 6)}  -> both displayed forms of m_ell agree")

# the paper states the r=1 case independently as [t^ell](t/h(t))^ell, which is
# literally [t^ell] V(t)^ell -- the same kernel, confirming V is the intended symbol.
print("\nand [t^l](t/h(t))^l is the same expression, as the paper states for r=1")
print("ALL PASS: check_notation4_lagrange_kernel")
