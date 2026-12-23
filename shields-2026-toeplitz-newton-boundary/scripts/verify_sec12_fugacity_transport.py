r"""Paper section 3 (Finite Newton-face classification of local profiles) -- rem:fugacity-transport.

Verifies the Moebius transport remark added after rem:Newton-scope:

    v = -(1-p)/p,   p = 1/(1-v),            eq:boundary-fugacity-map
    p - p_b = p_b^2 (v - v_b) + O((v-v_b)^2),  eq:boundary-fugacity-linearization

where p_b is the base point of a local scaling and v_b its image (the paper's
p_* is already taken -- it is the terminal collapse point -- so the remark
writes p_bullet; here p_b).

Checks:
  (a) symbolic: series of p(v) about v_b has constant term p_b and linear
      coefficient exactly p_b^2, and the exact closed form
      v - v_b = a*lam / (p_b*(p_b + a*lam)) holds identically;
  (b) numerical rate: with p = p_b + a*lam the residual
      (v - v_b) - a*lam/p_b^2 is O(a^2) -- log-log slope asserted near 2;
  (c) singularity at p_b = 0: dv/dp = 1/p^2 blows up and v_b -> -infinity,
      and the transport is NOT uniform there -- a relative window
      a_n proportional to p_b -> 0 (the p ~ 4^{-n} window of the lower hard
      edge, companion Shields2026HardEdge) makes the linearization ratio bounded
      away from 1, so the lower hard-edge limits do not transport.

Read off the paper, not computed here:
  * the companion Shields2026HardEdge gives p_-(eps) -> 0 as eps -> 0, so
    p -> 0 is the LOWER edge; the remark's exclusion is stated in the right
    direction;
  * the converse half of thm:Newton-face determines the rank-k limit only "up
    to a nonzero constant and a nonvanishing exponential factor", which is the
    normalization allowance the remark invokes.
"""
import sympy as sp
import mpmath as mp

mp.mp.dps = 50

# ---------------------------------------------------------------- (a) symbolic
p, v, pb, vb, a, lam = sp.symbols('p v p_b v_b a lambda', positive=True)

# the map and its inverse are mutually inverse
v_of_p = -(1 - p)/p
p_of_v = 1/(1 - v)
assert sp.simplify(p_of_v.subs(v, v_of_p) - p) == 0, "p = 1/(1-v) is not inverse to v = -(1-p)/p"
assert sp.simplify(v_of_p.subs(p, p_of_v) - v) == 0, "v = -(1-p)/p is not inverse to p = 1/(1-v)"

vb_expr = -(1 - pb)/pb
# 1 - v_b = 1/p_b  is the whole content of the derivative computation
assert sp.simplify((1 - vb_expr) - 1/pb) == 0, "1 - v_b != 1/p_b"

dpdv = sp.diff(p_of_v, v)                      # = (1-v)^{-2}
dpdv_at_vb = sp.simplify(dpdv.subs(v, vb_expr))
assert sp.simplify(dpdv_at_vb - pb**2) == 0, f"dp/dv at v_b is {dpdv_at_vb}, expected p_b^2"

ser = sp.series(p_of_v.subs(v, vb_expr + sp.Symbol('h')), sp.Symbol('h'), 0, 3).removeO()
c0 = sp.simplify(ser.coeff(sp.Symbol('h'), 0))
c1 = sp.simplify(ser.coeff(sp.Symbol('h'), 1))
c2 = sp.simplify(ser.coeff(sp.Symbol('h'), 2))
assert sp.simplify(c0 - pb) == 0, f"constant term {c0} != p_b"
assert sp.simplify(c1 - pb**2) == 0, f"linear term {c1} != p_b^2"
assert sp.simplify(c2 - pb**3) == 0, f"quadratic term {c2} != p_b^3"
print(f"(a) p(v_b + h) = {sp.nsimplify(c0)} + {c1}*h + {c2}*h^2 + ...   linear coefficient = p_b^2  CONFIRMED")

# exact closed form for the induced increment
v_shift = (-(1 - (pb + a*lam))/(pb + a*lam)) - vb_expr
exact = a*lam/(pb*(pb + a*lam))
assert sp.simplify(v_shift - exact) == 0, "v - v_b != a*lam/(p_b (p_b + a lam))"
# leading term of that closed form is a*lam/p_b^2
assert sp.simplify(sp.limit(v_shift/(a*lam/pb**2), a, 0) - 1) == 0, "leading term is not a*lam/p_b^2"
print("(a) exact:  v - v_b = a*lam / (p_b (p_b + a*lam)) = (a*lam/p_b^2) * 1/(1 + a*lam/p_b)  CONFIRMED")

# --------------------------------------------------------------- (b) rate fit
def fugacity(x):
    return -(1 - x)/x

# independent route to the coefficient: central finite difference of p(v) at v_b,
# computed without sympy and without the closed form of the derivative.
for pb_num in [mp.mpf('0.95'), mp.mpf('0.6'), mp.mpf('0.25'), mp.mpf('0.05')]:
    vb_num = fugacity(pb_num)
    h = mp.mpf(10)**-20
    fd = (1/(1 - (vb_num + h)) - 1/(1 - (vb_num - h)))/(2*h)
    assert abs(fd/pb_num**2 - 1) < mp.mpf('1e-20'), f"finite difference {fd} != p_b^2 = {pb_num**2}"
print("(b) central finite difference of p(v) at v_b equals p_b^2 to 20 digits  CONFIRMED")

def residual(pb_num, lam_num, a_num):
    """|(v - v_b) - a*lam/p_b^2| for p = p_b + a*lam."""
    vb_num = fugacity(pb_num)
    vv = fugacity(pb_num + a_num*lam_num)
    return abs((vv - vb_num) - a_num*lam_num/pb_num**2)

def loglog_slope(a1, r1, a2, r2):
    return (mp.log(r2) - mp.log(r1))/(mp.log(a2) - mp.log(a1))

for pb_num in [mp.mpf('0.9'), mp.mpf('0.5'), mp.mpf('0.15')]:
    for lam_num in [mp.mpf('1'), mp.mpf('-2.5')]:
        ladder = [mp.mpf(10)**(-k) for k in range(4, 12)]
        res = [residual(pb_num, lam_num, aa) for aa in ladder]
        for i in range(len(ladder) - 1):
            s = loglog_slope(ladder[i], res[i], ladder[i+1], res[i+1])
            assert abs(s - 2) < mp.mpf('1e-3'), f"rate slope {s} != 2 at p_b={pb_num}, lam={lam_num}"
        # the O(a^2) constant is lam^2/p_b^3 (from c2 = p_b^3 via dv = dp/p_b^2)
        const = res[-1]/ladder[-1]**2
        pred = lam_num**2/pb_num**3
        assert abs(const/pred - 1) < mp.mpf('1e-4'), f"O(a^2) constant {const} != lam^2/p_b^3 = {pred}"
        print(f"(b) p_b={float(pb_num):>5}  lam={float(lam_num):>5}: residual slope 2.000, "
              f"constant/(lam^2/p_b^3) = {float(const/pred):.9f}  CONFIRMED")

# ------------------------------------------------- (c) singularity at p_b -> 0
prev = mp.mpf(0)
for k in range(1, 9):
    pb_num = mp.mpf(10)**(-k)
    dvdp = 1/pb_num**2                       # dv/dp = 1/p^2
    vb_num = fugacity(pb_num)
    assert dvdp > prev, "dv/dp must increase as p_b -> 0"
    assert vb_num < -(mp.mpf(10)**(k-1)), f"v_b = {vb_num} does not escape to -infinity at p_b=10^-{k}"
    prev = dvdp
print(f"(c) p_b -> 0: dv/dp = p_b^-2 -> infinity and v_b -> -infinity  CONFIRMED")

# The transport is uniform only when a_n = o(p_b).  At the lower hard edge of
# the companion Shields2026HardEdge the window is relative (p ~ 4^{-n}), so a_n ~ c*p_b
# and the ratio (v-v_b)/(a*lam/p_b^2) = 1/(1 + a*lam/p_b) stays bounded away
# from 1: the linearization never takes hold.
lam_num = mp.mpf(1)
for n in range(2, 12):
    pb_num = mp.mpf(4)**(-n)                 # lower hard-edge window of the companion
    a_num = pb_num/2                         # relative window: a_n = p_b/2
    ratio = (fugacity(pb_num + a_num*lam_num) - fugacity(pb_num))/(a_num*lam_num/pb_num**2)
    assert abs(ratio - mp.mpf('2')/3) < mp.mpf('1e-30'), f"ratio {ratio} != 2/3 at n={n}"
    assert abs(ratio - 1) > mp.mpf('0.3'), f"ratio {ratio} is not bounded away from 1 at n={n}"
print("(c) relative window a_n = p_b/2 at p_b = 4^-n: ratio == 2/3 for every n, bounded away")
print("    from 1 -- the lower hard-edge limits do NOT transport  CONFIRMED")

# By contrast an absolute window a_n = o(p_b) at a fixed interior base point does transport.
pb_num = mp.mpf('0.4')
for n in range(3, 14):
    a_num = mp.mpf(2)**(-n)
    ratio = (fugacity(pb_num + a_num*lam_num) - fugacity(pb_num))/(a_num*lam_num/pb_num**2)
    assert abs(ratio - 1) < 3*a_num/pb_num, f"ratio {ratio} not -> 1 at n={n}"
print("(c) absolute window a_n -> 0 at fixed p_b in (0,1]: ratio -> 1  CONFIRMED")

# range of the map: (0,1] -> (-infinity, 0], strictly increasing
assert fugacity(mp.mpf(1)) == 0, "v(1) != 0"
grid = [mp.mpf(j)/mp.mpf(200) for j in range(1, 201)]
vals = [fugacity(x) for x in grid]
assert all(vals[i] < vals[i+1] for i in range(len(vals)-1)), "v is not strictly increasing on (0,1]"
assert all(x <= 0 for x in vals), "v is not nonpositive on (0,1]"
print("(c) v maps (0,1] strictly increasingly onto (-infinity, 0]  CONFIRMED")

print("\nALL FUGACITY-TRANSPORT CHECKS PASSED")
