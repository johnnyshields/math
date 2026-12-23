r"""Paper appendix A (Spectral-image Schur tests) -- app:spectral-tests.

Appendix A, eq:app-fractional-density: the four representation facts.

verify_appA_fractional_cayley.py already checks positivity, total mass one and
that the moments reconstruct the germ.  What the appendix additionally needs,
and did not state, is that G_a IS the Cauchy transform:

  (i)   the principal branch of ((z-1)/z)^{1/a} is holomorphic on C \ [0,1] and
        1 - (1-w)^{2/a} has no zero there, so G_a has no poles off [0,1];
  (ii)  G_a is real on (1, oo), so the only jump is across [0,1];
  (iii) Stieltjes inversion returns eq:app-fractional-density;
  (iv)  endpoint exponents 1/a - 1 at both ends, hence integrability.

Concrete a at high precision; the free-exponent symbolic limit is unnecessary.
"""
import mpmath as mp

mp.mp.dps = 40

AS = [mp.mpf('1.5'), mp.mpf(2), mp.mpf(7) / 3, mp.mpf(5), mp.mpf(10)]


def r_a(x, a):
    return ((1 - x) / x) ** (1 / a)


def dens(x, a):
    r = r_a(x, a)
    th = mp.pi / a
    return (2 * r * (1 + r ** 2) * mp.sin(th)
            / (mp.pi * a * x * (1 - x)
               * (1 - 2 * r ** 2 * mp.cos(2 * th) + r ** 4)))


def M_a(w, a):
    return (2 * w * (1 - w) ** (1 / a)
            / (a * (1 - w) * (1 - (1 - w) ** (2 / a))))


def G_a(zz, a):
    return M_a(1 / zz, a) / zz


print("(iv) endpoint exponents: density / t^(1/a-1) at t = x and t = 1-x")
for a in AS:
    pred = 2 * mp.sin(mp.pi / a) / (mp.pi * a)
    lo = [dens(mp.mpf(10) ** (-e), a) / (mp.mpf(10) ** (-e)) ** (1 / a - 1)
          for e in (6, 9, 12)]
    hi = [dens(1 - mp.mpf(10) ** (-e), a) / (mp.mpf(10) ** (-e)) ** (1 / a - 1)
          for e in (6, 9, 12)]
    print(f"  a={mp.nstr(a,6):>7}  x->0+ {[mp.nstr(v,10) for v in lo]}")
    print(f"  {'':>9}  x->1- {[mp.nstr(v,10) for v in hi]}"
          f"   2sin(pi/a)/(pi a)={mp.nstr(pred,10)}")
    # The correction to the leading term is a positive power of t, so a fixed
    # tolerance is the wrong test: assert the SCALING instead.  Sampling at
    # t = 1e-6, 1e-9, 1e-12 (a factor 1e6 overall), fit
    #     relative error ~ t^nu,  nu = log(err_first/err_last)/log(1e6),
    # and require nu > 0 with monotone decrease.  nu itself is reported.
    for tag, seq in (('x->0+', lo), ('x->1-', hi)):
        errs = [abs(v - pred) / pred for v in seq]
        assert errs[0] > errs[1] > errs[2], \
            f"not converging at a={a}, {tag}: {errs}"
        nu = mp.log(errs[0] / errs[-1]) / mp.log(mp.mpf(10) ** 6)
        # eq:app-cayley-endpoints states the correction as O(t^min(1,2/a)).
        # The density carries a (1-t)^{-1-1/a} factor independent of the r_a^2
        # corrections, so the true rate is min(1, 2/a): the 2/a term dominates
        # only once a >= 2.  Assert the stated exponent, not merely nu > 0.
        nu_pred = min(mp.mpf(1), 2 / a)
        print(f"  {'':>9}  {tag} fitted rate nu = {mp.nstr(nu,6)}"
              f"   predicted min(1, 2/a) = {mp.nstr(nu_pred,6)}"
              f"   (rel. err at t=1e-12: {mp.nstr(errs[-1],6)})")
        assert abs(nu - nu_pred) < mp.mpf('0.05'), \
            f"correction exponent at a={a}, {tag}: fitted {nu}, stated {nu_pred}"
    assert 1 / a - 1 > -1
print("  => exponent 1/a - 1 > -1 at both ends, constant 2 sin(pi/a)/(pi a),")
print("     correction O(t^min(1,2/a)) as stated in eq:app-cayley-endpoints.")

print()
print("denominator |1 - r^2 e^{2 i pi/a}|^2 > 0 on (0,1)")
for a in AS:
    th = mp.pi / a
    mn = min(1 - 2 * r_a(mp.mpf(i) / 200, a) ** 2 * mp.cos(2 * th)
             + r_a(mp.mpf(i) / 200, a) ** 4 for i in range(1, 200))
    print(f"  a={mp.nstr(a,6):>7}  min = {mp.nstr(mn,10)}")
    assert mn > 0

print()
print("(ii) G_a real on (1, oo)")
for a in AS:
    m = max(abs(mp.im(G_a(mp.mpf(t), a))) for t in ('1.05', '1.5', '3', '20'))
    print(f"  a={mp.nstr(a,6):>7}  max |Im G_a| = {mp.nstr(m,6)}")
    assert m < mp.mpf('1e-30')

print()
print("(i) min |1 - ((z-1)/z)^(2/a)| over a grid off [0,1]")
for a in AS:
    mn = mp.inf
    for re in [mp.mpf(k) / 4 for k in range(-8, 13)]:
        for im in [mp.mpf(k) / 4 for k in range(-8, 9)]:
            zz = mp.mpc(re, im)
            if abs(im) < mp.mpf('1e-12') and 0 <= re <= 1:
                continue
            if abs(zz) < mp.mpf('1e-6'):
                continue
            mn = min(mn, abs(1 - ((zz - 1) / zz) ** (2 / a)))
    print(f"  a={mp.nstr(a,6):>7}  min = {mp.nstr(mn,8)}")
    assert mn > mp.mpf('1e-6')
print("  (argument: zeta=(z-1)/z omits (-oo,0] for z off [0,1], so")
print("   |arg zeta| < pi and |(2/a) arg zeta| < 2 pi/a <= 2 pi when a > 1;")
print("   zeta^{2/a} = 1 then forces arg zeta = 0, |zeta| = 1, i.e. z = oo.)")

print()
print("(iii) -Im G_a(x+i0)/pi equals the displayed density")
for a in AS:
    worst = mp.mpf(0)
    for i in (1, 3, 7, 11, 15, 19):
        xx = mp.mpf(i) / 20
        lhs = -mp.im(G_a(mp.mpc(xx, mp.mpf('1e-30')), a)) / mp.pi
        worst = max(worst, abs(lhs - dens(xx, a)) / abs(dens(xx, a)))
    print(f"  a={mp.nstr(a,6):>7}  max relative discrepancy = {mp.nstr(worst,6)}")
    assert worst < mp.mpf('1e-20'), f"inversion mismatch at a={a}"

print()
print("z G_a(z) -> 1 at infinity")
for a in AS:
    vals = [G_a(mp.mpf(10) ** e, a) * mp.mpf(10) ** e for e in (4, 6, 8)]
    print(f"  a={mp.nstr(a,6):>7}  {[mp.nstr(v,12) for v in vals]}")
    assert abs(vals[-1] - 1) < mp.mpf('1e-7')

print()
print("ALL FOUR REPRESENTATION REQUIREMENTS CONFIRMED for a > 1.")
