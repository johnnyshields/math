r"""Paper section 4 (Möbius collapse and universal point-to-band opening) -- sec:mobius-opening.

Section 4, thm:square-root-opening.

Two claims, both checked here, on the normalized slice d_1 = 1
(gamma + sum alpha + sum beta = 1):

  (a) DEFECT EXPANSION.  With alpha = (A, u), beta = (B, v), E = u + v,
      the Toeplitz defect satisfies

          d(D) = A B E + O(E^2),

      and the LINEAR coefficient is independent of the direction of approach
      -- of how E splits between numerator and denominator (theta) and of how
      the deficit is taken off A and B (c).  That independence is exactly what
      makes the constant 4 in the width law direction-free, which is what the
      was left unargued.  Checked symbolically.

  (b) WIDTH LAW.  p_+ - p_- ~ 4 sqrt(d(D)) as E -> 0, checked numerically in
      three approach directions over six decades, together with the escape
      rate tau_+ ~ (A B E)^{-1/2} of the rank-one critical points.

The width law is a corollary of the EXACT identity Var(mu_f) = 2 d(D)
(cor:variance-defect) once the rescaled measure is known to tend to the
arcsine law, whose variance on [-1,1] is 1/2: 2d/h^2 -> 1/2 gives h ~ 2 sqrt(d)
and hence width ~ 4 sqrt(d).  No expansion of the critical values is needed.
"""
import sympy as sp
import mpmath as mp

# ---------------------------------------------------------------- (a) exact
A0, E, th, c = sp.symbols('A0 E theta c', positive=True)


def defect_sym(al, be):
    c1 = sum(al) + sum(be)
    c2 = (sum(b ** 2 for b in be) - sum(a ** 2 for a in al)) / 2
    c3 = (sum(a ** 3 for a in al) + sum(b ** 3 for b in be)) / 3
    d1 = c1
    d2 = c2 + c1 ** 2 / 2
    d3 = c3 + c1 * c2 + c1 ** 3 / 6
    return sp.simplify((d2 ** 2 - d1 * d3) / d1 ** 4)


print("(a) defect expansion on the normalized slice")
mob = sp.simplify(defect_sym([A0], [1 - A0]))
print(f"    Mobius stratum (a=b=1, A+B=1):  d = {mob}")
assert mob == 0, "defect must vanish identically on the Mobius stratum"

u, v = th * E, (1 - th) * E
A, B = A0 - c * E, (1 - A0) - (1 - c) * E
ser = sp.series(sp.expand(defect_sym([A, u], [B, v])), E, 0, 3).removeO()
const = sp.simplify(sp.expand(ser).coeff(E, 0))
lin = sp.simplify(sp.expand(ser).coeff(E, 1))
print(f"    E^0 coefficient : {const}")
print(f"    E^1 coefficient : {sp.factor(lin)}      A*B = {sp.factor(A0*(1-A0))}")
assert const == 0
assert sp.simplify(lin - A0 * (1 - A0)) == 0, "linear coefficient is not A B"
assert sp.simplify(sp.diff(lin, th)) == 0 and sp.simplify(sp.diff(lin, c)) == 0, \
    "linear coefficient depends on the approach direction"
print("    => d = A B E + O(E^2), linear term free of theta and c.")

# ------------------------------------------------------------ (b) numerical
mp.mp.dps = 60


def bisect(g, a, b, it=400):
    fa = g(a)
    for _ in range(it):
        m = (a + b) / 2
        fm = g(m)
        if mp.sign(fm) == mp.sign(fa):
            a, fa = m, fm
        else:
            b = m
        if abs(b - a) < mp.mpf('1e-50'):
            break
    return (a + b) / 2


def band(A, u, B, v):
    """rank-one critical points and band endpoints of
    f = (1-At)(1-ut)/((1+Bt)(1+vt))."""
    al, be = [A, u], [B, v]
    R = lambda t: (sum(a / (1 - a * t) for a in al)
                   + sum(b / (1 + b * t) for b in be))
    f = lambda t: (1 - A * t) * (1 - u * t) / ((1 + B * t) * (1 + v * t))
    xs, ys = sorted([1 / A, 1 / u]), sorted([1 / B, 1 / v])
    ep = mp.mpf('1e-30')
    tp = bisect(R, xs[0] * (1 + ep), xs[1] * (1 - ep))
    tm = bisect(R, -ys[1] * (1 - ep), -ys[0] * (1 + ep))
    return tp, tm, 1 / (1 - f(tp)), 1 / (1 - f(tm))


def defect_num(A, u, B, v):
    al, be = [A, u], [B, v]
    c1 = sum(al) + sum(be)
    c2 = (sum(b ** 2 for b in be) - sum(a ** 2 for a in al)) / 2
    c3 = (sum(a ** 3 for a in al) + sum(b ** 3 for b in be)) / 3
    d1, d2 = c1, c2 + c1 ** 2 / 2
    d3 = c3 + c1 * c2 + c1 ** 3 / 6
    return (d2 ** 2 - d1 * d3) / d1 ** 4


print()
print("(b) width law and escape rate")
print(f"{'dir':>7} {'E':>8} {'p_+ - p_-':>17} {'4 sqrt(d)':>17} "
      f"{'ratio':>14} {'tau_+ sqrt(ABE)':>17}")
for thv, cv, tag in ((mp.mpf('0.5'), mp.mpf('0.5'), 'symm'),
                     (mp.mpf('0.2'), mp.mpf('0.8'), 'skew'),
                     (mp.mpf('0.9'), mp.mpf('0.3'), 'skew2')):
    prev = None
    for e in (2, 3, 4, 5, 6, 7):
        Ev = mp.mpf(10) ** (-e)
        uu, vv = thv * Ev, (1 - thv) * Ev
        AA, BB = (1 - Ev) * cv, (1 - Ev) * (1 - cv)
        tp, tm, pp, pm = band(AA, uu, BB, vv)
        w, dd = pp - pm, defect_num(AA, uu, BB, vv)
        ratio = w / (4 * mp.sqrt(dd))
        esc = tp * mp.sqrt(AA * BB * Ev)
        print(f"{tag:>7} {mp.nstr(Ev,2):>8} {mp.nstr(w,10):>17} "
              f"{mp.nstr(4*mp.sqrt(dd),10):>17} {mp.nstr(ratio,12):>14} "
              f"{mp.nstr(esc,10):>17}")
        assert abs(ratio - 1) < mp.mpf('1e-8'), f"width law fails, {tag}, E={Ev}"
        assert abs(esc - 1) < mp.mpf('0.06'), f"escape rate off, {tag}, E={Ev}"
        if prev is not None:
            assert abs(ratio - 1) <= abs(prev - 1) + mp.mpf('1e-30')
        prev = ratio

print()
print("VERDICT: d = A B E + O(E^2) with a direction-free linear term;")
print("  p_+ - p_- = 4 sqrt(d) to full precision in every direction tested;")
print("  tau_+ ~ (A B E)^{-1/2}, confirming the E^{-1/2} escape scale.")
