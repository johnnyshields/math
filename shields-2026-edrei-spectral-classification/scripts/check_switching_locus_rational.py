r"""Paper section 7 (Exterior asymptotics) -- subsec:asymptotic-rigidity and
subsec:asymptotic-nonomission, lem:real-switching with eq:Sigma-real,
lem:switching-parity with eq:Sigma-unit; and the appendix rational extension
prop:app-L1-rational.

WHAT IS TESTED.  eq:Sigma-real and eq:Sigma-unit combine into

    (S)   Sigma_k is contained in [0,1] for every ODD k,

and lem:switching-parity prints (S) only for nonrational D.  lem:real-switching,
however, hypothesizes a finite-zero COUNT rather than nonrationality -- at least
k+1 finite zeros of H_z at every z off the real axis -- and prop:app-L1-rational
supplies that count on the rational strata for odd k < R = max(a,b).  So (S)
should hold on the rational strata as well.  This script tests exactly that, on
six rational witnesses, by separating the two halves of the argument:

  (i)  eq:Sigma-real off the real axis.  At every sampled nonreal z the R roots
       of H_z = (1-z)C + zA are simple and their moduli are PAIRWISE DISTINCT,
       so z lies in no Sigma_j at all, for any j, odd or even.

  (ii) eq:Sigma-unit on the real axis.  At every sampled real z the equimodular
       groups of roots of H_z are enumerated and each is checked to be a
       CONJUGATE PAIR (two nonreal roots, conjugate, simple), which is what
       lem:circular-rigidity forces, and the number N of roots of strictly
       smaller modulus is checked for parity: N odd when c = 1 - 1/z > 0, that
       is for z outside [0,1], and N even when c < 0, that is for z in (0,1).
       The pair occupies modulus ranks N+1 and N+2, so an odd rank N+1 is
       excluded outside [0,1] and an even rank N+1 is excluded inside (0,1).
       Both directions of eq:Sigma-unit are therefore checked, not only the one
       (S) uses, and each is also checked in the form the paper states it:
       |t_k| < |t_{k+1}| strictly, for every odd k off [0,1] and every even k
       inside (0,1).

THE DEGREE DROP, which is the one structural feature the rational strata have
and the nonrational ones do not.  deg H_z is R off the zero set of the affine
leading coefficient l(z) = (1-z)C_R + z A_R.  Each witness has that zero set
computed in closed form and checked against prop:app-L1-rational: it is empty or
a single REAL point, at 0 when a > b, at 1 when b > a, and interior exactly when
a = b = R with R odd.  Being real is what makes (i) hold at EVERY nonreal z, so
it is asserted rather than assumed.  Two witnesses carry the drop itself:

  Q3  a = b = R = 3, odd:  l vanishes at the interior p_* = 1/2, where the degree
      falls to 2 = k+1, so ranks 1 and 2 still exist and (S) is unaffected.
  Q4  a = b = R = 4, even, k = 3 = R-1:  l vanishes at z_0 = -4, which is real
      and outside (0,1), and there the degree falls to 3 = k, so t_{k+1} is
      infinite, |t_k| = |t_{k+1}| fails, and z_0 is not in Sigma_k by
      eq:Sigma-k.  This is the ONLY parameter in the whole rational family at
      which fewer than k+1 finite roots exist for odd k < R, and it is the one
      point at which (S) could have failed outside [0,1].  Both facts are
      asserted.

Ranks k >= R are not in scope and need no check: Sigma_R is empty because no
root of rank R+1 exists at any parameter, and for k > R with n > b the staircase
determinant vanishes identically (thm:classification(3)).

H_z is a polynomial of degree at most R here, so its roots are computed from
exact coefficients and no truncation and no tail bound enters.  Root moduli are
separated by a guard band: every modulus gap is asserted to be either below
1e-55 (an exact coincidence) or above 1e-20 (a genuine separation), never
between, so the classification into equimodular groups is not a tolerance
judgment.  mpmath at 80 digits; no float64 anywhere.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from check_stratum_widen import mp, make_rational, ok, CHECKS

mp.mp.dps = 80

ZERO = mp.mpf(10) ** (-55)      # below this two moduli are the same number
SEP = mp.mpf(10) ** (-20)       # above this they are genuinely separated
IM = mp.mpf(10) ** (-40)        # below this a root is real

PAIRS = [0]                     # equimodular pairs actually met on the real axis


def Hz_coeffs(sym, z):
    """Ascending coefficients of H_z = (1-z)C + zA, trailing zeros trimmed."""
    A, C = sym.Aco, sym.Cco
    n = max(len(A), len(C))
    out = []
    for i in range(n):
        a = A[i] if i < len(A) else mp.mpf(0)
        c = C[i] if i < len(C) else mp.mpf(0)
        out.append((1 - z) * c + z * a)
    while len(out) > 1 and abs(out[-1]) < ZERO:
        out.pop()
    return out


def roots_of(sym, z):
    co = Hz_coeffs(sym, z)
    return mp.polyroots([co[i] for i in range(len(co) - 1, -1, -1)],
                        maxsteps=200, extraprec=400)


def ell(sym, z):
    """The affine leading coefficient l(z) = (1-z)C_R + z A_R, R = max(a,b)."""
    R = max(len(sym.Aco), len(sym.Cco)) - 1
    A_R = sym.Aco[R] if R < len(sym.Aco) else mp.mpf(0)
    C_R = sym.Cco[R] if R < len(sym.Cco) else mp.mpf(0)
    return (1 - z) * C_R + z * A_R


def ell_zero(sym):
    """The zero of l, or None when l is constant.  Returned exactly."""
    R = max(len(sym.Aco), len(sym.Cco)) - 1
    A_R = sym.Aco[R] if R < len(sym.Aco) else mp.mpf(0)
    C_R = sym.Cco[R] if R < len(sym.Cco) else mp.mpf(0)
    if abs(A_R - C_R) < ZERO:
        return None
    return C_R / (C_R - A_R)


def modulus_groups(sym, z, tag):
    """Sort the roots by modulus and group the exact coincidences.  The guard
    band is asserted, so no gap is a judgment call."""
    rts = sorted(roots_of(sym, z), key=lambda t: abs(t))
    mods = [abs(t) for t in rts]
    for i in range(len(mods) - 1):
        gap = mods[i + 1] - mods[i]
        ok(gap < ZERO or gap > SEP,
           "%s: modulus gap %s in the guard band at rank %d" % (tag, mp.nstr(gap, 8), i + 1))
    groups, cur = [], [0]
    for i in range(1, len(rts)):
        if mods[i] - mods[i - 1] < ZERO:
            cur.append(i)
        else:
            groups.append(cur)
            cur = [i]
    groups.append(cur)
    return rts, mods, groups


def check_degree_and_drop(sym, k, drop_expected, tag):
    """deg H_z = R off a single REAL zero of l, located where
    prop:app-L1-rational says it is."""
    a, b = len(sym.Aco) - 1, len(sym.Cco) - 1
    R = max(a, b)
    ok(k % 2 == 1, "%s: k must be odd" % tag)
    ok(k < R, "%s: k = %d must be < R = %d" % (tag, k, R))

    z0 = ell_zero(sym)
    if drop_expected is None:
        ok(z0 is None, "%s: expected l constant, got zero at %s" % (tag, z0))
    else:
        ok(z0 is not None, "%s: expected a drop parameter, l is constant" % tag)
        ok(abs(z0 - mp.mpf(drop_expected)) < mp.mpf(10) ** (-60),
           "%s: drop parameter %s != %s" % (tag, mp.nstr(z0, 20), drop_expected))
        # Real, by construction of l from real coefficients; asserted anyway
        # because it is what carries eq:Sigma-real to every nonreal z.
        ok(abs(mp.im(mp.mpf(z0))) < IM, "%s: drop parameter is not real" % tag)
        # Location per prop:app-L1-rational, and the degree that survives
        # there.  The fall is by exactly one only in the balanced case; at an
        # unbalanced structural endpoint H_0 = C and H_1 = A, so the degree
        # drops all the way to b or to a.
        n_at_drop = len(Hz_coeffs(sym, z0)) - 1
        if a > b:
            ok(abs(z0) < IM, "%s: a > b should force the drop at z = 0" % tag)
            ok(n_at_drop == b,
               "%s: H_0 = C has degree %d, expected b = %d" % (tag, n_at_drop, b))
        elif b > a:
            ok(abs(z0 - 1) < IM, "%s: b > a should force the drop at z = 1" % tag)
            ok(n_at_drop == a,
               "%s: H_1 = A has degree %d, expected a = %d" % (tag, n_at_drop, a))
        else:
            interior = mp.mpf(0) < z0 < mp.mpf(1)
            ok(interior == (R % 2 == 1),
               "%s: a = b = R = %d, interior drop should hold iff R is odd" % (tag, R))
            ok(n_at_drop == R - 1,
               "%s: the balanced drop is by %d, expected exactly one"
               % (tag, R - n_at_drop))
        # What the shortfall means for Sigma_k.  Fewer than k+1 finite roots
        # can occur outside [0,1] only in the balanced even case at k = R-1;
        # at a structural endpoint the parameter is 0 or 1, already in [0,1].
        if n_at_drop < k + 1:
            if a == b:
                ok(k == R - 1, "%s: a balanced shortfall needs k = R-1" % tag)
                ok(not (mp.mpf(0) < z0 < mp.mpf(1)),
                   "%s: the shortfall parameter must lie outside (0,1)" % tag)
                ok(n_at_drop == k,
                   "%s: at the shortfall t_{k+1} must be infinite" % tag)
            else:
                ok(mp.mpf(0) <= z0 <= mp.mpf(1),
                   "%s: an unbalanced shortfall must sit at a structural "
                   "endpoint of [0,1]" % tag)


def check_off_axis(sym, tag):
    """eq:Sigma-real: no nonreal z carries any equimodular pair, so no Sigma_j
    meets C \\ R."""
    R = max(len(sym.Aco), len(sym.Cco)) - 1
    for x in [-2, mp.mpf(-1) / 3, 0, mp.mpf(1) / 4, mp.mpf(1) / 2,
              mp.mpf(3) / 4, 1, mp.mpf(7) / 5, 3]:
        for y in [mp.mpf(1) / 50, mp.mpf(1) / 7, mp.mpf(1) / 2, 1, mp.mpf(11) / 3, 9]:
            for sgn in (1, -1):
                z = mp.mpc(x, sgn * y)
                t = "%s at z = %s" % (tag, mp.nstr(z, 6))
                ok(abs(ell(sym, z)) > SEP, "%s: leading coefficient vanishes" % t)
                rts, mods, groups = modulus_groups(sym, z, t)
                ok(len(rts) == R, "%s: %d roots, expected %d" % (t, len(rts), R))
                ok(all(len(g) == 1 for g in groups),
                   "%s: equimodular roots off the real axis" % t)
                for i in range(len(rts)):
                    for j in range(i + 1, len(rts)):
                        ok(abs(rts[i] - rts[j]) > SEP,
                           "%s: repeated root off the real axis" % t)


def check_on_axis(sym, tag):
    """eq:Sigma-unit: every equimodular group on the real axis is a conjugate
    pair, and the rank below it has the parity lem:switching-parity gives."""
    R = max(len(sym.Aco), len(sym.Cco)) - 1
    z0 = ell_zero(sym)
    outside = [-5, -2, mp.mpf(-4) / 3, mp.mpf(-1) / 2, mp.mpf(-1) / 10,
               mp.mpf(11) / 10, mp.mpf(3) / 2, 2, mp.mpf(7) / 2, 6, 20]
    inside = [mp.mpf(1) / 100, mp.mpf(1) / 20, mp.mpf(1) / 6, mp.mpf(3) / 10,
              mp.mpf(2) / 5, mp.mpf(11) / 20, mp.mpf(7) / 10, mp.mpf(4) / 5,
              mp.mpf(19) / 20, mp.mpf(99) / 100]
    for z in outside + inside:
        z = mp.mpf(z)
        if z0 is not None and abs(z - z0) < mp.mpf(1) / 100:
            continue                       # the drop parameter has its own check
        c = 1 - 1 / z
        want_odd = c > 0
        ok(want_odd == (not (mp.mpf(0) < z < mp.mpf(1))),
           "sign of c = 1 - 1/z at z = %s" % mp.nstr(z, 8))
        t = "%s at z = %s" % (tag, mp.nstr(z, 8))
        ok(abs(ell(sym, z)) > SEP, "%s: leading coefficient vanishes" % t)
        rts, mods, groups = modulus_groups(sym, z, t)
        ok(len(rts) == R, "%s: %d roots, expected %d" % (t, len(rts), R))
        for g in groups:
            if len(g) == 1:
                continue
            ok(len(g) == 2, "%s: %d roots of one modulus, expected 2"
               % (t, len(g)))
            u, v = rts[g[0]], rts[g[1]]
            ok(abs(mp.im(u)) > SEP and abs(mp.im(v)) > SEP,
               "%s: an equimodular pair of REAL roots, which "
               "lem:circular-rigidity excludes" % t)
            ok(abs(u - mp.conj(v)) < SEP,
               "%s: an equimodular pair that is not conjugate" % t)
            ok(abs(u - v) > SEP, "%s: the equimodular pair is a double root" % t)
            PAIRS[0] += 1
            N = g[0]                        # roots of strictly smaller modulus
            ok((N % 2 == 1) == want_odd,
               "%s: N = %d has the wrong parity for c = %s"
               % (t, N, mp.nstr(c, 8)))
            ok((N + 1) % 2 == (0 if want_odd else 1),
               "%s: equimodular rank %d has the wrong parity" % (t, N + 1))
        # The same statement in the form the paper prints it.
        for kk in range(1, R):
            gap = mods[kk] - mods[kk - 1]
            if (kk % 2 == 1) == want_odd:
                # odd k outside [0,1], or even k inside (0,1): excluded
                ok(gap > SEP,
                   "%s: rank %d is equimodular, which eq:Sigma-unit excludes"
                   % (t, kk))


def witness(name, xs, ys, k, drop_expected):
    sym = make_rational(name, xs, ys, k)
    a, b = len(sym.Aco) - 1, len(sym.Cco) - 1
    tag = name
    before = PAIRS[0]
    check_degree_and_drop(sym, k, drop_expected, tag)
    check_off_axis(sym, tag)
    check_on_axis(sym, tag)
    found = PAIRS[0] - before
    # Non-vacuity: the parity assertion has to fire somewhere on each witness,
    # or the witness says nothing about eq:Sigma-unit.
    ok(found > 0, "%s: no equimodular pair met, the parity check is vacuous" % tag)
    print("  %-46s a=%d b=%d R=%d k=%d   equimodular pairs met: %d"
          % (name, a, b, max(a, b), k, found))
    return sym


def main():
    print(__doc__)
    print("Rational witnesses:")
    # Q1  a > b: the drop sits at z = 0.
    witness("Q1  x=(1,2,3) y=(1)", [1, 2, 3], [1], 1, 0)
    # Q2  b > a: the Edrei dual of Q1, drop at z = 1.
    witness("Q2  x=(1) y=(1,2,3)", [1], [1, 2, 3], 1, 1)
    # Q3  a = b = R = 3 odd: interior drop at p_* = 1/2, degree falls to k+1.
    witness("Q3  x=(1,2,3) y=(1,2,3)", [1, 2, 3], [1, 2, 3], 1, mp.mpf(1) / 2)
    # Q4  a = b = R = 4 even, k = R-1 = 3: drop at z_0 = -4, degree falls to k.
    witness("Q4  x=(1,2,3,4) y=(1,2,3,5)", [1, 2, 3, 4], [1, 2, 3, 5], 3, -4)
    # Q5  a > b with R odd and k = 3 well below R.
    witness("Q5  x=(1,2,3,4,5) y=(1,2,3,4)", [1, 2, 3, 4, 5], [1, 2, 3, 4], 3, 0)
    # Q6  a = b = R = 4 even with l CONSTANT: no drop parameter at all.
    witness("Q6  x=(1,2,3,4) y=(1,2,3,4)", [1, 2, 3, 4], [1, 2, 3, 4], 3, None)

    print("\nOn every witness: no equimodular pair off the real axis, so "
          "Sigma_j is real for every j;\nand no odd-rank equimodular pair on "
          "R \\ [0,1], so Sigma_k is contained in [0,1] for odd k.")
    print("\nALL PASS -- %d assertions" % CHECKS[0])


if __name__ == "__main__":
    main()
