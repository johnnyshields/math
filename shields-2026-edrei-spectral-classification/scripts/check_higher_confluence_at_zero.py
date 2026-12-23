r"""Appendix A -- that lem:app-higher-confluence-amplitude's hypothesis \(z_0\ne0\) is
NECESSARY, so prop:app-L1's "at each \(z\in\{0,1\}\)" cannot be repaired by widening it.

The lemma concludes

    cD_{n,k}(z_0) = A_k(z_0) R_k(z_0)^{-n} (1 + O(q^n)),   A_k(z_0) finite and NONZERO.

prop:app-L1's proof locates the higher confluences "at a repeated extremal factor and
hence at a structural endpoint \(z\in\{0,1\}\); such parameters are isolated, and at each
Lemma~\ref{lem:app-higher-confluence-amplitude} gives ... a finite nonzero confluent
amplitude".  This script shows the two endpoints are not interchangeable: \(z=1\) is fine
and \(z=0\) is not, for two independent reasons.

  (1) LEFT SIDE.  \(\mathcal D_{n,k}(0)=0\) for every \(k\ge1\): at \(p=0\) the pencil
      matrix is the nilpotent shift \(S_n^k\).  The right side is finite and nonzero, so
      the identity cannot hold at \(z_0=0\) whatever the amplitude is.

  (2) RIGHT SIDE.  The closed amplitude eq:Asubset-closed carries \(\prod_\nu C(\zeta_\nu)\).
      As \(z\to0\) the level roots \(\zeta_\nu\) converge to the zeros of \(C\), so that
      product tends to \(0\) and \(A_k(z)\to0\).  The amplitude is not merely unproved at
      the origin; it vanishes there.

  (3) At \(z=1\) both objections disappear: \(H_1=A\), whose zeros are the positive
      \(x_i=\alpha_i^{-1}\), while \(C\) vanishes only at the negative \(-y_j\).  So
      \(C(\zeta_\nu)\ne0\), and \(\mathcal D_{n,k}(1)=\Delta_{n,k}>0\) on a surviving rank.

The consequence for the manuscript: the hypothesis is correct as printed and the defect is
in the application.  The substitute at \(z=0\) is the Rouche argument already given in
thm:riesz's proof, which needs no simplicity of the extremal factors.

Exact rational arithmetic for (1) and (3); mpmath at 40 digits for the limit in (2).
"""
from fractions import Fraction

import mpmath as mp

mp.mp.dps = 40


def det_frac(mat):
    m = [row[:] for row in mat]
    N = len(m)
    out = Fraction(1)
    for c in range(N):
        piv = next((r for r in range(c, N) if m[r][c] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != c:
            m[c], m[piv] = m[piv], m[c]
            out = -out
        out *= m[c][c]
        inv = 1 / m[c][c]
        m[c] = [x * inv for x in m[c]]
        for r in range(c + 1, N):
            if m[r][c] != 0:
                f = m[r][c]
                m[r] = [x - f * y for x, y in zip(m[r], m[c])]
    return out


def moments(alpha, beta, gamma, upto):
    """d_j for D(z) = e^{gamma z} prod (1 + alpha_i z) / prod (1 - beta_j z)."""
    d = [Fraction(0)] * (upto + 1)
    term = Fraction(1)
    for j in range(upto + 1):
        d[j] = term
        term = term * gamma / (j + 1)
    for a in alpha:
        d = [d[j] + (a * d[j - 1] if j else 0) for j in range(upto + 1)]
    for b in beta:
        out, acc = [Fraction(0)] * (upto + 1), Fraction(0)
        for j in range(upto + 1):
            acc = d[j] + b * acc
            out[j] = acc
        d = out
    return d


def cD(d, n, k, p):
    """cD_{n,k}(p) = det[c_{k+j-i}(p)], c_0 = 1, c_m = p d_m (m >= 1), c_m = 0 (m < 0)."""
    def e(i, j):
        idx = k + j - i
        if idx < 0 or idx >= len(d):
            return Fraction(0)
        return Fraction(1) if idx == 0 else p * d[idx]
    return det_frac([[e(i, j) for j in range(n)] for i in range(n)])


# A repeated denominator parameter, so C has a double root and z=0 carries an m=2
# internal confluence.  beta = {1/4, 1/4, 1/9}; alpha = {1/2, 1/5}.
ALPHA = [Fraction(1, 2), Fraction(1, 5)]
BETA = [Fraction(1, 4), Fraction(1, 4), Fraction(1, 9)]
GAMMA = Fraction(1, 3)                 # gamma > 0 makes D NONRATIONAL, as prop:app-L1 needs
d = moments(ALPHA, BETA, GAMMA, 40)

print("symbol: gamma=1/3, alpha={1/2,1/5}, beta={1/4,1/4,1/9}.")
print("gamma > 0 makes D nonrational, which is prop:app-L1's hypothesis, and every rank")
print("survives at every degree.  C has a DOUBLE root at t=-4, so z=0 carries an internal")
print("confluence of order m=2 with both copies selected -- prop:app-L1 admits this, having")
print("no distinctness hypothesis on the beta_j.")

print("\n(1) the left side vanishes at z=0 for every k >= 1")
for n in range(1, 8):
    for k in range(1, n + 1):
        v = cD(d, n, k, Fraction(0))
        assert v == 0, (n, k, v)
print("    cD_{n,k}(0) = 0 exactly, for every 1 <= k <= n <= 7")
print("    (at p=0 the pencil matrix is the nilpotent shift S_n^k)")

print("\n(2) the closed amplitude carries prod C(zeta_nu), and the level roots run into")
print("    the zeros of C as z -> 0, so that product -> 0")
A = lambda t: (1 - mp.mpf(1) / 2 * t) * (1 - mp.mpf(1) / 5 * t)
C = lambda t: (1 + mp.mpf(1) / 4 * t) ** 2 * (1 + mp.mpf(1) / 9 * t)
zs = [mp.mpf(10) ** (-e) for e in range(3, 9)]
vals = []
for z in zs:
    # H_z = (1-z) C + z A ; take its roots, order by modulus, keep the k = 3 smallest
    coeffs = [(1 - z) * c for c in mp.taylor(C, 0, 3)]
    for i, c in enumerate(mp.taylor(A, 0, 2)):
        coeffs[i] += z * c
    roots = mp.polyroots(list(reversed(coeffs)), maxsteps=400, extraprec=400)
    roots = sorted(roots, key=lambda r: abs(r))[:3]
    prod = mp.mpf(1)
    for r in roots:
        prod *= C(r)
    vals.append(abs(prod))
    print("    z = %-9s |prod C(zeta_nu)| = %s" % (mp.nstr(z, 3), mp.nstr(abs(prod), 8)))
assert all(vals[i] > vals[i + 1] for i in range(len(vals) - 1)), "must decrease"
assert vals[-1] < mp.mpf("1e-20"), vals[-1]
slopes = [(mp.log(vals[i + 1]) - mp.log(vals[i])) / (mp.log(zs[i + 1]) - mp.log(zs[i]))
          for i in range(len(zs) - 1)]
print("    log-log slopes: %s" % ", ".join(mp.nstr(s, 5) for s in slopes))
assert abs(slopes[-1] - 3) < mp.mpf("0.05"), slopes[-1]
print("    slope -> 3, i.e. the product is Theta(z^3): two roots run into the DOUBLE")
print("    zero of C contributing z each, one into the simple zero contributing z.")
print("    So A_k(0) = 0, not 'finite and nonzero' as the lemma concludes.")

print("\n(3) at z=1 neither objection applies")
print("    C vanishes only at the negative -y_j, while the zeros of H_1 = A are the")
print("    positive x_i, so C(zeta_nu) != 0:")
for x in [mp.mpf(2), mp.mpf(5)]:                       # x_i = 1/alpha_i
    assert abs(C(x)) > 0, x
    print("      C(%s) = %s != 0" % (mp.nstr(x, 3), mp.nstr(C(x), 8)))
for n, k in [(3, 1), (5, 1), (5, 3), (6, 3), (7, 5)]:
    Delta = det_frac([[Fraction(0) if k + j - i < 0 or k + j - i >= len(d)
                       else d[k + j - i] for j in range(n)] for i in range(n)])
    one = cD(d, n, k, Fraction(1))
    assert one == Delta and Delta > 0, (n, k, one, Delta)
print("    and cD_{n,k}(1) = Delta_{n,k} > 0 at (n,k) = (3,1), (5,1), (5,3), (6,3), (7,5)")
print("    -- every rank surviving because gamma > 0.  Contrast cD_{n,k}(0) = 0 in (1).")

print("\nCONCLUSION.  z_0 != 0 is necessary, not an oversight.  The lemma is right and")
print("prop:app-L1's 'at each z in {0,1}' is wrong; z=0 needs the Rouche argument of")
print("thm:riesz's proof, which needs no simplicity of the extremal factors.")

print("\nALL PASS")
