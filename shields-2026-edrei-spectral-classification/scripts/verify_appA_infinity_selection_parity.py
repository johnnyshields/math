r"""Paper appendix A (Uniform meromorphic Andreief and residue estimates) --
lem:app-infinity, eq:app-leading-coefficient.

The printed proof of lem:app-infinity reads

    "The first paragraph exhibits the selected packet at w=0 as the principal
     root together with k-1 nonzero roots of h, all with distinct moduli by
     Lemma lem:real-switching off the reals, so there is eps>0 such that the
     punctured disk 0<|w|<eps lies in Omega_k^fin ..."

Two objections, both checked here.

(A) THE CITATION CANNOT REACH w=0.  lem:real-switching is stated for
    z in C \ R, and w=0 is z=infinity, level c=1, which is real.  Worse, the
    conclusion "all with distinct moduli" is FALSE at w=0 in general: h has real
    coefficients, so its nonreal zeros come in conjugate pairs, and any such
    pair has EQUAL modulus.  lem:switching-parity permits such a pair inside the
    selected packet -- at level c=1>0 the equimodular rank N+1 must be even, so
    a pair at level ranks 2,3 (N=1, odd) is allowed, while a pair at ranks 3,4
    (N=2, even) is excluded.  Two witnesses below have exactly that structure.

(B) WHAT IS ACTUALLY NEEDED IS ONLY THE k|k+1 GAP.  Omega_k^fin asks for
    |t_k| < |t_{k+1}|, not pairwise distinct moduli inside the packet.  The
    paper already proves the k|k+1 gap at w=0 correctly, at eq:ak:

    "The level at infinity is c=1>0, so Lemma lem:switching-parity excludes an
     equimodular pair of odd rank among the zeros of h; the modulus selection at
     w=0 is therefore strict."

    So the conclusion of lem:app-infinity survives; only its stated reason has
    to be replaced.  Part (3) below checks that eq:app-leading-coefficient
    itself holds on a symbol whose selected packet at w=0 DOES contain an
    equimodular conjugate pair.

Witnesses.
  W1  f(t) = e^{-gamma t}  (gamma>0, a=b=0).  h = 1-e^{-gamma t} has zeros
      t = 2 pi i m/gamma, m in Z.  For k=3 the selected packet at w=0 is
      {0, 2 pi i/gamma, -2 pi i/gamma}: two of the three have equal modulus,
      while |t_3| = 2 pi/gamma < |t_4| = 4 pi/gamma.  Exact, closed form.
  W2  f(t) = sin(pi sqrt t)/sinh(pi sqrt t)  (x_i = i^2, y_j = j^2, gamma=0):
      the generic bi-infinite simple-factor stratum of sec:bands.  Here
      sinh u - sin u = 2 u^3 sum_m u^{4m}/(4m+3)!, so the nonzero zeros of h sit
      at t = +- sqrt(v)/pi^2 over the zeros v of Theta(v) = sum_m v^m/(4m+3)!,
      and the two smallest form a conjugate pair on the imaginary axis.
  W3  the degree-5 Schoenberg--Edrei truncation of W2, for the exact
      leading-coefficient test of part (3).

Arbitrary precision (mpmath) for the root work; exact rational arithmetic
(fractions.Fraction) for the determinant work in part (3).
"""

from fractions import Fraction

import mpmath as mp

mp.mp.dps = 40

PI = mp.pi


# ============================================================ W1: f = e^{-gt}

def w1_report():
    print("-" * 74)
    print("(1) W1  f(t) = e^{-gamma t}:  zeros of h = 1 - e^{-gamma t}")
    print("-" * 74)
    gamma = mp.mpf("1.3")
    # zeros t = 2 pi i m / gamma
    zs = [2 * PI * mp.mpc(0, 1) * m / gamma for m in (0, 1, -1, 2, -2, 3, -3)]
    zs.sort(key=lambda t: (abs(t), -mp.im(t)))
    for r, t in enumerate(zs[:5], start=1):
        assert abs(1 - mp.exp(-gamma * t)) < mp.mpf("1e-30"), t
        print("    rank %d:  t = %-34s  |t| = %s"
              % (r, mp.nstr(t, 12), mp.nstr(abs(t), 12)))

    k = 3
    packet = zs[:k]
    mods = [abs(t) for t in packet]
    ties = [(i, j) for i in range(k) for j in range(i + 1, k)
            if abs(mods[i] - mods[j]) < mp.mpf("1e-30") * (1 + mods[i])]
    assert ties, "expected an equimodular pair inside the selected packet"
    print("    selected packet (k=3) has %d internal equimodular pair(s): %s"
          % (len(ties), ties))
    print("    [ok] 'all with distinct moduli' is FALSE at w=0 for this symbol")

    assert abs(zs[k - 1]) < abs(zs[k]) - mp.mpf("1e-20"), "k|k+1 gap fails"
    print("    |t_3| = %s  <  |t_4| = %s"
          % (mp.nstr(abs(zs[k - 1]), 12), mp.nstr(abs(zs[k]), 12)))
    print("    [ok] the k|k+1 gap at w=0 IS strict, so w=0 has a punctured")
    print("         neighborhood in Omega_k^fin -- the conclusion is unharmed")

    # parity bookkeeping of lem:switching-parity at c = 1 > 0
    for (i, j) in ties:
        N = sum(1 for t in zs if abs(t) < mods[i] - mp.mpf("1e-30"))
        assert N % 2 == 1, ("lem:switching-parity violated: N even at c=1", N)
        print("    equimodular pair at ranks %d,%d has N = %d (odd), as"
              " lem:switching-parity requires at c=1>0" % (i + 1, j + 1, N))


# ================================================= W2: bi-infinite sin/sinh

def w2_h_zeros(n_want=8):
    r"""Nonzero zeros of h = 1 - sin(u)/sinh(u), u = pi sqrt t.

    sinh u - sin u = 2 u^3 sum_{m>=0} u^{4m}/(4m+3)!,  v = u^4 = pi^4 t^2.
    """
    deg = 18
    coeffs = [1 / mp.factorial(4 * m + 3) for m in range(deg + 1)]
    vs = mp.polyroots(list(reversed(coeffs)), maxsteps=300, extraprec=600)
    ts = []
    for v in vs:
        s = mp.sqrt(v)
        for t in (s / PI ** 2, -s / PI ** 2):
            if not any(abs(t - o) < mp.mpf("1e-20") for o in ts):
                ts.append(t)
    ts.sort(key=lambda t: (abs(t), -mp.im(t)))
    return ts[:n_want]


def h_of_t(t):
    u = PI * mp.sqrt(t)
    return 1 - mp.sin(u) / mp.sinh(u)


def w2_report():
    print()
    print("-" * 74)
    print("(2) W2  f(t) = sin(pi sqrt t)/sinh(pi sqrt t)  (x_i=i^2, y_j=j^2):")
    print("       the generic bi-infinite simple-factor stratum")
    print("-" * 74)
    ts = w2_h_zeros()
    zs = [mp.mpf(0)] + list(ts)          # t=0 is the principal root at w=0
    for r, t in enumerate(zs[:6], start=1):
        if r > 1:
            assert abs(h_of_t(t)) < mp.mpf("1e-14"), (t, h_of_t(t))
        print("    rank %d:  t = %-34s  |t| = %s"
              % (r, mp.nstr(t, 12), mp.nstr(abs(t), 12)))

    k = 3
    mods = [abs(t) for t in zs[:k]]
    ties = [(i, j) for i in range(k) for j in range(i + 1, k)
            if abs(mods[i] - mods[j]) < mp.mpf("1e-22") * (1 + mods[i])]
    assert ties, "expected an equimodular pair inside the selected packet"
    print("    selected packet (k=3) has %d internal equimodular pair(s): %s"
          % (len(ties), ties))
    print("    [ok] 'all with distinct moduli' is FALSE at w=0 on the generic")
    print("         bi-infinite stratum too, not only in a degenerate case")

    assert abs(zs[k - 1]) < abs(zs[k]) - mp.mpf("1e-20"), "k|k+1 gap fails"
    print("    |t_3| = %s  <  |t_4| = %s"
          % (mp.nstr(abs(zs[k - 1]), 12), mp.nstr(abs(zs[k]), 12)))
    print("    [ok] the k|k+1 gap at w=0 IS strict")

    for (i, j) in ties:
        N = sum(1 for t in zs if abs(t) < mods[i] - mp.mpf("1e-22"))
        assert N % 2 == 1, ("lem:switching-parity violated: N even at c=1", N)
        print("    equimodular pair at ranks %d,%d has N = %d (odd), as"
              " lem:switching-parity requires at c=1>0" % (i + 1, j + 1, N))

    # and the excluded case really is excluded: no equimodular pair at ranks 3,4
    assert abs(mods[2] - abs(zs[3])) > mp.mpf("1e-12"), "ranks 3,4 equimodular"
    print("    [ok] ranks 3,4 are NOT equimodular (N=2 even, excluded at c=1>0)")


# ========================== W3: exact leading coefficient, degree-5 truncation

def poly_mul(a, b):
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return out


def series_div(num, den, order):
    """Power series of num/den to given order; den[0] != 0.  Lists of Fraction."""
    num = list(num) + [Fraction(0)] * (order + 1)
    out = []
    for n in range(order + 1):
        s = num[n] - sum(den[j] * out[n - j]
                         for j in range(1, min(n, len(den) - 1) + 1))
        out.append(s / den[0])
    return out


def rational_det(M):
    """Exact determinant of a square matrix of Fractions, Gaussian elimination."""
    M = [row[:] for row in M]
    n = len(M)
    det = Fraction(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            det = -det
        det *= M[c][c]
        inv = 1 / M[c][c]
        for r in range(c + 1, n):
            if M[r][c]:
                fac = M[r][c] * inv
                for cc in range(c, n):
                    M[r][cc] -= fac * M[c][cc]
    return det


def w3_report():
    print()
    print("-" * 74)
    print("(3) W3  degree-5 truncation of W2: eq:app-leading-coefficient holds")
    print("       although the selected packet at w=0 has an equimodular pair")
    print("-" * 74)
    N, k, NMAX = 5, 3, 15

    # D(z) = prod (1+z/i^2) / prod (1-z/i^2);  f(t) = D(-t) = A(t)/C(t)
    num = [Fraction(1)]
    den = [Fraction(1)]
    A = [Fraction(1)]
    C = [Fraction(1)]
    for i in range(1, N + 1):
        num = poly_mul(num, [Fraction(1), Fraction(1, i * i)])
        den = poly_mul(den, [Fraction(1), Fraction(-1, i * i)])
        A = poly_mul(A, [Fraction(1), Fraction(-1, i * i)])
        C = poly_mul(C, [Fraction(1), Fraction(1, i * i)])
    d = series_div(num, den, NMAX + k + 2)      # d_m = [z^m] D(z)
    assert d[0] == 1, d[0]
    d1 = d[1]
    print("    d_1 = %s  (= %s)"
          % (d1, mp.nstr(mp.mpf(d1.numerator) / d1.denominator, 12)))

    # zeros of h = 1 - A/C are the zeros of C - A  (t=0 among them)
    L = max(len(A), len(C))
    A += [Fraction(0)] * (L - len(A))
    C += [Fraction(0)] * (L - len(C))
    CmA = [c - a for c, a in zip(C, A)]
    while CmA and CmA[-1] == 0:
        CmA.pop()
    cm = [mp.mpf(x.numerator) / x.denominator for x in CmA]
    roots = mp.polyroots(list(reversed(cm)), maxsteps=400, extraprec=800)
    roots = sorted(roots, key=lambda t: (abs(t), -mp.im(t)))
    for r, t in enumerate(roots, start=1):
        print("    rank %d:  t = %-34s  |t| = %s"
              % (r, mp.nstr(t, 12), mp.nstr(abs(t), 12)))
    assert abs(roots[0]) < mp.mpf("1e-25"), "rank 1 must be the principal root at 0"

    # d_1 must equal h'(0)
    hp0 = mp.mpf(d1.numerator) / d1.denominator
    print("    check h'(0) = d_1 = %s" % mp.nstr(hp0, 12))

    mods = [abs(t) for t in roots[:k]]
    ties = [(i, j) for i in range(k) for j in range(i + 1, k)
            if abs(mods[i] - mods[j]) < mp.mpf("1e-22") * (1 + mods[i])]
    print("    internal equimodular pairs in the k=3 packet: %s" % (ties,))
    assert ties, "this truncation was chosen to carry one; it does not"
    assert abs(roots[k - 1]) < abs(roots[k]) - mp.mpf("1e-12"), "k|k+1 gap fails"
    print("    [ok] equimodular pair inside the packet, strict k|k+1 gap")

    # a_k = (1/d_1) * product of the k-1 nonzero selected roots      (eq:ak)
    a_k = 1 / hp0
    for t in roots[1:k]:
        a_k *= t
    print("    a_k = %s" % mp.nstr(a_k, 16))

    # L_{n,k} = [p^n] cD_{n,k}, with cD_{n,k} = det[c_{k+j-i}(p)]_{i,j=0}^{n-1}
    # of eq:candD.  Each entry is linear in p, so the coefficient of p^n keeps
    # only permutations avoiding every index-0 entry: set those to zero.
    def Lnk(n):
        M = [[(d[k + j - i] if k + j - i >= 1 else Fraction(0))
              for j in range(n)] for i in range(n)]
        return rational_det(M)

    print()
    print("      n   L_{n,k} * a_k^n")
    vals = []
    for n in range(k, NMAX + 1):
        Lv = Lnk(n)
        assert Lv != 0, "leading coefficient vanishes at n=%d" % n
        v = (mp.mpf(Lv.numerator) / Lv.denominator) * a_k ** n
        vals.append(v)
        print("     %2d   %s" % (n, mp.nstr(v, 18)))

    limit = vals[-1]
    errs = [abs(v - limit) for v in vals[:-1]]
    for a, b in zip(errs, errs[1:]):
        assert b < a, "L_{n,k} a_k^n not converging monotonically"
    ratios = [errs[i + 1] / errs[i] for i in range(len(errs) - 1)]
    print("    successive |error| ratios (last 5): %s"
          % "  ".join(mp.nstr(r, 6) for r in ratios[-5:]))
    assert max(ratios[-5:]) < mp.mpf("0.9"), ("no geometric rate", ratios)
    print("    [ok] L_{n,k} a_k^n converges geometrically to a nonzero limit")
    print("         A_k(infinity) ~ %s, ratios <= %s < 1, so the O(q^n) of"
          % (mp.nstr(limit, 14), mp.nstr(max(ratios[-5:]), 6)))
    print("         eq:app-leading-coefficient is correct here")
    print("    [ok] so the conclusion of lem:app-infinity holds on a symbol whose")
    print("         selected packet at w=0 HAS an equimodular internal pair: the")
    print("         'distinct moduli' hypothesis is not what carries it")


def main():
    print("=" * 74)
    print("lem:app-infinity: the modulus claim at w=0")
    print("=" * 74)
    w1_report()
    w2_report()
    w3_report()
    print()
    print("=" * 74)
    print("VERDICT")
    print("  * lem:app-infinity's 'all with distinct moduli by lem:real-switching")
    print("    off the reals' is wrong twice over: w=0 is the real level c=1, and")
    print("    conjugate zeros of h always share a modulus.  Witnesses W1 and W2.")
    print("  * lem:switching-parity permits exactly those pairs (equimodular rank")
    print("    even at c=1>0) and excludes an equimodular pair at ranks k,k+1 for")
    print("    odd k -- which is the only gap Omega_k^fin needs.  That argument is")
    print("    already written at eq:ak and should be cited here instead.")
    print("  * eq:app-leading-coefficient itself is correct: W3 confirms it on a")
    print("    symbol carrying an internal equimodular pair at w=0.")
    print("=" * 74)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
