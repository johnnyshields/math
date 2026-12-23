r"""Paper appendix B (Mittag-Leffler product identities) -- thm:ML-spectrum,
eq:ML-two-term-zeros, eq:ML-zero-asymptotic.

The index matching in thm:ML-spectrum.  Rouche transfers exactly one zero of
Phi_m(s^m) near each two-term zero eq:ML-two-term-zeros; that the zero so
produced is the j-th one, with no shift, the proof takes from the enumeration
already cited, Popov--Sedletskii, J. Math. Sci. 190 (2013) no. 2:

  (I)  Theorem 2.2.2 and formula (2.2.30), p. 268 -- "Matching of Asymptotics and
       Numeration of Zeros" (Sec. 2.2, p. 259).  (2.2.30) reads
           |z_n| = [ (pi/sin(pi rho)) (n - 1/2 + rho(Re mu - 1) + o(1)) ]^{1/rho},
       with the index offset pinned at 1.

  (II) Theorem 3.1.1 and (3.1.3)-(3.1.4), p. 269, which brackets the n-th zero.

Checked here at rho = 1/m and mu = m, symbolically in sympy and numerically in
mpmath at 50 digits:

  1. (2.2.30) collapses EXACTLY to the paper's eq:ML-two-term-zeros s_n, to all
     orders shown -- n - 1/2 + rho(mu-1) = n + 1/2 - 1/m identically in (n,m).
     This is the bracket identity the proof of thm:ML-spectrum quotes.
  2. the bracket of (3.1.3) has s_n as its exact midpoint, and the true n-th zero
     of Phi_m(s^m) lies inside it -- an independent confirmation through (II).
  3. the Rouche displacement is far below half the bracket length, so either
     route forces the index shift to be zero.
"""

import mpmath as mp
import sympy as sp

mp.mp.dps = 50

FAILURES = []


def check(name, ok, detail=""):
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f"  {detail}" if detail else ""))
    if not ok:
        FAILURES.append(name)


# ---- 1. (2.2.30) at rho = 1/m, mu = m is the paper's two-term zero, exactly.
def check_2_2_30():
    print("(1) PS (2.2.30), p. 268, at rho = 1/m, mu = m")
    n, m = sp.symbols("n m", positive=True)
    rho = 1 / m
    mu = m
    # inner bracket of (2.2.30), before the 1/rho power
    ps_inner = sp.pi / sp.sin(sp.pi * rho) * (n - sp.Rational(1, 2) + rho * (mu - 1))
    # eq:ML-two-term-zeros of the paper, s_n
    paper_s = sp.pi / sp.sin(sp.pi / m) * (n + sp.Rational(1, 2) - 1 / m)
    check("(2.2.30) inner bracket == paper's s_n identically in (n, m)",
          sp.simplify(sp.expand(ps_inner - paper_s)) == 0,
          f"difference = {sp.simplify(ps_inner - paper_s)}")
    # and |z_n| = (that)^{1/rho} = s_n^m, i.e. z_n = -w_{m,n} with w^{1/m} = s_n.
    # sympy will not reduce (X**m)**(1/m) for symbolic m without positivity of X,
    # so state the reduction on a positive symbol and confirm positivity of the
    # bracket separately at each m of interest.
    B = sp.symbols("B", positive=True)
    check("(B**m)**(1/m) = B for B > 0",
          sp.simplify(sp.powsimp((B ** m) ** (1 / m), force=False) - B) == 0)
    bad = [(mv, nv) for mv in range(2, 11) for nv in range(1, 13)
           if ps_inner.subs({m: mv, n: nv}) <= 0]
    check("the (2.2.30) bracket is positive for m=2..10, n=1..12 (so the m-th "
          "root is the real one), hence |z_n|^{1/m} = s_n",
          not bad, f"nonpositive cases = {bad}")


# ---- shared numerics
def Phi_of_s(s, m):
    """Phi_m(s^m) via eq:root-unity-ML (entire, stable for s > 0)."""
    tot = mp.mpc(0)
    for nu in range(m):
        w = mp.e ** (mp.mpc(0, 1) * (2 * nu + 1) * mp.pi / m)
        tot += w * mp.e ** (s * w)
    return (-(mp.gamma(m) / m) * s ** (1 - m) * tot).real


def true_zeros(m, count):
    zs, step, s = [], mp.mpf("0.002"), mp.mpf("0.002")
    prev = Phi_of_s(s, m)
    while len(zs) < count and s < 6000:
        s2 = s + step
        cur = Phi_of_s(s2, m)
        if (prev < 0) != (cur < 0):
            lo, hi, flo = s, s2, prev
            for _ in range(200):
                mid = (lo + hi) / 2
                fm = Phi_of_s(mid, m)
                if (flo < 0) != (fm < 0):
                    hi = mid
                else:
                    lo, flo = mid, fm
                if hi - lo < mp.mpf("1e-40"):
                    break
            zs.append((lo + hi) / 2)
        s, prev = s2, cur
    return zs[:count]


def s_paper(j, m):
    return mp.pi / mp.sin(mp.pi / m) * (mp.mpf(j) + mp.mpf(1) / 2 - mp.mpf(1) / m)


def xi(k, m):
    # (3.1.4) at rho = 1/m, mu = m
    return mp.pi * (mp.mpf(k) + 1 - mp.mpf(1) / m) / mp.sin(mp.pi / m)


# ---- 2 and 3.
def check_bracket():
    print("(2)-(3) PS (3.1.3)-(3.1.4), p. 269: bracket, midpoint, Rouche room")
    for m in (3, 4, 5, 6, 8, 10):
        rho = mp.mpf(1) / m
        check(f"m={m}: PS hypotheses rho in (0,1/2), mu = m <= 2/rho - 1",
              0 < rho < mp.mpf("0.5") and 0 < m <= 2 * m - 1,
              f"2/rho-1 = {2*m-1}")
        # p. 269 also states an EXTENDED range: for 0 < rho <= 1/4, (3.1.3) holds
        # for 0 < mu <= 2/rho.  At m >= 4 that applies too, so the paper's own
        # check mu <= 2/rho - 1 is sufficient but not the widest available.
        if rho <= mp.mpf("0.25"):
            check(f"m={m}: extended clause (rho <= 1/4, mu <= 2/rho) also applies",
                  m <= 2 * m)
        zs = true_zeros(m, 10)
        spacing = mp.pi / mp.sin(mp.pi / m)
        worst_mid, worst_off = mp.mpf(0), mp.mpf(0)
        all_bracketed = len(zs) == 10
        for j, s_true in enumerate(zs, start=1):
            lo, hi = xi(j - 1, m), xi(j, m)
            worst_mid = max(worst_mid, abs((lo + hi) / 2 - s_paper(j, m)))
            worst_off = max(worst_off, abs(s_true - s_paper(j, m)))
            if not lo < s_true < hi:
                all_bracketed = False
                check(f"m={m}, j={j}: true zero inside (xi_{j-1}, xi_{j})", False,
                      f"{mp.nstr(lo,8)} < {mp.nstr(s_true,8)} < {mp.nstr(hi,8)}")
        check(f"m={m}: s_j is the EXACT midpoint of (xi_(j-1), xi_j), j=1..10",
              worst_mid < mp.mpf("1e-35"), f"max|mid - s_j| = {mp.nstr(worst_mid,3)}")
        check(f"m={m}: every true zero lies in its bracket, j=1..10",
              all_bracketed,
              f"{len(zs)} zeros located, bracket length {mp.nstr(spacing,6)}")
        check(f"m={m}: Rouche displacement < half the bracket, so J = 0 is forced",
              worst_off < spacing / 2,
              f"max|z_j - s_j| = {mp.nstr(worst_off,4)}  vs  spacing/2 = "
              f"{mp.nstr(spacing/2,4)}  (ratio {mp.nstr(worst_off/(spacing/2),3)})")


if __name__ == "__main__":
    check_2_2_30()
    print()
    check_bracket()
    print()
    if FAILURES:
        raise AssertionError("FAILED: " + "; ".join(FAILURES))
    print("ALL CHECKS PASSED")
