r"""Paper appendix A (Uniform meromorphic Andréief and residue estimates) -- app:uniform-asymptotics.

Corrected confluent block in lem:app-higher-confluence-amplitude.

The published proof factored the cross Vandermonde
    prod_{zeta_nu != tau} (tau - zeta_nu)^{2m}
OUT of the m-fold confluent block.  That is not exact: Res_{t=tau} of order m
differentiates every factor depending on its own variable, the cross factors
(t_a - zeta_nu)^2 included, so they cannot be evaluated at tau and removed.
The repair absorbs them into the local weight,

    phitilde(t) = phi(t) * prod_{zeta_nu != tau} (t - zeta_nu)^2 ,

and reruns the Heine / finite-difference computation with phitilde in place of
phi.  This script checks the resulting closed form against the determinant
computed directly from the coefficient sequence.

Scope: the lemma's content is a residue identity about C/H_z near an m-fold
zero, so it is tested on rational kernels C/H with deg H = k.  That choice is
what makes the test EXACT rather than asymptotic: with deg H = k there is only
one k-subset, so the all-residue term IS the whole determinant and there is no
O(q^n) remainder to fit.

Assembly being verified, for a packet of m confluent copies of tau and k-m
simple selected roots zeta_nu:

  D_{n,k} = (-1)^{k(k+1)/2}
            * det[ nu_{i+j} ]_{i,j=0}^{m-1}
            * prod_{simple} zeta^{-n-k} C(zeta)/H'(zeta)
            * Delta(zeta_simple)^2 ,
  nu_r    = Res_{t=tau} t^{r-n-k} phitilde(t) / (t-tau)^m ,

with the block evaluating to (-1)^{m(m-1)/2} phitilde(tau)^m tau^{-m(n+k)}.
Exact rational arithmetic throughout.
"""
import sympy as sp
import itertools

t = sp.Symbol('t')


def coeffs(C, H, N):
    """c_0..c_N of C/H as exact rationals."""
    F = sp.together(C / H)
    ser = sp.series(F, t, 0, N + 1).removeO()
    P = sp.Poly(sp.expand(ser), t)
    return [sp.nsimplify(P.coeff_monomial(t ** i)) for i in range(N + 1)]


def Dnk_direct(C, H, n, k):
    c = coeffs(C, H, n + k + 2)
    M = sp.Matrix(k, k, lambda i, j: c[n - (i + 1) + (j + 1)])
    return sp.nsimplify(sp.expand(M.det()))


def block_and_total(C, H, tau, simples, m, n, k):
    """Closed form via the corrected phitilde route."""
    # H = (t-tau)^m * g,  phi = C/g,  phitilde = phi * prod (t-zeta)^2
    g = sp.simplify(sp.expand(H) / (t - tau) ** m)
    phi = sp.simplify(C / g)
    phitilde = sp.simplify(phi * sp.prod([(t - z) ** 2 for z in simples]))

    # nu_r = Res_{t=tau} t^{r-n-k} phitilde(t) / (t-tau)^m
    def nu(r):
        expr = t ** (r - n - k) * phitilde
        d = sp.diff(expr, t, m - 1)
        return sp.nsimplify(sp.simplify(d.subs(t, tau)) / sp.factorial(m - 1))

    blk = sp.nsimplify(sp.expand(
        sp.Matrix(m, m, lambda i, j: nu(i + j)).det()))

    # closed form for the block
    blk_cf = sp.nsimplify((-1) ** (m * (m - 1) // 2)
                          * sp.simplify(phitilde.subs(t, tau)) ** m
                          * tau ** (-m * (n + k)))

    # simple-root factors and their own Vandermonde
    Hp = sp.diff(H, t)
    simple_fac = sp.nsimplify(sp.prod(
        [z ** (-n - k) * C.subs(t, z) / Hp.subs(t, z) for z in simples]))
    vdm = sp.nsimplify(sp.prod([(b - a) ** 2 for a, b in
                                itertools.combinations(simples, 2)])) \
        if len(simples) > 1 else sp.Integer(1)

    total = sp.nsimplify((-1) ** (k * (k + 1) // 2) * blk * simple_fac * vdm)
    return blk, blk_cf, total


CASES = [
    # (label, m, k, tau, simple roots, C)
    # k=2 and k=3 give (-1)^{k(k+1)/2} = -1 and +1 respectively, so the
    # prefactor sign of the corrected eq:app-A-H is discriminated; a
    # nonconstant C makes A_k != 1 so the amplitude is not degenerate.
    ("m=2, k=2, no simple root", 2, 2, sp.Integer(2), [], sp.Integer(1)),
    ("m=2, k=3, one simple root", 2, 3, sp.Integer(2), [sp.Integer(5)],
     sp.Integer(1)),
    ("m=2, k=3, one simple root, C = 1 + t/3", 2, 3, sp.Integer(2),
     [sp.Integer(5)], 1 + t / 3),
    ("m=3, k=4, one simple root", 3, 4, sp.Integer(2), [sp.Integer(5)],
     sp.Integer(1)),
    ("m=3, k=3, no simple root", 3, 3, sp.Integer(2), [], sp.Integer(1)),
    ("m=3, k=3, no simple root, C = 1 + t/3", 3, 3, sp.Integer(2), [],
     1 + t / 3),
    ("m=2, k=4, two simple roots", 2, 4, sp.Integer(3),
     [sp.Integer(5), sp.Integer(7)], sp.Integer(1)),
]

nondegenerate = 0
for label, m, k, tau, simples, C in CASES:
    print("=" * 70)
    print(label)
    H = sp.expand((1 - t / tau) ** m * sp.prod([(1 - t / z) for z in simples]))
    assert sp.simplify(H.subs(t, 0) - 1) == 0, "H(0) must be 1"
    assert sp.Poly(H, t).degree() == k, "deg H must equal k"

    Rk = sp.nsimplify(tau ** m * sp.prod(simples))
    amps = []
    for n in range(k + 1, k + 6):
        direct = Dnk_direct(C, H, n, k)
        blk, blk_cf, total = block_and_total(C, H, tau, simples, m, n, k)
        assert sp.simplify(blk - blk_cf) == 0, \
            f"{label}: block closed form fails at n={n}"
        assert sp.simplify(direct - total) == 0, \
            f"{label}: assembled total != direct determinant at n={n}"
        amps.append(sp.nsimplify(direct * Rk ** n))
        print(f"   n={n}: D_n,k = {direct}   "
              f"D_n,k * R_k^n = {amps[-1]}   [block cf OK, total OK]")
    assert len(set(map(sp.srepr, amps))) == 1, \
        f"{label}: D_{{n,k}} R_k^n is not constant in n"
    assert amps[0] != 0
    if sp.Abs(amps[0]) != 1:
        nondegenerate += 1
    print(f"   => A_k = {amps[0]}, constant in n and nonzero:"
          f" the confluence contributes NO power of n."
          f"   [(-1)^(k(k+1)/2) = {(-1)**(k*(k+1)//2)}]")

assert nondegenerate >= 2, \
    "every case had |A_k| = 1; the amplitude was not exercised"
print("=" * 70)
print(f"{nondegenerate} of {len(CASES)} cases have |A_k| != 1.")
print("VERIFIED, m = 2 and m = 3:")
print("  * the block equals (-1)^{m(m-1)/2} phitilde(tau)^m tau^{-m(n+k)}")
print("    with the cross Vandermonde absorbed into phitilde;")
print("  * the assembled total reproduces det[c_{n-i+j}] exactly, including")
print("    the (-1)^{k(k+1)/2} prefactor of the corrected eq:app-A-H;")
print("  * D_{n,k} R_k^n is independent of n, so no power of n appears.")
