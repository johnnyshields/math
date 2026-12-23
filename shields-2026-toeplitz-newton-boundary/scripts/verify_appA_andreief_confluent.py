r"""Paper appendix A (Finite Newton-face classification) -- eq:appNF-Jk,
eq:appNF-Jk-Hankel, lem:appNF-Andreief.

Independent route: the k-fold contour integral eq:appNF-Jk on a CONFLUENT face.

verify_appA_effective_rank.py and verify_appA_effective_rank_converse.py both
build on the Hankel form eq:appNF-Jk-Hankel, which reaches eq:appNF-Jk through
Andreief's identity.  If that step failed on a confluent face -- where
eq:appNF-residue-sum is unavailable and lem:appNF-collision only asserts
holomorphy through the discriminant -- every conclusion downstream would inherit
the error.

So evaluate eq:appNF-Jk directly, two ways that share nothing with the Hankel
route:

  (i) iterated residues.  Integrate out z_1, ..., z_k in turn, at each stage
      summing residues at every pole of the partially evaluated integrand.  With
      confluent P the poles are multiple and the Delta(z)^2 factor is what keeps
      the count finite; nothing here uses the subset expansion.

  (ii) numerical quadrature.  Parametrize Gamma as a circle and evaluate the
      k-fold integral by nested mpmath.quad.

Both are compared against det[varpi_{s+t}] on faces that are nowhere square-free,
including one where H shares a factor with P.  Agreement pins Andreief on the
confluent locus and with it the identity underlying the whole converse.
"""

import mpmath as mp
import sympy as sp

FAILURES = []


def check(name, ok, detail=""):
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f"  {detail}" if detail else ""))
    if not ok:
        FAILURES.append(name)


ws = sp.symbols("w0:4")

# (name, nodes, multiplicities, H, r_eff) -- all nowhere square-free
FACES = [
    ("P=(w-1)^2, H=1", [1], [2], lambda v: sp.Integer(1), 2),
    ("P=(w-1)^2(w-2)^2, H=1", [1, 2], [2, 2], lambda v: sp.Integer(1), 4),
    ("P=(w-1)^3(w-2), H=(w-1)", [1, 2], [3, 1], lambda v: v - 1, 3),
    # gcd removes almost everything: r = 3 but r_eff = 1, so k = 2, 3 must give
    # a vanishing CONTOUR integral, not merely a vanishing Hankel determinant
    ("P=(w-1)^2(w-2), H=(w-1)^2", [1, 2], [2, 1], lambda v: (v - 1) ** 2, 1),
]


def build(nodes, mults, Hspec, var):
    P = sp.prod([(var - z) ** m for z, m in zip(nodes, mults)])
    return sp.expand(P), sp.expand(Hspec(var))


def Jk_hankel(nodes, mults, Hspec, k):
    w = ws[0]
    P, H = build(nodes, mults, Hspec, w)
    G = sp.cancel(H / P)
    mom = []
    for s in range(2 * k - 1):
        tot = sum(sp.residue(w ** s * sp.exp(w) * G, w, z) for z in nodes)
        mom.append(sp.simplify(tot))
    return sp.simplify(sp.Matrix(k, k, lambda a, b: mom[a + b]).det())


def Jk_iterated_residues(nodes, mults, Hspec, k):
    """(1/k!) * iterated residues of e^{sum z} Delta^2 prod G(z_a)."""
    zs = ws[:k]
    P0, H0 = build(nodes, mults, Hspec, zs[0])
    integrand = sp.Integer(1)
    for a in range(k):
        P, H = build(nodes, mults, Hspec, zs[a])
        integrand *= sp.exp(zs[a]) * H / P
    for a in range(k):
        for b in range(a + 1, k):
            integrand *= (zs[b] - zs[a]) ** 2
    cur = integrand
    for a in range(k):
        cur = sum(sp.residue(cur, zs[a], z) for z in nodes)
        cur = sp.simplify(sp.expand(cur))
    return sp.simplify(cur / sp.factorial(k))


def Jk_quadrature(nodes, mults, Hspec, k, radius, dps=30):
    """Nested quadrature of eq:appNF-Jk over |z| = radius."""
    mp.mp.dps = dps
    P, H = build(nodes, mults, Hspec, ws[0])
    Pf = sp.lambdify(ws[0], P, "mpmath")
    Hf = sp.lambdify(ws[0], H, "mpmath")

    def integrand(*th):
        zs = [radius * mp.expj(t) for t in th]
        val = mp.mpf(1)
        for z in zs:
            val = val * mp.e ** z * Hf(z) / Pf(z)
        for a in range(k):
            for b in range(a + 1, k):
                val = val * (zs[b] - zs[a]) ** 2
        # dz_a = i z_a dtheta_a, and 1/(2 pi i)^k
        for z in zs:
            val = val * (1j * z)
        return val / (2 * mp.pi * 1j) ** k

    total = mp.quad(lambda *th: integrand(*th),
                    *[[0, 2 * mp.pi]] * k)
    return total / mp.factorial(k)


def main():
    for name, nodes, mults, Hspec, r_eff in FACES:
        print(f"\n{name}   r_eff={r_eff}")
        r = sum(mults)
        for k in range(1, min(r, 3) + 1):
            hk = Jk_hankel(nodes, mults, Hspec, k)
            it = Jk_iterated_residues(nodes, mults, Hspec, k)
            check(f"  k={k}: iterated residues == Hankel of residue moments",
                  sp.simplify(hk - it) == 0,
                  f"hankel={sp.N(hk,12)} iterated={sp.N(it,12)}")
            if k <= 2:
                qd = Jk_quadrature(nodes, mults, Hspec, k, radius=6)
                ref = complex(sp.N(hk, 30))
                err = abs(complex(qd) - ref)
                # absolute-or-relative: when J_k vanishes exactly, a relative
                # test would divide quadrature noise by zero.  The integrand has
                # magnitude of order e^6 |Delta|^2/|P| ~ 10 on |z| = 6, so 1e-15
                # absolute is a genuine test of vanishing.
                tol = 1e-15 * max(abs(ref), 1.0)
                check(f"  k={k}: quadrature on |z|=6 == Hankel",
                      err <= tol,
                      f"quad={complex(qd):.10g} hankel={ref:.10g} "
                      f"err={err:.2e} tol={tol:.2e}")
            if k > r_eff:
                check(f"  k={k}>r_eff: the contour integral itself vanishes",
                      sp.simplify(it) == 0, f"={sp.simplify(it)}")

    print()
    if FAILURES:
        raise AssertionError(f"{len(FAILURES)} FAILED: " + "; ".join(FAILURES[:6]))
    print("ALL CHECKS PASSED")
    print("=> Andreief holds on the confluent locus: eq:appNF-Jk-Hankel is the")
    print("   same number as eq:appNF-Jk there, so the converse argument built")
    print("   on the Hankel form is an argument about the paper's own profile.")


if __name__ == "__main__":
    main()
