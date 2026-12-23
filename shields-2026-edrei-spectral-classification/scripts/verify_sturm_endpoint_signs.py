"""Endpoint signs and the strict Sturm array of section `sec:sturm`.

Checks, on concrete Schoenberg--Edrei symbols, the four facts the interlacing
induction of `thm:sturm` consumes:

  (E0)  sgn P_{n,k}(0) = (-1)^{k(n-k)},           `subsec:sturm-interlace`
  (E1)  P_{n,k}(1) = det T_{n,k} > 0,             `subsec:sturm-interlace`
  (P)   p^k || D_{n,k}, deg P_{n,k} = n-k for odd k,
        and D_{n,k}(p) > 0 on (0,1) for even k,   `prop:degree-parity-new`
  (T)   D_{n,k}^2 = D_{n+1,k} D_{n-1,k} + D_{n,k-1} D_{n,k+1},   `eq:Toda-new`

and then the conclusion itself: for odd k the zeros of P_{n,k} are simple, lie
in (0,1), and consecutive degrees strictly interlace (`thm:sturm`).

Everything is exact: the symbols have rational or symbolic-exponential
coefficients, determinants are computed over QQ[p], and root isolation uses
sympy's `real_roots` with exact algebraic numbers.  No floating point enters a
decision.
"""

import sys

import sympy as sp

p = sp.Symbol("p")


def d_exp(gamma, alphas, betas, N):
    """Taylor coefficients d_0..d_N of the Schoenberg--Edrei symbol

        D(t) = exp(gamma t) * prod (1 + alpha_i t) / prod (1 - beta_j t),

    which is `eq:intro-SE`.  All d_n are nonnegative rationals.
    """
    t = sp.Symbol("t")
    expr = sp.exp(gamma * t)
    for a in alphas:
        expr *= 1 + a * t
    for b in betas:
        expr /= 1 - b * t
    ser = sp.series(expr, t, 0, N + 1).removeO()
    poly = sp.Poly(sp.expand(ser), t)
    return [sp.nsimplify(poly.coeff_monomial(t**n)) for n in range(N + 1)]


def c(m, d):
    """`eq:candD`: c_0 = 1, c_m = p d_m for m >= 1, and c_m = 0 for m < 0."""
    if m < 0:
        return sp.Integer(0)
    if m == 0:
        return sp.Integer(1)
    return p * d[m]


def cD(n, k, d):
    """D_{n,k}(p) = det [c_{k+j-i}(p)]_{i,j=0}^{n-1}, `eq:candD`."""
    if n == 0:
        return sp.Integer(1)
    M = sp.Matrix(n, n, lambda i, j: c(k + j - i, d))
    return sp.expand(M.det(method="berkowitz"))


def toeplitz_block_det(n, k, d):
    """det T_{n,k} with T_{n,k} = [d_{k+j-i}]_{i,j=0}^{n-1}, `sec:sturm`."""
    if n == 0:
        return sp.Integer(1)

    def entry(i, j):
        m = k + j - i
        return d[m] if 0 <= m < len(d) else sp.Integer(0)

    return sp.expand(sp.Matrix(n, n, entry).det(method="berkowitz"))


def P_from_D(D, k):
    """P_{n,k} = D_{n,k}/p^k, `eq:Pnk`; also returns the exact order of vanishing."""
    if D == 0:
        return sp.Integer(0), None
    poly = sp.Poly(D, p)
    order = min(mon[0] for mon in poly.monoms() if poly.coeff_monomial(p ** mon[0]) != 0)
    return sp.expand(sp.cancel(D / p**k)), order


def check_symbol(name, d, kmax, nmax, failures):
    print(f"\n=== symbol {name} ===")
    print(f"    d_0..d_5 = {[sp.nsimplify(x) for x in d[:6]]}")

    Dcache = {}

    def D(n, k):
        if (n, k) not in Dcache:
            Dcache[(n, k)] = cD(n, k, d)
        return Dcache[(n, k)]

    # --- (T) the Toda relation `eq:Toda-new`, with D_{0,k} = D_{n,0} = 1. -----
    for k in range(1, kmax + 1):
        for n in range(1, nmax):
            lhs = sp.expand(D(n, k) ** 2)
            rhs = sp.expand(D(n + 1, k) * D(n - 1, k) + D(n, k - 1) * D(n, k + 1))
            ok = sp.simplify(lhs - rhs) == 0
            if not ok:
                failures.append(f"{name}: Toda `eq:Toda-new` failed at (n,k)=({n},{k})")
            print(f"    (T)  Toda n={n} k={k}: {'ok' if ok else 'FAIL'}")

    # --- (P) parity/divisibility, and the endpoint identities (E0), (E1). ----
    for k in range(1, kmax + 1):
        for n in range(k, nmax + 1):
            Dnk = D(n, k)
            Pnk, order = P_from_D(Dnk, k)

            if order != k:
                failures.append(
                    f"{name}: `prop:degree-parity-new` order at p=0 is {order}, "
                    f"expected {k}, at (n,k)=({n},{k})"
                )
                print(f"    (P)  n={n} k={k}: FAIL order {order} != {k}")
                continue

            deg = sp.Poly(Pnk, p).degree() if Pnk != 0 else -1
            P0 = sp.expand(Pnk.subs(p, 0))
            P1 = sp.expand(Pnk.subs(p, 1))
            detT = toeplitz_block_det(n, k, d)

            # (E0) sgn P_{n,k}(0) = (-1)^{k(n-k)}.
            want0 = (-1) ** (k * (n - k))
            got0 = sp.sign(P0)
            e0 = got0 == want0
            if not e0:
                failures.append(
                    f"{name}: endpoint sign (E0) at (n,k)=({n},{k}): "
                    f"sgn P(0) = {got0}, paper says {want0}"
                )

            # (E1) P_{n,k}(1) = det T_{n,k} > 0.
            e1 = sp.simplify(P1 - detT) == 0 and P1 > 0
            if not e1:
                failures.append(
                    f"{name}: endpoint value (E1) at (n,k)=({n},{k}): "
                    f"P(1) = {P1}, det T_{{n,k}} = {detT}"
                )

            if k % 2 == 1:
                pdeg = deg == n - k
                if not pdeg:
                    failures.append(
                        f"{name}: `prop:degree-parity-new` degree at (n,k)=({n},{k}): "
                        f"deg P = {deg}, expected {n - k}"
                    )
                print(
                    f"    (P)  n={n} k={k} odd : ord={order} deg={deg} "
                    f"(E0) {'ok' if e0 else 'FAIL'} sgn={got0} want={want0}  "
                    f"(E1) {'ok' if e1 else 'FAIL'}"
                )
            else:
                # even k: D_{n,k} > 0 on (0,1), tested by having no root there.
                roots = [r for r in sp.real_roots(sp.Poly(Pnk, p)) if 0 < r < 1]
                pos = len(roots) == 0 and Pnk.subs(p, sp.Rational(1, 2)) > 0
                if not pos:
                    failures.append(
                        f"{name}: `prop:degree-parity-new` even-k positivity fails "
                        f"at (n,k)=({n},{k}): interior roots {roots}"
                    )
                print(
                    f"    (P)  n={n} k={k} even: ord={order} deg={deg} "
                    f"positive on (0,1): {'ok' if pos else 'FAIL'}  "
                    f"(E0) {'ok' if e0 else 'FAIL'} sgn={got0} want={want0}  "
                    f"(E1) {'ok' if e1 else 'FAIL'}"
                )

    # --- `thm:sturm`: simple zeros in (0,1) and strict interlacing. ----------
    for k in range(1, kmax + 1, 2):
        prev = None
        for n in range(k, nmax + 1):
            Pnk, _ = P_from_D(D(n, k), k)
            poly = sp.Poly(Pnk, p)
            roots = sp.real_roots(poly)
            simple = len(roots) == len(set(roots))
            inside = all(0 < r < 1 for r in roots)
            full = len(roots) == n - k
            ok = simple and inside and full
            if not ok:
                failures.append(
                    f"{name}: `thm:sturm` root structure at (n,k)=({n},{k}): "
                    f"{len(roots)} real roots, simple={simple}, in (0,1)={inside}"
                )
            srt = sorted(roots)
            inter = True
            if prev is not None and len(prev) == len(srt) - 1:
                # prev = zeros of P_{n-1,k}, srt = zeros of P_{n,k}:
                # srt[0] < prev[0] < srt[1] < ... < prev[-1] < srt[-1].
                for i, y in enumerate(prev):
                    if not (srt[i] < y < srt[i + 1]):
                        inter = False
                if not inter:
                    failures.append(
                        f"{name}: `thm:sturm` strict interlacing fails between "
                        f"n={n - 1} and n={n} at k={k}"
                    )
            print(
                f"    (S)  k={k} n={n}: {len(roots)} roots, simple={simple}, "
                f"in (0,1)={inside}, count={full}, interlaces prev={inter}"
            )
            prev = srt


def main():
    failures = []
    N = 9

    # Nonrational: gamma = 1, no alpha, no beta.  d_n = 1/n!.
    check_symbol("D(t)=exp(t)", d_exp(1, [], [], N), kmax=3, nmax=6, failures=failures)

    # Nonrational two-sided: gamma = 1, one alpha, one beta.
    check_symbol(
        "D(t)=exp(t)(1+2t)/(1-t/3)",
        d_exp(1, [sp.Integer(2)], [sp.Rational(1, 3)], N),
        kmax=3,
        nmax=6,
        failures=failures,
    )

    # Rational, two-sided, a=b=2: strictness holds only up to rank R = 2, so the
    # odd-rank Sturm conclusion is tested at k = 1 only.
    check_symbol(
        "D(t)=(1+t)(1+3t)/((1-t/2)(1-t/5))",
        d_exp(0, [sp.Integer(1), sp.Integer(3)], [sp.Rational(1, 2), sp.Rational(1, 5)], N),
        kmax=1,
        nmax=6,
        failures=failures,
    )

    print()
    if failures:
        print("FAILURES:")
        for f in failures:
            print("  -", f)
        sys.exit(1)
    print("ALL PASS")


if __name__ == "__main__":
    main()
