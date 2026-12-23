r"""Paper section 9 (Generic bi-infinite bands and two sinc edges) -- sec:bands.

Decisive test of the candidate closed form for the edge shift beta_{k,+}.

Claim under test.  Let tau = tau_{k,+} be the positive rank-k critical point,
p_* = 1/(1-f(tau)), and let t_1,...,t_{k-1} be the k-1 modulus-smallest zeros
of H_{p_*} (the inner selected cluster).  Then

    beta_{k,+} = k + tau f'''(tau)/(3 f''(tau))
                   - 2 tau sum_{nu=1}^{k-1} 1/(tau - t_nu),

and  p_* - rho_{n,j}^{(k)} = C_{k,+} j^2/(n+beta_{k,+})^2 + O(n^{-4})
with C_{k,+} = (pi^2/2) p_*^2 f''(tau) tau^2.

Test: rational symbols (H_p a polynomial, so B_n obeys an exact finite
recurrence).  Compute D_{n,k} = det[B_{n-i+j}] directly from that recurrence
-- independent of any residue formula -- locate its largest zero to high
precision, and read off
    beta_emp(n) = j*sqrt(C/(p_* - rho)) - n   ->   beta + O(1/n).
Richardson-extrapolate in 1/n and compare with the closed form.
"""
import mpmath as mp

mp.mp.dps = 80


def make_symbol(alphas, betas):
    """f = A/C with A = prod(1-a t), C = prod(1+b t); returns callables."""
    A = lambda tt: mp.fprod([1 - a * tt for a in alphas])
    C = lambda tt: mp.fprod([1 + b * tt for b in betas])
    f = lambda tt: A(tt) / C(tt)
    return A, C, f


def poly_from_roots_expand(coeffs_a, coeffs_b, pv):
    """Coefficient lists of A, C and of H_p = (1-p)C + p A."""
    def expand(rs, sign):
        c = [mp.mpf(1)]
        for r in rs:
            nc = [mp.mpf(0)] * (len(c) + 1)
            for i in range(len(c)):
                nc[i] += c[i]
                nc[i + 1] += (sign * r) * c[i]
            c = nc
        return c
    ca = expand(coeffs_a, -1)
    cc = expand(coeffs_b, +1)
    d = max(len(ca), len(cc))
    ca += [mp.mpf(0)] * (d - len(ca))
    cc += [mp.mpf(0)] * (d - len(cc))
    ch = [(1 - pv) * cc[i] + pv * ca[i] for i in range(d)]
    return ca, cc, ch


def Bseq(ca, cc, ch, N):
    """B_n from C(t) = H_p(t) * sum B_n t^n, exact finite recurrence."""
    B = []
    for n in range(N + 1):
        s = cc[n] if n < len(cc) else mp.mpf(0)
        for i in range(1, min(n, len(ch) - 1) + 1):
            s -= ch[i] * B[n - i]
        B.append(s / ch[0])
    return B


def Dnk(alphas, betas, k, n, pv):
    """det[B_{n-i+j}] from the exact finite recurrence.

    The k x k determinant is smaller than its entries by a factor
    (|t_1...t_k| / |t_1|^k)^n, so the working precision must grow linearly
    in n*k or the leading digits are entirely cancellation noise.
    """
    ca, cc, ch = poly_from_roots_expand(alphas, betas, pv)
    B = Bseq(ca, cc, ch, n + k + 2)
    M = mp.matrix(k, k)
    for i in range(k):
        for j in range(k):
            M[i, j] = B[n - (i + 1) + (j + 1)]
    return mp.det(M)


def with_prec(dps, fn, *a, **kw):
    old = mp.mp.dps
    mp.mp.dps = dps
    try:
        return fn(*a, **kw)
    finally:
        mp.mp.dps = old


def critical_point(f, lo, hi):
    """bisect f' on [lo,hi]; robust where secant stalls."""
    df = lambda tt: mp.diff(f, tt)
    a, b = mp.mpf(lo), mp.mpf(hi)
    fa, fb = df(a), df(b)
    assert mp.sign(fa) != mp.sign(fb), \
        f"f' does not change sign on [{lo},{hi}]: {mp.nstr(fa,8)}, {mp.nstr(fb,8)}"
    for _ in range(260):
        m = (a + b) / 2
        fm = df(m)
        if mp.sign(fm) == mp.sign(fa):
            a, fa = m, fm
        else:
            b = m
        if abs(b - a) < mp.mpf('1e-60'):
            break
    return (a + b) / 2


def inner_roots(alphas, betas, pstar, k):
    """the k-1 modulus-smallest zeros of H_{p_*}."""
    ca, cc, ch = poly_from_roots_expand(alphas, betas, pstar)
    rs = mp.polyroots(list(reversed(ch)), maxsteps=400, extraprec=400)
    rs = sorted(rs, key=lambda r: abs(r))
    return rs[:k - 1], rs


def run(alphas, betas, k, lo, hi, ns, label):
    print("-" * 72)
    print(f"{label}:  alphas={alphas} betas={betas}  k={k}")
    A, C, f = make_symbol(alphas, betas)
    tau = critical_point(f, lo, hi)
    f2 = mp.diff(f, tau, 2)
    f3 = mp.diff(f, tau, 3)
    pstar = 1 / (1 - f(tau))
    Cc = mp.pi ** 2 / 2 * pstar ** 2 * f2 * tau ** 2
    print(f"  tau      = {mp.nstr(tau, 20)}")
    print(f"  f''(tau) = {mp.nstr(f2, 12)}   f'''(tau) = {mp.nstr(f3, 12)}")
    print(f"  p_*      = {mp.nstr(pstar, 20)}      C_(k,+) = {mp.nstr(Cc, 20)}")
    assert f2 > 0, "f''(tau) must be positive for C_{k,+} > 0"

    inner, allr = inner_roots(alphas, betas, pstar, k)
    print(f"  all |roots| at p_*: {[mp.nstr(abs(r), 10) for r in allr]}")
    print(f"  inner cluster (k-1={k-1}): {[mp.nstr(r, 12) for r in inner]}")
    # the collision must sit at modulus ranks k, k+1
    assert abs(abs(allr[k - 1]) - abs(tau)) < mp.mpf('1e-30') * abs(tau), \
        "rank-k root is not the critical point"

    beta_cf = k + tau * f3 / (3 * f2) - 2 * tau * mp.fsum([1 / (tau - tv) for tv in inner])
    print(f"  CLOSED FORM beta = {mp.nstr(beta_cf, 20)}")

    emp = []
    for n in ns:
        # working precision must beat the (|t_1..t_k|/|t_1|^k)^n cancellation
        r1 = abs(allr[0])
        rk = mp.fprod([abs(r) for r in allr[:k]])
        dps = int(80 + 1.3 * n * abs(mp.log10(rk / r1 ** k)))
        D = lambda q: with_prec(dps, Dnk, alphas, betas, k, n, q)
        # scan down from p_* for the first sign change of D_{n,k}
        step = Cc / (8 * n ** 2)
        p0 = pstar - step / 100
        v0 = D(p0)
        rho = None
        for i in range(1, 4000):
            p1 = pstar - step * i
            v1 = D(p1)
            if mp.sign(v1) != mp.sign(v0):
                # plain bisection on interval width (the residual value is
                # O(|R|^{-n}) in magnitude, so a value-based tolerance is
                # meaningless here)
                lo_, hi_, flo = p1, p0, v1
                for _ in range(220):
                    mid = (lo_ + hi_) / 2
                    vm = D(mid)
                    if mp.sign(vm) == mp.sign(flo):
                        lo_, flo = mid, vm
                    else:
                        hi_ = mid
                    if abs(hi_ - lo_) < mp.mpf('1e-55'):
                        break
                rho = (lo_ + hi_) / 2
                break
            p0, v0 = p1, v1
        assert rho is not None, f"no zero found for n={n}"
        # the top zero must sit at the predicted edge scale, else the scan
        # has locked on to the wrong sign change
        scale = (pstar - rho) * n ** 2 / Cc
        assert mp.mpf('0.3') < scale < mp.mpf('3'), \
            f"n={n}: top zero at scale {mp.nstr(scale,6)} x C/n^2 -- wrong root"
        b = mp.sqrt(Cc / (pstar - rho)) - n
        emp.append(b)
        print(f"    n={n:5d}  p_*-rho = {mp.nstr(pstar - rho, 12)}"
              f"   beta_emp = {mp.nstr(b, 14)}")

    # Richardson in 1/n on the last two
    n1, n2 = ns[-2], ns[-1]
    rich = (n2 * emp[-1] - n1 * emp[-2]) / (n2 - n1)
    print(f"  Richardson(1/n) limit = {mp.nstr(rich, 14)}")
    err = abs(rich - beta_cf)
    print(f"  |Richardson - closed form| = {mp.nstr(err, 6)}")
    assert err < mp.mpf('1e-4') * max(1, abs(beta_cf)), \
        f"{label}: closed form disagrees with the measured shift"
    print(f"  OK: closed form matches the measured shift.")
    return beta_cf, rich


# k = 1, non-Chebyshev rational symbol (beta != 0 expected)
run([mp.mpf(2), mp.mpf(1)], [mp.mpf(3), mp.mpf(1)], 1,
    mp.mpf('0.55'), mp.mpf('0.95'), [200, 400, 800],
    "k=1  a=b=2")

# k = 1, a different symbol
run([mp.mpf(4), mp.mpf(1)], [mp.mpf(5), mp.mpf(2)], 1,
    mp.mpf('0.30'), mp.mpf('0.95'), [200, 400, 800],
    "k=1  a=b=2 (second)")

# k = 3: exercises the inner-cluster logarithmic sum
run([mp.mpf(4), mp.mpf(3), mp.mpf(2), mp.mpf(1)],
    [mp.mpf(5), mp.mpf(3), mp.mpf(2), mp.mpf(1)], 3,
    mp.mpf("0.55"), mp.mpf("0.95"), [60, 120, 240],
    "k=3  a=b=4")

print("-" * 72)
print("BETA CLOSED FORM VERIFIED at k=1 (two symbols) and k=3.")
