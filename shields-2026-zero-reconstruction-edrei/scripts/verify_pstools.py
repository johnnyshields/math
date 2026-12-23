r"""Paper section 3 (The scalar spectral image: moments and reconstruction) -- sec:scalar.

Exact rational power-series toolkit shared by the section 3 and section 4 scripts.

Series are Python lists of sympy exact numbers; index i holds the coefficient
of t^i.  Everything is exact (Rational), no floats.
"""
import sympy as sp
from sympy import Rational as Rat, Integer, factorial

Z = Integer(0)
ONE = Integer(1)


def trunc(a, N):
    a = [sp.nsimplify(x) if not isinstance(x, sp.Expr) else x for x in a[:N + 1]]
    while len(a) < N + 1:
        a.append(Z)
    return a


def ps_add(a, b, N):
    a = trunc(a, N); b = trunc(b, N)
    return [a[i] + b[i] for i in range(N + 1)]


def ps_sub(a, b, N):
    a = trunc(a, N); b = trunc(b, N)
    return [a[i] - b[i] for i in range(N + 1)]


def ps_scal(c, a, N):
    a = trunc(a, N)
    return [c * a[i] for i in range(N + 1)]


def ps_mul(a, b, N):
    a = trunc(a, N); b = trunc(b, N)
    c = [Z] * (N + 1)
    for i in range(N + 1):
        if a[i] == 0:
            continue
        for j in range(N + 1 - i):
            c[i + j] += a[i] * b[j]
    return c


def ps_pow_int(a, k, N):
    res = [ONE] + [Z] * N
    for _ in range(k):
        res = ps_mul(res, a, N)
    return res


def ps_deriv(a, N):
    a = trunc(a, N + 1)
    return [(i + 1) * a[i + 1] for i in range(N + 1)]


def ps_integrate(a, N):
    # antiderivative with zero constant term
    a = trunc(a, N)
    res = [Z]
    for i in range(N):
        res.append(a[i] / (i + 1))
    return res


def ps_inv(a, N):
    a = trunc(a, N)
    assert a[0] != 0, "ps_inv needs nonzero constant term"
    b = [Z] * (N + 1)
    b[0] = ONE / a[0]
    for n in range(1, N + 1):
        s = Z
        for k in range(1, n + 1):
            s += a[k] * b[n - k]
        b[n] = -s / a[0]
    return b


def ps_log(a, N):
    a = trunc(a, N)
    assert a[0] == 1, "ps_log needs constant term 1"
    ap = ps_deriv(a, N)
    inva = ps_inv(a, N)
    return ps_integrate(ps_mul(ap, inva, N), N)


def ps_exp(a, N):
    a = trunc(a, N)
    assert a[0] == 0, "ps_exp needs zero constant term"
    b = [Z] * (N + 1)
    b[0] = ONE
    for n in range(1, N + 1):
        s = Z
        for k in range(1, n + 1):
            s += k * a[k] * b[n - k]
        b[n] = s / n
    return b


def ps_compose(a, b, N):
    # a(b(t)), requires b[0]==0
    a = trunc(a, N); b = trunc(b, N)
    assert b[0] == 0, "ps_compose needs b[0]==0"
    res = [Z] * (N + 1)
    bpow = [ONE] + [Z] * N
    for k in range(N + 1):
        if a[k] != 0:
            for i in range(N + 1):
                res[i] += a[k] * bpow[i]
        bpow = ps_mul(bpow, b, N)
    return res


def ps_reversion(a, N):
    # a[0]==0, a[1]!=0; find b with a(b(w))=w  (b[0]=0)
    a = trunc(a, N)
    assert a[0] == 0 and a[1] != 0, "ps_reversion needs a[0]=0, a[1]!=0"
    b = [Z] * (N + 1)
    b[1] = ONE / a[1]
    for m in range(2, N + 1):
        comp = ps_compose(a, b, m)  # b[m] currently 0
        # comp[m] = (known) + a[1]*b[m]; want comp[m]==0
        b[m] = -comp[m] / a[1]
    return b


def coeff(a, k):
    if k < 0 or k >= len(a):
        return Z
    return a[k]


def power_sums_from_monic(coeffs_low_to_high, deg, L):
    """
    Newton's identities.  Polynomial is monic of degree `deg`:
        P(x) = x^deg + e1p*x^{deg-1} + ... ,  where signed elementary symmetric
    Input `coeffs_low_to_high`: list c[0..deg] with c[deg]=1 (monic),
    P(x)=sum c[k] x^k.  Returns power sums p_1..p_L of the roots.
    Uses e_k (elementary symmetric of roots) = (-1)^k c[deg-k].
    Newton: p_k - e1 p_{k-1} + ... + (-1)^{k-1} e_{k-1} p_1 + (-1)^k k e_k = 0.
    """
    c = coeffs_low_to_high
    assert c[deg] == 1, "polynomial must be monic"
    e = [ONE]  # e[0]=1
    for k in range(1, deg + 1):
        e.append((-1) ** k * c[deg - k])
    p = [None] * (L + 1)  # p[0] unused as sum-of-1s; we compute p[1..L]
    for k in range(1, L + 1):
        if k > deg:
            # still valid: e_k = 0 for k>deg
            pass
        s = Z
        for i in range(1, k):
            ei = e[i] if i <= deg else Z
            s += (-1) ** (i - 1) * ei * p[k - i]
        ek = e[k] if k <= deg else Z
        p[k] = s + (-1) ** (k - 1) * k * ek
        # rearrange Newton: p_k = e1 p_{k-1} - e2 p_{k-2} + ... - (-1)^k k e_k
    return p[1:]
