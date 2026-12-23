r"""Paper appendix A (Uniform meromorphic Andréief and residue estimates) -- app:uniform-asymptotics.

Verify the cor:self-dual counterexample route to the
false pointwise-convergence claim in prop:app-L1.

Claims tested, all inside the paper's OWN self-dual geometric q-Edrei model
D_q(z) = prod_{m>=0} (1 + q^m z)/(1 - q^m z)   (thm:q-rank-order):

  (A) D_q is self-dual: D_q^vee(z) = 1/D_q(-z) = D_q(z), hence f = f^vee.
  (B) cor:self-dual => P_{n,k}(1/2) = 0 whenever the residual degree
      n-k is odd.  Checked directly on the staircase determinant
      cD_{n,k}(p) = det[c_{k+j-i}(p)], c_0 = 1, c_m = p d_m.
  (C) the anti-check: n-k even => P_{n,k}(1/2) != 0.
  (D) 1/2 is strictly interior to the rank-k band I_k = [1-p_{q,k}, p_{q,k}]:
      compute M_{q,k} = max_{q<s<1} Phi_{q,k}(s) and p_{q,k} = 1/(1+M_{q,k}).
  (E) cU_{f,k}(1/2) is finite: solve f(t) = 1 - w at w = 1/z = 2, take the k
      modulus-smallest roots, and confirm the selected product is finite and
      nonzero (so -log|Xfrak_k(1/z)/a_k| is a finite real number).

Consequence: u_{n,k}(1/2) = -infinity for every even n (k odd), while
cU_{f,k}(1/2) is finite.  Pointwise convergence at 1/2 therefore fails.
"""

from mpmath import mp, mpf, mpc, matrix, det, log, fabs, findroot, exp, pi

mp.dps = 60

Q = mpf(1) / 2
NFAC = 200          # q^200 ~ 1e-61 at q=1/2: below working precision
NDEG = 16           # top Taylor degree of D_q needed


# ---------- (A) self-duality is an identity on the parameter lists ----------
# D_q^vee(z) = 1/D_q(-z) = prod (1 + q^m z)/(1 - q^m z) = D_q(z).
# Verified numerically at a few sample points as a guard against a typo.
def Dq(z):
    out = mpc(1)
    for m in range(NFAC):
        qm = Q**m
        out *= (1 + qm * z) / (1 - qm * z)
    return out


for z in [mpf("0.1"), mpf("-0.37"), mpc("0.2", "0.3")]:
    lhs = 1 / Dq(-z)
    rhs = Dq(z)
    assert fabs(lhs - rhs) < mpf(10) ** (-30), (z, lhs, rhs)
print("(A) D_q^vee = D_q at sample points: OK")


# ---------- Taylor coefficients d_n of D_q ----------
def taylor_dn(ndeg):
    """Coefficients of prod_{m<NFAC} (1+q^m z)/(1-q^m z) up to z^ndeg."""
    coef = [mpf(0)] * (ndeg + 1)
    coef[0] = mpf(1)
    for m in range(NFAC):
        qm = Q**m
        if qm < mpf(10) ** (-45):
            break
        # multiply by (1 + qm z)
        new = list(coef)
        for i in range(ndeg, 0, -1):
            new[i] = coef[i] + qm * coef[i - 1]
        coef = new
        # multiply by 1/(1 - qm z) = sum (qm z)^j
        new = [mpf(0)] * (ndeg + 1)
        acc = mpf(0)
        for i in range(ndeg + 1):
            acc = acc * qm + coef[i]
            new[i] = acc
        coef = new
    return coef


d = taylor_dn(NDEG)
print("(A') d_0..d_5 =", [mp.nstr(x, 12) for x in d[:6]])
assert fabs(d[0] - 1) < mpf(10) ** (-35)
# d_1 = 2 * sum q^m = 2/(1-q) = 4 at q = 1/2
assert fabs(d[1] - 2 / (1 - Q)) < mpf(10) ** (-30), d[1]


# ---------- staircase determinant ----------
def cD(n, k, p):
    """cD_{n,k}(p) = det[c_{k+j-i}(p)]_{i,j=0}^{n-1}, c_0=1, c_m=p d_m, c_{<0}=0."""
    M = matrix(n, n)
    for i in range(n):
        for j in range(n):
            m = k + j - i
            if m < 0:
                M[i, j] = mpf(0)
            elif m == 0:
                M[i, j] = mpf(1)
            else:
                M[i, j] = p * d[m]
    return det(M)


def P(n, k, p):
    return cD(n, k, p) / p**k


# ---------- (B),(C) P_{n,k}(1/2) vanishes exactly when n-k is odd ----------
half = mpf(1) / 2
print()
print("(B/C)  n   k   n-k  parity   |P_{n,k}(1/2)|      scale=max_j|P(p_j)|")
bad = []
for k in [1, 3, 5]:
    for n in range(k + 1, 13):
        val = fabs(P(n, k, half))
        # scale: sup over a grid, to make "zero" meaningful
        scale = max(
            fabs(P(n, k, mpf(t) / 100)) for t in range(5, 100, 5)
        )
        rel = val / scale
        par = "odd " if (n - k) % 2 else "even"
        print(
            f"      {n:2d}  {k:2d}   {n-k:2d}  {par}   "
            f"{mp.nstr(val,8):>18}   {mp.nstr(scale,8):>14}  rel={mp.nstr(rel,6)}"
        )
        if (n - k) % 2 == 1:
            if rel > mpf(10) ** (-20):
                bad.append(("odd residual degree but P(1/2)!=0", n, k, rel))
        else:
            if rel < mpf(10) ** (-10):
                bad.append(("even residual degree but P(1/2)==0", n, k, rel))
assert not bad, bad
print("(B) odd residual degree n-k  =>  P_{n,k}(1/2) = 0 : OK")
print("(C) even residual degree n-k =>  P_{n,k}(1/2) != 0: OK")


# ---------- (D) 1/2 strictly interior to I_k = [1-p_{q,k}, p_{q,k}] ----------
def Phi(k, s):
    """Phi_{q,k}(s) = (q/s;q)_k/(-q/s;q)_k * (s;q)_inf/(-s;q)_inf  from the proof of thm:q-rank-order."""
    out = mpf(1)
    x = Q / s
    for m in range(k):
        out *= (1 - x * Q**m) / (1 + x * Q**m)
    for m in range(NFAC):
        qm = Q**m
        if qm < mpf(10) ** (-45):
            break
        out *= (1 - s * qm) / (1 + s * qm)
    return out


print()
for k in [1, 3, 5]:
    # maximize Phi on (q,1) by golden-section on a unimodal (log-concave) function
    lo, hi = Q + mpf(10) ** (-8), mpf(1) - mpf(10) ** (-8)
    gr = (mp.sqrt(5) - 1) / 2
    a, b = lo, hi
    for _ in range(300):
        c = b - gr * (b - a)
        dd = a + gr * (b - a)
        if Phi(k, c) > Phi(k, dd):
            b = dd
        else:
            a = c
    smax = (a + b) / 2
    Mqk = Phi(k, smax)
    pqk = 1 / (1 + Mqk)
    print(
        f"(D) k={k}: argmax s={mp.nstr(smax,10)}  M_qk={mp.nstr(Mqk,10)}  "
        f"band I_k=[{mp.nstr(1-pqk,10)}, {mp.nstr(pqk,10)}]"
    )
    assert Mqk < 1, (k, Mqk)          # <=> p_{q,k} > 1/2
    assert pqk > half, (k, pqk)
print("(D) 1/2 lies strictly in the interior of every odd-rank band: OK")


# ---------- (E) cU_{f,k}(1/2) finite: modulus-smallest roots of f(t)=-1 ------
# z = 1/2  =>  w = 1/z = 2  =>  h(t) = 1 - f(t) = 2  =>  f(t) = -1.
def f_of_t(t):
    return Dq(-t)


def froots(target, nroots, R=mpf(30)):
    """Collect distinct roots of f(t)=target inside |t|<R by seeded Newton."""
    found = []
    NS = 48
    for i in range(NS):
        for r in [mpf("0.15"), mpf("0.4"), mpf("0.75"), mpf("1.2"), mpf("2.0"),
                  mpf("3.0"), mpf("5.0"), mpf("8.0"), mpf("13.0"), mpf("20.0")]:
            ang = 2 * pi * i / NS
            seed = r * exp(mpc(0, 1) * ang)
            try:
                rt = findroot(lambda t: f_of_t(t) - target, seed, maxsteps=200)
            except Exception:
                continue
            if fabs(rt) > R or fabs(rt) < mpf(10) ** (-8):
                continue
            if all(fabs(rt - o) > mpf(10) ** (-12) for o in found):
                found.append(rt)
    found.sort(key=lambda t: fabs(t))
    return found[:nroots]


print()
rts = froots(mpf(-1), 8)
print("(E) modulus-smallest roots of f(t) = -1  (z = 1/2):")
for t in rts:
    print("     t =", mp.nstr(t, 12), "  |t| =", mp.nstr(fabs(t), 12),
          "  f(t)+1 =", mp.nstr(fabs(f_of_t(t) + 1), 5))
    assert fabs(f_of_t(t) + 1) < mpf(10) ** (-20)

a1 = 1 / d[1]          # a_k at k=1: the principal branch is w/d_1 + O(w^2)
for k in [1, 3, 5]:
    if len(rts) < k:
        print(f"(E) k={k}: only {len(rts)} roots located in the search disc; "
              "not verified at this rank (k=1 suffices for the counterexample)")
        continue
    prod = mpc(1)
    for t in rts[:k]:
        prod *= t
    assert fabs(prod) > mpf(10) ** (-20), (k, prod)
    assert fabs(prod) < mpf(10) ** 20, (k, prod)
    if k == 1:
        U = -log(fabs(prod / a1))
        print(f"(E) k=1: Xfrak_1(2) = {mp.nstr(prod,12)}, a_1 = {mp.nstr(a1,12)}, "
              f"cU_(f,1)(1/2) = {mp.nstr(U,12)}  (finite)")
        assert fabs(U) < mpf(100)
    else:
        print(f"(E) k={k}: |Xfrak_k(2)| = {mp.nstr(fabs(prod),12)}  "
              f"(finite and nonzero, so cU_(f,k)(1/2) is finite)")
print("(E) selected product finite and nonzero at z=1/2: OK")

print()
print("VERDICT: in the paper's own self-dual q-model, P_{n,k}(1/2)=0 for every")
print("         even n at odd k, so u_{n,k}(1/2) = -inf along that subsequence,")
print("         while 1/2 is interior to the band and cU_{f,k}(1/2) is finite.")
print("         The 'pointwise at every z in C\\{0,1}' clause of prop:app-L1")
print("         prop:app-L1 excludes Sigma_k for exactly this reason;")
print("         part (D) puts 1/2 inside Sigma_k.")
