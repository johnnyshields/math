r"""Paper section 7 (Meromorphic exterior asymptotics) -- sec:exterior-asymptotics.

lem:switching-parity: odd ranks switch inside [0,1],
even ranks not at all there; and the exact finite collapse at the balanced
terminal rational stratum of eq:balanced-collapse.

Independent check of the parity lemma, via the conclusion.

The parity lemma: for real c != 0, if two zeros of A - cC share modulus rho and N is
the number of zeros of strictly smaller modulus, then
    N odd   if c > 0,
    N even  if c < 0.

With c = 1 - 1/z this is claimed to give, for the switching locus
Sigma_k = { z : |t_k(z)| = |t_{k+1}(z)| }:
    k odd  :  Sigma_k cap R  subset [0,1]
    k even :  Sigma_k cap (0,1) = empty

I do NOT reuse P2's argument-principle bookkeeping (it flagged an N = n + P
slip).  Instead I count zeros of A - cC directly and test the parity claim, then
test the Sigma_k conclusion by scanning real z.

Sign bookkeeping used below, derived independently:
    z in (0,1)      => 1/z > 1      => c = 1 - 1/z < 0
    z > 1           => 1/z in (0,1) => c in (0,1) > 0
    z < 0           => 1/z < 0      => c > 1 > 0
A tie between ranks k and k+1 leaves N = k - 1 zeros of smaller modulus, so
    c < 0 needs N = k-1 even  <=>  k odd,
    c > 0 needs N = k-1 odd   <=>  k even,
which is exactly P2's stated conclusion.
"""
import mpmath as mp

mp.mp.dps = 40
FAIL = []


def check(name, cond, detail=""):
    print(f"    {'ok  ' if cond else 'FAIL'}  {name}{('  ' + detail) if detail else ''}")
    if not cond:
        FAIL.append(name)


# --------------------------------------------------------------------------
# rational test symbols: f = A/C, A = prod(1 - al t), C = prod(1 + be t)
# --------------------------------------------------------------------------
SYMBOLS = {
    "a=3,b=2": ([mp.mpf(1), mp.mpf(2), mp.mpf('0.5')], [mp.mpf(3), mp.mpf('0.25')]),
    "a=2,b=3": ([mp.mpf('1.5'), mp.mpf('0.4')], [mp.mpf(2), mp.mpf('0.7'), mp.mpf(5)]),
    "a=b=3":   ([mp.mpf(1), mp.mpf(2), mp.mpf(3)],
                [mp.mpf('0.5'), mp.mpf('1.5'), mp.mpf('2.5')]),
}


def polyA(al):
    p = [mp.mpf(1)]
    for a in al:
        p = [p[i] - (a*p[i - 1] if i else 0) for i in range(len(p) + 1)] \
            if False else _mul(p, [mp.mpf(1), -a])
    return p


def _mul(p, q):
    r = [mp.mpf(0)]*(len(p) + len(q) - 1)
    for i, pi in enumerate(p):
        for j, qj in enumerate(q):
            r[i + j] += pi*qj
    return r


def build(al, be):
    A = [mp.mpf(1)]
    for a in al:
        A = _mul(A, [mp.mpf(1), -a])
    C = [mp.mpf(1)]
    for b in be:
        C = _mul(C, [mp.mpf(1), b])
    return A, C


def zeros_of(A, C, c):
    """zeros of A - c*C, as a coefficient list in ascending powers"""
    n = max(len(A), len(C))
    co = [(A[i] if i < len(A) else mp.mpf(0)) - c*(C[i] if i < len(C) else mp.mpf(0))
          for i in range(n)]
    while len(co) > 1 and abs(co[-1]) < mp.mpf('1e-30'):
        co.pop()
    if len(co) <= 1:
        return []
    return mp.polyroots(list(reversed(co)), maxsteps=200, extraprec=200)


# --------------------------------------------------------------------------
# PART 1: the parity claim itself, scanning real c for tie radii
# --------------------------------------------------------------------------
print("=" * 74)
print("PART 1  parity of N at a tie radius, vs sign(c)")
print("=" * 74)
tested = 0
for name, (al, be) in SYMBOLS.items():
    A, C = build(al, be)
    print(f"\n  symbol {name}")
    prev = None
    for i in range(1, 4001):
        c = mp.mpf(-40) + mp.mpf(80)*i/4000
        if abs(c) < mp.mpf('1e-6'):
            continue
        rs = zeros_of(A, C, c)
        if len(rs) < 2:
            continue
        mods = sorted(abs(r) for r in rs)
        # smallest consecutive modulus gap, and where it sits
        gaps = [(mods[j + 1] - mods[j], j) for j in range(len(mods) - 1)]
        g, j = min(gaps)
        cur = (c, g, j, mods)
        if prev is not None and prev[1] > g and g < mp.mpf('1e-4'):
            # near-tie: N = number of zeros strictly below the tie radius = j
            N = j
            want_odd = (c > 0)
            ok = (N % 2 == 1) == want_odd
            tested += 1
            check(f"tie near c={mp.nstr(c,6)}: N={N}, sign(c)={'+' if c>0 else '-'}",
                  ok, f"gap={mp.nstr(g,3)}")
        prev = cur
print(f"\n  near-ties tested: {tested}")
check("at least a few ties found", tested >= 3, f"({tested})")

# --------------------------------------------------------------------------
# PART 2: the Sigma_k conclusion, scanning real z
# --------------------------------------------------------------------------
print()
print("=" * 74)
print("PART 2  Sigma_k cap R: odd k inside [0,1], even k avoids (0,1)")
print("=" * 74)
for name, (al, be) in SYMBOLS.items():
    A, C = build(al, be)
    print(f"\n  symbol {name}")
    found = {}
    for i in range(1, 6001):
        z = mp.mpf(-30) + mp.mpf(60)*i/6000
        if abs(z) < mp.mpf('1e-4') or abs(z - 1) < mp.mpf('1e-4'):
            continue
        c = 1 - 1/z
        if abs(c) < mp.mpf('1e-8'):
            continue
        rs = zeros_of(A, C, c)
        if len(rs) < 2:
            continue
        mods = sorted(abs(r) for r in rs)
        for j in range(len(mods) - 1):
            if mods[j + 1] - mods[j] < mp.mpf('1e-5'):
                k = j + 1            # tie between ranks k and k+1
                found.setdefault(k, []).append(z)
    for k in sorted(found):
        zs = found[k]
        inside = [z for z in zs if mp.mpf(0) < z < mp.mpf(1)]
        outside = [z for z in zs if not (mp.mpf(0) < z < mp.mpf(1))]
        if k % 2 == 1:
            check(f"k={k} (odd): every real switching z in [0,1]",
                  len(outside) == 0,
                  f"{len(inside)} inside, {len(outside)} outside")
        else:
            check(f"k={k} (even): no switching z in (0,1)",
                  len(inside) == 0,
                  f"{len(inside)} inside, {len(outside)} outside")

# --------------------------------------------------------------------------
# PART 3: E3 -- T_{n,k}(mu_D) = delta_{p_*} exactly at finite n, a=b=R odd
# --------------------------------------------------------------------------
print()
print("=" * 74)
print("PART 3  balanced terminal rational stratum, R odd: exact delta at finite n")
print("=" * 74)
import sympy as sp

p_, t_ = sp.symbols('p t')
al3 = [sp.Integer(1), sp.Integer(2), sp.Integer(3)]
be3 = [sp.Rational(1, 2), sp.Rational(3, 2), sp.Rational(5, 2)]
fR = sp.simplify(sp.prod([(1 - a*t_) for a in al3])/sp.prod([(1 + b*t_) for b in be3]))
As, Bs = sp.prod(al3), sp.prod(be3)
pstar = Bs/(As + Bs)
print(f"  A_*={As}  B_*={Bs}  p_* = {pstar} = {float(pstar):.10f}")
for n in (4, 5, 6):
    ser = sp.series(1/(1 - p_ + p_*fR), t_, 0, n + 6).removeO()

    def B(m):
        return sp.Integer(0) if m < 0 else sp.expand(ser.coeff(t_, m))
    D = sp.expand(sp.Matrix(3, 3, lambda i, j: B(n - (i + 1) + (j + 1))).det())
    P = sp.factor(sp.simplify(sp.expand(D/p_**3)))
    roots = sp.roots(sp.Poly(sp.expand(P), p_))
    allstar = all(sp.simplify(r - pstar) == 0 for r in roots)
    check(f"n={n}: every zero of P_(n,R) equals p_*", allstar and len(roots) == 1,
          f"roots={roots}")
print("  => the normalized zero measure is delta_{p_*} exactly at each finite n,")
print("     so T_k(mu_D) = delta_{p_*} along a constant sequence: no limit theorem.")

print()
print("=" * 74)
if FAIL:
    print(f"FAILED: {FAIL}")
    raise SystemExit(1)
print("ALL CHECKS PASSED")
print("=" * 74)
