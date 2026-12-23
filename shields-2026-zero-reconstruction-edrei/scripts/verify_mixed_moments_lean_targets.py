r"""Paper §3.5 `subsec:scalar-weak` -- the statements formalized in Lean.

Targets `lean/EdreiRecon/MixedMoments.lean`: `prop:mixed-moments`, in the four
parts the Lean module proves.

Every quantity here is rebuilt from the *Lean* definitions, not from the paper's
displayed formulas, so what is checked is the Lean statement:

  mixedMoment m r s = sum_{q=0}^{s} (-1)^q C(s,q) m(r+q)          (`mixedMoment`)
  momentRefl  m l   = sum_{q=0}^{l} (-1)^q C(l,q) m(q)            (`Reflection.momentRefl`)
  momentSeq   h l   = [t^l] hQinv^l,  h = t*hQ,  hQ*hQinv = 1     (`momentSeq`)

Checks, in the order the Lean module proves them:

  (1) `mixedMoment_zero_left`: mixedMoment m 0 s = momentRefl m s, for an
      arbitrary symbolic sequence -- the join between the two modules.
  (2) `mixedMoment_add_succ` (Pascal): mixedMoment m r (s+1) + mixedMoment m (r+1) s
      = mixedMoment m r s, symbolically in m.  This single recurrence carries the
      bivariate transform.
  (3) `mixedMoment_dual` (`eq:mixed-dual`): mixedMoment m r s
      = mixedMoment (momentRefl m) s r, symbolically in m.  No normalization of
      m 0 is used, and the check confirms none is needed.
  (4) `coeff_mixedMoment` (`eq:mab-coeff`): mixedMoment (momentSeq h) r s
      = (-1)^s [t^{r+s}] f^s (t/h)^{r+s} with f = 1 - h, over a symbolic symbol
      with indeterminate coefficients.
  (5) `bivariate_transform` (`eq:bivariate-transform`): every coefficient of
      (u+v-uv) sum m_{r,s} u^r v^s - u M_f(u) - v M_{f^v}(v) vanishes, in the
      four index regimes the Lean proof splits on.
  (6) The witness symbol f(t) = (1-t)/((1+t)(1+2t)): its moments m_l, the sample
      values of m_{r,s}, and the moment list hardcoded as `witnessMoment` in the
      Lean module.  A disagreement here is a convention error in the Lean file.
"""
import sympy as sp

t, u, v = sp.symbols('t u v')

FAIL = []


def check(name, cond, detail=""):
    if cond:
        print(f"  PASS  {name}", flush=True)
    else:
        FAIL.append(name)
        print(f"  FAIL  {name}  {detail}", flush=True)


# ---------------------------------------------------------------------------
# The Lean definitions, transcribed.
# ---------------------------------------------------------------------------

def mixed_moment(m, r, s):
    """`EdreiRecon.mixedMoment`: sum_{q in range (s+1)} (-1)^q C(s,q) m (r+q)."""
    return sp.expand(sum((-1) ** q * sp.binomial(s, q) * m(r + q) for q in range(s + 1)))


def moment_refl(m, l):
    """`EdreiRecon.momentRefl`: sum_{q in range (l+1)} (-1)^q C(l,q) m q."""
    return sp.expand(sum((-1) ** q * sp.binomial(l, q) * m(q) for q in range(l + 1)))


def series_coeff(expr, n):
    """[t^n] of a rational/polynomial expression in t, as an exact rational."""
    return sp.simplify(sp.series(expr, t, 0, n + 1).removeO().coeff(t, n))


# Truncated power series as coefficient lists, so nothing below ever calls
# sp.series on a high power of a symbolic series.

def tr_mul(a, b, N):
    return [sp.expand(sum(a[i] * b[k - i] for i in range(k + 1))) for k in range(N)]


def tr_pow(a, n, N):
    out = [sp.Integer(1)] + [sp.Integer(0)] * (N - 1)
    for _ in range(n):
        out = tr_mul(out, a, N)
    return out


def tr_inv(a, N):
    """Reciprocal of a truncated series with invertible constant term."""
    inv = [1 / a[0]] + [sp.Integer(0)] * (N - 1)
    for k in range(1, N):
        inv[k] = sp.expand(-sum(a[i] * inv[k - i] for i in range(1, k + 1)) / a[0])
    return inv


# ---------------------------------------------------------------------------
# (1)(2)(3)  The sequence-level statements, symbolically in m.
# ---------------------------------------------------------------------------

NSYM = 12
msym = sp.symbols(f'm0:{NSYM}')


def m_of(j):
    assert j < NSYM, f"symbolic moment index {j} out of range"
    return msym[j]


print("(1) mixedMoment_zero_left  (join to Reflection.momentRefl)")
for s in range(6):
    check(f"    m_(0,{s}) = momentRefl m {s}",
          sp.expand(mixed_moment(m_of, 0, s) - moment_refl(m_of, s)) == 0)

print("(2) mixedMoment_add_succ  (Pascal recurrence)")
for r in range(5):
    for s in range(5):
        lhs = mixed_moment(m_of, r, s + 1) + mixed_moment(m_of, r + 1, s)
        check(f"    m_({r},{s+1}) + m_({r+1},{s}) = m_({r},{s})",
              sp.expand(lhs - mixed_moment(m_of, r, s)) == 0)

print("(3) mixedMoment_dual  (eq:mixed-dual), no normalization of m 0")
refl_cache = {l: moment_refl(m_of, l) for l in range(NSYM)}
for r in range(5):
    for s in range(5):
        if r + s >= NSYM:
            continue
        dual = sp.expand(sum((-1) ** q * sp.binomial(r, q) * refl_cache[s + q]
                             for q in range(r + 1)))
        check(f"    m^f_({r},{s}) = m^fv_({s},{r})",
              sp.expand(mixed_moment(m_of, r, s) - dual) == 0)
# The dual identity must NOT secretly use m 0 = 1: substituting a generic m 0
# above already covers that, but pin it explicitly.
check("    dual identity holds with m 0 free (m 0 = 7 sample)",
      sp.expand((mixed_moment(m_of, 2, 3)
                 - sum((-1) ** q * sp.binomial(2, q) * refl_cache[3 + q]
                       for q in range(3))).subs(msym[0], 7)) == 0)


# ---------------------------------------------------------------------------
# (4)  eq:mab-coeff, over a symbolic symbol.
# ---------------------------------------------------------------------------

print("(4) coeff_mixedMoment  (eq:mab-coeff)")

N = 7                                    # t^0 .. t^6, covering r + s <= 6
d = sp.symbols(f'd1:{N + 1}')            # d[0] = d_1, the unit coefficient
hQc = [d[k] for k in range(N)]           # hQ = sum d_{k+1} t^k
fc = [sp.Integer(1)] + [-hQc[k - 1] for k in range(1, N)]   # f = 1 - t*hQ
hQinv = tr_inv(hQc, N)                   # t/h = 1/hQ


def moment_seq(l):
    """`EdreiRecon.momentSeq`: [t^l] (t/h)^l."""
    return tr_pow(hQinv, l, N)[l]


for r in range(4):
    for s in range(4):
        n = r + s
        if n == 0:
            continue
        lhs = mixed_moment(moment_seq, r, s)
        rhs = (-1) ** s * tr_mul(tr_pow(fc, s, N), tr_pow(hQinv, n, N), N)[n]
        check(f"    m_({r},{s}) = (-1)^{s} [t^{n}] f^{s} (t/h)^{n}",
              sp.simplify(sp.expand(lhs - rhs)) == 0)
check("    momentSeq 0 = 1", moment_seq(0) == 1)


# ---------------------------------------------------------------------------
# (5)  eq:bivariate-transform, coefficientwise in all four index regimes.
# ---------------------------------------------------------------------------

print("(5) bivariate_transform  (eq:bivariate-transform)")

R_MAX = S_MAX = 5
G = sum(mixed_moment(m_of, r, s) * u ** r * v ** s
        for r in range(R_MAX + 1) for s in range(S_MAX + 1)
        if r + s < NSYM)
Mf = sum(m_of(l) * u ** l for l in range(R_MAX + 1))
Mfv = sum(refl_cache[l] * v ** l for l in range(S_MAX + 1))
D = sp.expand((u + v - u * v) * G - u * Mf - v * Mfv)
Dp = sp.Poly(D, u, v)

for r in range(R_MAX + 1):
    for s in range(S_MAX + 1):
        if r + s > min(R_MAX, S_MAX):        # truncation-safe window
            continue
        c = sp.expand(Dp.coeff_monomial(u ** r * v ** s) if (r, s) != (0, 0)
                      else Dp.coeff_monomial(1))
        regime = ("(0,0)" if r == 0 and s == 0 else
                  f"(r+1,0)" if s == 0 else
                  f"(0,s+1)" if r == 0 else "(r+1,s+1)")
        check(f"    [u^{r} v^{s}] = 0   regime {regime}", sp.expand(c) == 0,
              f"got {c}")


# ---------------------------------------------------------------------------
# (6)  The witness symbol, and the numbers hardcoded in Lean.
# ---------------------------------------------------------------------------

print("(6) witness symbol f(t) = (1-t)/((1+t)(1+2t))")

f_w = (1 - t) / ((1 + t) * (1 + 2 * t))
h_w = sp.simplify(1 - f_w)
NW = 8
tOverH_w = [sp.Rational(c) for c in
            sp.Poly(sp.series(t / h_w, t, 0, NW).removeO(), t).all_coeffs()[::-1]]
tOverH_w += [sp.Integer(0)] * (NW - len(tOverH_w))
fwc = [sp.Rational(c) for c in
       sp.Poly(sp.series(f_w, t, 0, NW).removeO(), t).all_coeffs()[::-1]]
fwc += [sp.Integer(0)] * (NW - len(fwc))

wm = [sp.Rational(tr_pow(tOverH_w, l, NW)[l]) for l in range(NW)]
print(f"      m_l = {[str(x) for x in wm]}")

# `witnessMoment` in the Lean module carries exactly this list.
EXPECTED_MOMENTS = ['1', '5/8', '31/64', '103/256', '1411/4096',
                    '4915/16384', '34619/131072', '122867/524288']
check("    momentSeq matches the Lean witnessMoment list",
      [str(x) for x in wm] == EXPECTED_MOMENTS,
      f"got {[str(x) for x in wm]}")

# The five sample values supplied as ground truth for this proposition.
SAMPLES = {(0, 1): sp.Rational(3, 8), (1, 1): sp.Rational(9, 64),
           (2, 1): sp.Rational(21, 256), (1, 2): sp.Rational(15, 256),
           (3, 3): sp.Rational(621, 131072)}
for (r, s), want in SAMPLES.items():
    got = sp.Rational(mixed_moment(lambda j: wm[j], r, s))
    check(f"    m_({r},{s}) = {want}", got == want, f"got {got}")

# Direct integral cross-check: the measure is the weak limit, but m_{r,s} must
# equal the binomial sum applied to the residue moments -- computed here a third
# way, straight off eq:mab-coeff with the concrete symbol.
for (r, s) in SAMPLES:
    n = r + s
    rhs = (-1) ** s * tr_mul(tr_pow(fwc, s, NW), tr_pow(tOverH_w, n, NW), NW)[n]
    check(f"    m_({r},{s}) via eq:mab-coeff",
          sp.Rational(rhs) == SAMPLES[(r, s)], f"got {rhs}")

# eq:mixed-dual on the witness: m^f_{r,s} = m^{f^v}_{s,r} with f^v built from
# the reflected moment sequence, not from a reflected symbol.
wrefl = [sp.Rational(moment_refl(lambda j: wm[j], l)) for l in range(NW)]
for r in range(4):
    for s in range(4):
        if r + s >= NW:
            continue
        lhs = sp.Rational(mixed_moment(lambda j: wm[j], r, s))
        rhs = sp.Rational(mixed_moment(lambda j: wrefl[j], s, r))
        check(f"    witness m^f_({r},{s}) = m^fv_({s},{r})", lhs == rhs,
              f"{lhs} vs {rhs}")


print()
if FAIL:
    print(f"{len(FAIL)} FAILURES:")
    for name in FAIL:
        print(f"  {name}")
    raise SystemExit(1)
print("ALL PASS")
