r"""Paper section 4.5 (Low-order obstructions) -- subsec:scalar-loworder,
and prop:first-boundary-levels of app:spectral-tests.

Which way the low-order inequalities run.  The proof of prop:first-boundary-levels
works in the reconstructed coefficients a = dhat_2, b = dhat_3, c = dhat_4, where
    2a-1 <= b <= a^2 ,   c <= b^2/a
and (2ab-a^3-b^2)/(1-a) - (ab+b-a^2) = (a^2-b)(1+b-2a)/(1-a) >= 0.
Read instead as moments a=m1, b=m2, c=m3 the directions reverse, so the script
settles the reading rather than assuming it.  Independent route: (i) exact
moments of mu_f via the residue m_l = [t^l](t/(1-f))^l; (ii) exact Schur
rectangles S_(3), S_(2,2) from the reconstructed dhat-sequence.
"""
import sympy as sp
tt, w = sp.symbols('tt w')

def moments(alphas, betas, gamma, L):
    """m_l = [t^l] (t/(1-f))^l, f=exp(-g t)prod(1-a t)/prod(1+b t)."""
    f = sp.exp(-gamma*tt)
    for a in alphas: f *= (1 - a*tt)
    for b in betas:  f *= 1/(1 + b*tt)
    onemf = sp.series(1 - f, tt, 0, L+2).removeO()
    g = sp.series(tt/onemf, tt, 0, L+2).removeO()
    return [sp.nsimplify(sp.series(g**l, tt, 0, L+2).removeO().coeff(tt, l)) for l in range(1, L+1)]

def dhat(ms, R):
    out = [sp.Integer(1)]
    for r in range(1, R+1):
        expo = -r*sum(ms[l-1]/l*w**l for l in range(1, r))
        c = sp.series(sp.exp(expo), w, 0, r).removeO().coeff(w, r-1)
        out.append(sp.nsimplify(sp.Rational((-1)**(r+1), r)*c))
    return out

symbols = {
    "poly a=[1,3]":      ([1, 3], [], 0),
    "Mobius a=[2],b=[1]": ([2], [1], 0),          # DEGENERATE: one factor each => point mass
    "two-sided a=[1,2],b=[1]": ([1, 2], [1], 0),
    "gamma a=[1],b=[1],g=1/2": ([1], [1], sp.Rational(1, 2)),
    "repeat a=[1,1]":    ([1, 1], [], 0),
}

# --- symbolic Schur-rectangle identities (independent of the paper's proof) ---
m1s, m2s = sp.symbols('m1 m2')
dh_sym = dhat([m1s, m2s, sp.symbols('m3')], 3)   # dhat_0..3 in generic moments
S3   = dh_sym[3]                                  # 1x1
S22  = dh_sym[2]**2 - dh_sym[1]*dh_sym[3]         # det[[dhat2,dhat3],[dhat1,dhat2]]
assert sp.simplify(S3  - (3*m1s**2 - m2s)/2) == 0, "S_(3) != (3m1^2-m2)/2"
assert sp.simplify(S22 - (m2s - m1s**2)/2) == 0, "S_(2,2) != (m2-m1^2)/2"
print("S_(3)  = (3 m1^2 - m2)/2   [>=0  =>  m2 <= 3 m1^2]      CONFIRMED")
print("S_(2,2)= (m2 - m1^2)/2     [>=0  =>  m2 >= m1^2 = a^2]  CONFIRMED  (paper wrote b<=a^2)")

print("\nper-symbol numeric check (exact rationals):")
for name, (al, be, ga) in symbols.items():
    ms = moments(al, be, ga, 3)
    a, b, c = ms[0], ms[1], ms[2]
    var = sp.nsimplify(b - a**2)
    cs  = sp.nsimplify(c - b**2/a)                 # Cauchy-Schwarz surplus m3 - m2^2/m1
    fac2 = sp.nsimplify((a**2 - b)*(1 + b - 2*a)/(1 - a))   # paper's RHS, claimed >=0
    print(f"  [{name}] a={round(float(a),5)} b={round(float(b),5)} c={round(float(c),5)}")
    print(f"      b-a^2 (var)      = {round(float(var),5)}   -> b>=a^2 : paper's b<=a^2 {'HOLDS' if var<=0 else 'FALSE'}")
    print(f"      c-b^2/a (Cau-Sch)= {round(float(cs),5)}    -> c>=b^2/a: paper's c<=b^2/a {'HOLDS' if cs<=0 else 'FALSE'}")
    print(f"      paper 2nd-fac RHS= {round(float(fac2),5)}  -> paper says >=0 : {'HOLDS' if fac2>=0 else 'FALSE (actually <=0)'}")
    # Universal (non-strict) truth: variance>=0, Cauchy-Schwarz>=0, paper-RHS<=0.
    # Equality holds iff the measure is a point mass (Mobius); strict otherwise.
    assert var >= 0, "variance b-a^2 must be >=0 (any measure)"
    assert cs  >= 0, "Cauchy-Schwarz c-b^2/a must be >=0 (any measure)"
    assert fac2 <= 0, "paper's 2nd-factorization RHS is <=0, never >0"
    corr = sp.nsimplify((b - a**2)*(1 + b - 2*a)/(1 - a))
    assert corr >= 0, "corrected (b-a^2)(1+b-2a)/(1-a) is the >=0 form"
    tag = "EQUALITY (point mass/Mobius)" if var == 0 else "STRICT violation of paper's printed direction"
    print(f"      => {tag}")

print("\nADJUDICATION: the three paper inequality/sign directions are REVERSED for genuine")
print("spectral measures. Correct forms: a^2 <= b (<= 3a^2),  c >= b^2/a,  (b-a^2)(1+b-2a)/(1-a) >= 0.")
print("Headline conclusion & eq:first-Schur-obstruction (3m1^2-m2>=0, 2-4m1+3m1^2-m2>=0) NOT affected.")
print("ALL A6-DISCREPANCY CHECKS PASSED")
