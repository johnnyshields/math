r"""Paper section 3 (Hook-Schur positivity and survival of exterior rank) -- sec:hook.

cor:joint-minors: joint positivity of the
transposed pair of rectangular hook minors, and its consumption in Section 5.

Joint positivity of the transposed pair of rectangular hook minors.

Checks, for a grid of rational Schoenberg-Edrei symbols

    D(z) = e^{gamma z} prod_i (1 + alpha_i z) / prod_j (1 - beta_j z),

with a = #alpha, b = #beta, r = min(a,b), R = max(a,b), and

    Delta_{n,k} = det [ d_{k+j-i} ]_{i,j=0}^{n-1},

the following three statements against directly computed minors:

  (H)  Delta_{n,k} > 0  <=>  gamma > 0 or k <= a or n <= b        (thm:hook)
  (J1) Delta_{n,k} > 0 and Delta_{k,n} > 0
         <=> (gamma>0 or k<=a or n<=b) and (gamma>0 or n<=a or k<=b)
  (J2) Delta_{n,k} > 0 and Delta_{k,n} > 0
         <=> gamma > 0 or max(n,k) <= R or min(n,k) <= r          (cor:joint-minors)

Also confirms nonnegativity of every minor (PF_infty) and that (J1) <=> (J2)
as Boolean predicates over the same grid.
"""

import sympy as sp

z = sp.symbols('z')


def d_coeffs(alphas, betas, gamma, N):
    """d_0..d_N of D(z) = e^{gamma z} prod(1+alpha_i z) / prod(1-beta_j z)."""
    num = sp.Integer(1)
    for a in alphas:
        num = sp.expand(num * (1 + a * z))
    ser = sp.Poly(num, z).all_coeffs()[::-1]          # ascending
    ser = ser + [sp.Integer(0)] * (N + 1 - len(ser))
    ser = ser[:N + 1]

    # multiply by 1/prod(1 - beta_j z), one factor at a time (geometric series)
    for b in betas:
        out = [sp.Integer(0)] * (N + 1)
        for m in range(N + 1):
            s = sp.Integer(0)
            for i in range(m + 1):
                s += ser[i] * b ** (m - i)
            out[m] = sp.expand(s)
        ser = out

    # multiply by e^{gamma z}
    if gamma != 0:
        out = [sp.Integer(0)] * (N + 1)
        for m in range(N + 1):
            s = sp.Integer(0)
            for i in range(m + 1):
                s += ser[i] * gamma ** (m - i) / sp.factorial(m - i)
            out[m] = sp.expand(s)
        ser = out

    assert ser[0] == 1, ser[0]
    return ser


def Delta(dd, n, k):
    """det [ d_{k+j-i} ]_{i,j=0}^{n-1}, with d_m = 0 for m < 0."""
    def dm(m):
        return dd[m] if 0 <= m < len(dd) else sp.Integer(0)
    M = sp.Matrix(n, n, lambda i, j: dm(k + j - i))
    return sp.nsimplify(sp.expand(M.det()))


CASES = [
    # (name, alphas, betas, gamma)
    ("D=1                 a=0 b=0 g=0", [], [], sp.Integer(0)),
    ("(1+z)^3             a=3 b=0 g=0", [sp.Integer(1)] * 3, [], sp.Integer(0)),
    ("one-sided num       a=4 b=0 g=0", [sp.Rational(1), sp.Rational(2),
                                         sp.Rational(3), sp.Rational(5)], [],
     sp.Integer(0)),
    ("one-sided den       a=0 b=2 g=0", [], [sp.Rational(3), sp.Rational(5)],
     sp.Integer(0)),
    ("one-sided den       a=0 b=3 g=0", [], [sp.Rational(1), sp.Rational(2),
                                             sp.Rational(7)], sp.Integer(0)),
    ("two-sided a>b       a=3 b=1 g=0", [sp.Rational(1), sp.Rational(2),
                                         sp.Rational(5)], [sp.Rational(3)],
     sp.Integer(0)),
    ("two-sided b>a       a=1 b=3 g=0", [sp.Rational(2)],
     [sp.Rational(1), sp.Rational(3), sp.Rational(7)], sp.Integer(0)),
    ("two-sided a>b       a=4 b=2 g=0", [sp.Rational(1), sp.Rational(2),
                                         sp.Rational(3), sp.Rational(5)],
     [sp.Rational(7), sp.Rational(11)], sp.Integer(0)),
    ("two-sided b>a       a=2 b=4 g=0", [sp.Rational(7), sp.Rational(11)],
     [sp.Rational(1), sp.Rational(2), sp.Rational(3), sp.Rational(5)],
     sp.Integer(0)),
    ("balanced            a=2 b=2 g=0", [sp.Rational(1), sp.Rational(2)],
     [sp.Rational(3), sp.Rational(5)], sp.Integer(0)),
    ("balanced            a=3 b=3 g=0", [sp.Rational(1), sp.Rational(2),
                                         sp.Rational(3)],
     [sp.Rational(1), sp.Rational(1), sp.Rational(5)], sp.Integer(0)),
    ("repeated params     a=2 b=3 g=0", [sp.Rational(2), sp.Rational(2)],
     [sp.Rational(3), sp.Rational(3), sp.Rational(3)], sp.Integer(0)),
    ("Plancherel only     a=0 b=0 g>0", [], [], sp.Integer(1)),
    ("Plancherel + rat    a=1 b=1 g>0", [sp.Rational(2)], [sp.Rational(3)],
     sp.Rational(1, 2)),
    ("Plancherel + num    a=3 b=0 g>0", [sp.Rational(1), sp.Rational(2),
                                         sp.Rational(3)], [], sp.Rational(1, 3)),
]

NMAX = 6
fail = 0
tested = 0
j1_j2_disagree = 0

for name, alphas, betas, gamma in CASES:
    a, b = len(alphas), len(betas)
    r, R = min(a, b), max(a, b)
    dd = d_coeffs(alphas, betas, gamma, 2 * NMAX + 2)
    bad = []
    for n in range(1, NMAX + 1):
        for k in range(1, NMAX + 1):
            Dnk = Delta(dd, n, k)
            Dkn = Delta(dd, k, n)
            assert Dnk >= 0 and Dkn >= 0, (name, n, k, Dnk, Dkn)

            hook_nk = (gamma > 0) or (k <= a) or (n <= b)
            hook_kn = (gamma > 0) or (n <= a) or (k <= b)
            joint_direct = (Dnk > 0) and (Dkn > 0)
            j1 = hook_nk and hook_kn
            j2 = (gamma > 0) or (max(n, k) <= R) or (min(n, k) <= r)

            tested += 1
            if (Dnk > 0) != hook_nk:
                bad.append(("H(n,k)", n, k, Dnk, hook_nk))
            if (Dkn > 0) != hook_kn:
                bad.append(("H(k,n)", n, k, Dkn, hook_kn))
            if joint_direct != j1:
                bad.append(("J1", n, k, joint_direct, j1))
            if joint_direct != j2:
                bad.append(("J2", n, k, joint_direct, j2))
            if j1 != j2:
                j1_j2_disagree += 1
    status = "OK" if not bad else "FAIL"
    print(f"{name}   r={r} R={R}   {status}")
    for row in bad:
        print("    ", row)
        fail += 1

print()
print(f"grid cells tested: {tested}   (n,k in 1..{NMAX})")
print(f"(J1) vs (J2) Boolean disagreements: {j1_j2_disagree}")
assert j1_j2_disagree == 0
assert fail == 0, f"{fail} mismatches"

# --- the counterexample that forced the second hypothesis -------------------
dd = d_coeffs([sp.Integer(1)] * 3, [], sp.Integer(0), 20)   # (1+z)^3
D53, D35 = Delta(dd, 5, 3), Delta(dd, 3, 5)
print()
print("counterexample D=(1+z)^3, a=3, b=0, r=0, R=3:")
print(f"  Delta_{{5,3}} = {D53}   Delta_{{3,5}} = {D35}")
print(f"  cor:joint-minors predicate at (5,3): "
      f"max(5,3)={max(5,3)}<=R={3}? {max(5,3)<=3};  min(5,3)={min(5,3)}<=r={0}? "
      f"{min(5,3)<=0}  -> joint FALSE")
assert D53 > 0 and D35 == 0

# --- nonrational: both minors automatic ------------------------------------
print()
print("nonrational check (gamma>0 or a=inf or b=inf => joint predicate true):")
for (nm, al, be, ga) in [("gamma>0", [sp.Rational(2)], [sp.Rational(3)],
                          sp.Rational(1, 2))]:
    dd = d_coeffs(al, be, ga, 2 * NMAX + 2)
    ok = all(Delta(dd, n, k) > 0 and Delta(dd, k, n) > 0
             for n in range(1, NMAX + 1) for k in range(1, NMAX + 1))
    print(f"  {nm}: all pairs strictly positive on the grid: {ok}")
    assert ok
# a = infinity is exercised structurally: as a grows the predicate
# max(n,k) <= R absorbs the whole grid.
for A in range(1, 9):
    al = [sp.Rational(1, i + 1) for i in range(A)]
    dd = d_coeffs(al, [sp.Rational(3)], sp.Integer(0), 2 * NMAX + 2)
    allpos = all(Delta(dd, n, k) > 0 and Delta(dd, k, n) > 0
                 for n in range(1, NMAX + 1) for k in range(1, NMAX + 1))
    pred = all(max(n, k) <= max(A, 1) or min(n, k) <= min(A, 1)
               for n in range(1, NMAX + 1) for k in range(1, NMAX + 1))
    assert allpos == pred, (A, allpos, pred)
    print(f"  a={A}, b=1: joint on whole grid = {allpos} (predicate {pred})")

# --- independent angle: pure Boolean sweep of the logical simplification ----
# (J1) <=> (J2) as predicates in (a, b, n, k), with no determinant involved.
bad_logic = 0
cells = 0
for a in range(0, 13):
    for b in range(0, 13):
        for n in range(1, 13):
            for k in range(1, 13):
                j1 = ((k <= a) or (n <= b)) and ((n <= a) or (k <= b))
                j2 = (max(n, k) <= max(a, b)) or (min(n, k) <= min(a, b))
                cells += 1
                if j1 != j2:
                    bad_logic += 1
                    if bad_logic <= 5:
                        print(f"  LOGIC MISMATCH a={a} b={b} n={n} k={k} "
                              f"J1={j1} J2={j2}")
print()
print(f"Boolean sweep (gamma=0): {cells} cells, mismatches: {bad_logic}")
assert bad_logic == 0

# infinite a or b: model a=infinity by float('inf')
inf = float('inf')
for a, b in [(inf, 0), (inf, 3), (0, inf), (3, inf), (inf, inf)]:
    for n in range(1, 13):
        for k in range(1, 13):
            j1 = ((k <= a) or (n <= b)) and ((n <= a) or (k <= b))
            j2 = (max(n, k) <= max(a, b)) or (min(n, k) <= min(a, b))
            assert j1 and j2, (a, b, n, k, j1, j2)
print("infinite a or b: joint predicate true on every (n,k) in 1..12 "
      "for (a,b) in {(inf,0),(inf,3),(0,inf),(3,inf),(inf,inf)}")

print()
print("ALL CHECKS PASSED")
