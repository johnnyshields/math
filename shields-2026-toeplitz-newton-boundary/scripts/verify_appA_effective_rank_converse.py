r"""Paper appendix A (Finite Newton-face classification) -- lem:appNF-effective-rank.

The converse half, off the square-free locus.  The lemma asserts

    J_k  ==  0   <=>   r_eff < k,     r_eff = r - deg gcd(H_l, P_l)

with no hypothesis on the multiplicities.  The forward direction follows from
the moment functional L annihilating (P/gcd) and is checked in
verify_appA_effective_rank.py.  The converse cannot be run through the subset
expansion eq:appNF-residue-sum, which needs P_l to have distinct roots and so
says nothing on a nowhere-square-free stratum such as P_l = (z-l)^2.

Verified here is the confluent argument that replaces it.  Fix l^0 with

    P = prod_i (z - zeta_i)^{m_i},   h_i = ord_{zeta_i} H,   e_i = max(0, m_i-h_i),

so that G = H/P has a pole of order exactly e_i at zeta_i and r_eff = sum_i e_i.
The weighted scaling l -> l(sigma) of eq:appNF-weighted-scaling gives, with
c = e^sigma,

    J_k(l(sigma)) = c^{k(k-1)-k(r-1)+k nu} Phi_k(c),
    Phi_k(c) = det[ L_c(w^{s+t}) ]_{s,t=0}^{k-1},
    L_c(q)   = (1/2 pi i) oint q(w) e^{cw} G(w) dw.

STEP 1 (partial fractions + Leibniz).  With g_{i,l} the Laurent coefficients of
G at zeta_i and

    gamma_{i,j}(c) = sum_{l>j} g_{i,l} c^{l-1-j}/(l-1-j)!,
    v_{i,j}[s]     = binom(s,j) zeta_i^{s-j},

one has M := [L_c(w^{s+t})] = V Gamma V^T, where V = [V_1 ... V_d] is k x r_eff
with (V_i)[s,j] = v_{i,j}[s], and Gamma = diag(e^{c zeta_i} Gamma_i) with
(Gamma_i)_{j'j''} = gamma_{i,j'+j''}.  Each Gamma_i is anti-triangular with
constant anti-diagonal g_{i,e_i} != 0, so det Gamma_i = +- g_{i,e_i}^{e_i}.

STEP 2 (Cauchy-Binet twice).  det M = sum_{A,B} det V_[A] det Gamma_[A,B] det
V_[B], and block-diagonality of Gamma kills every pair whose per-block counts
disagree.  Hence

    Phi_k(c) = sum_{(k_i): sum k_i = k, 0 <= k_i <= e_i} e^{c sum_i k_i zeta_i} C_{(k)}(c).

For k > r_eff the index set is empty: this re-proves the forward direction.

STEP 3 (greedy dominance).  Choose psi with the numbers kappa_i = Re(e^{i psi}
zeta_i) pairwise distinct and let c = R e^{i psi}, R -> oo.  Maximizing sum
k_i kappa_i subject to 0 <= k_i <= e_i, sum k_i = k has the greedy multi-index
k^0 as its unique solution (exchange argument).

STEP 4 (the greedy coefficient is nonzero).  Writing S for the fully filled
blocks and i_* for the partially filled one, with q = k^0_{i_*} < e := e_{i_*},
the top-degree coefficient of C_{k^0}(c) -- degree q(e-q) -- is

    +- (det V_[A^0])^2 * prod_{i in S} g_{i,e_i}^{e_i} * g_{i_*,e}^q * D_{q,e-1},
    D_{q,N} := det[ 1/(N-s-t)! ]_{s,t=0}^{q-1},

because only A_* = B_* = {0,...,q-1} attains that degree.  det V_[A^0] is a
confluent Vandermonde (Hermite interpolation at distinct nodes: unisolvent), and

    D_{q,N} = (-1)^{q(q-1)/2} prod_{j<q} j! / prod_{s<q} (N-s)!     (STEP 5)

from 1/(N-s-t)! = binom(N-s,t) t!/(N-s)! and det[binom(N-s,t)] = Vandermonde.
Both are nonzero, so C_{k^0} != 0 and Phi_k != 0: the converse holds with NO
hypothesis on the multiplicities.

Every step is asserted below, on faces that are nowhere square-free.
"""

import itertools
from math import comb, factorial

import sympy as sp

FAILURES = []


def check(name, ok, detail=""):
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f"  {detail}" if detail else ""))
    if not ok:
        FAILURES.append(name)


w, cc, X = sp.symbols("w c X")

# ----------------------------------------------------------------- test faces
# Each face: (name, nodes zeta_i (distinct integers), multiplicities m_i in P,
# H as a sympy polynomial in w, the weight nu of H).  Nodes are integers so that
# e^{c zeta_i} = X^{zeta_i} is a monomial and coefficients C_{(k)}(c) can be read
# off exactly.  Every face here is NOWHERE square-free except F0, kept as a
# control.
FACES = [
    ("F0 square-free control  P=(w-1)(w-2)(w-3), H=1",
     [1, 2, 3], [1, 1, 1], sp.Integer(1), 0),
    ("F1 total confluence     P=(w-1)^2, H=1",
     [1], [2], sp.Integer(1), 0),
    ("F2 two double roots     P=(w-1)^2(w-2)^2, H=1",
     [1, 2], [2, 2], sp.Integer(1), 0),
    ("F3 gcd cuts a triple    P=(w-1)^3(w-2), H=(w-1)",
     [1, 2], [3, 1], w - 1, 1),
    ("F4 mixed 2+2+1          P=(w-1)^2(w-2)^2(w-3), H=1",
     [1, 2, 3], [2, 2, 1], sp.Integer(1), 0),
    ("F5 H kills everything   P=(w-1)^2, H=(w-1)^3",
     [1], [2], (w - 1) ** 3, 3),
    ("F6 canceling numerator P=(w-1)^2(w-3)^2, H=(w-2)",
     [1, 3], [2, 2], w - 2, 1),
]


def face_data(nodes, mults, H):
    """Return P, G, h_i, e_i, r, r_eff."""
    P = sp.prod([(w - z) ** m for z, m in zip(nodes, mults)])
    G = sp.cancel(H / P)
    hs, es = [], []
    for z, m in zip(nodes, mults):
        h = 0
        Hh = sp.Poly(H, w)
        while h <= m + 4 and sp.simplify(Hh.eval(z)) == 0:
            Hh = Hh.diff(w)
            h += 1
        hs.append(h)
        es.append(max(0, m - h))
    r = sum(mults)
    return P, G, hs, es, r, r - sum(min(m, h) for m, h in zip(mults, hs))


def laurent_g(G, zeta, e):
    """g_{i,l}, l = 1..e: coefficients of (w-zeta)^{-l} in G."""
    U = sp.simplify((w - zeta) ** e * G)
    out = {}
    for l in range(1, e + 1):
        nu = e - l
        out[l] = sp.simplify(sp.diff(U, w, nu).subs(w, zeta) / factorial(nu))
    return out


def gamma_poly(g, e, j):
    return sp.expand(sum(g[l] * cc ** (l - 1 - j) / factorial(l - 1 - j)
                         for l in range(j + 1, e + 1)))


def Vblock(zeta, e, k):
    """k x e matrix v_{i,j}[s] = binom(s,j) zeta^{s-j}."""
    rows = []
    for s in range(k):
        rows.append([sp.Integer(comb(s, j)) * (sp.Integer(zeta) ** (s - j) if j <= s
                                               else sp.Integer(0))
                     for j in range(e)])
    return sp.Matrix(rows)


def moments_residue(G, nodes, es, smax):
    """varpi_s(c) by direct residues, with e^{c zeta_i} written as X^{zeta_i}."""
    out = []
    for s in range(smax + 1):
        tot = sp.Integer(0)
        for z, e in zip(nodes, es):
            if e == 0:
                continue
            f = w ** s * sp.exp(cc * w) * G
            tot += sp.residue(f, w, z)
        tot = sp.expand(sp.simplify(tot))
        # rewrite exp(c*z) -> X**z
        for z in sorted(set(nodes), reverse=True):
            tot = tot.subs(sp.exp(cc * z), X ** z)
        out.append(sp.expand(tot))
    return out


def greedy(nodes, es, k):
    """Unique maximizer of sum k_i zeta_i, 0<=k_i<=e_i, sum k_i=k (nodes real)."""
    order = sorted(range(len(nodes)), key=lambda i: -nodes[i])
    kk = [0] * len(nodes)
    left = k
    for i in order:
        take = min(es[i], left)
        kk[i] = take
        left -= take
    assert left == 0
    return kk


def main():
    # ------------------------------------------------------------ STEP 5 first
    print("\nSTEP 5  D_{q,N} = det[1/(N-s-t)!] closed form and nonvanishing")
    for N in range(0, 9):
        for q in range(1, N + 2):
            M = sp.Matrix(q, q, lambda s, t: (sp.Rational(1, factorial(N - s - t))
                                              if N - s - t >= 0 else sp.Integer(0)))
            got = sp.together(M.det())
            pred = (sp.Integer(-1) ** (q * (q - 1) // 2)
                    * sp.prod([sp.Integer(factorial(j)) for j in range(q)])
                    / sp.prod([sp.Integer(factorial(N - s)) for s in range(q)]))
            ok = sp.simplify(got - pred) == 0 and got != 0
            if not ok or (q, N) in {(1, 1), (3, 3), (4, 5), (5, 8)}:
                check(f"q={q}, N={N}: D = {got}", ok, f"predicted {pred}")
            elif not ok:
                check(f"q={q}, N={N}", ok)
    check("D_{q,N} closed form on 0<=N<=8, 1<=q<=N+1", True)

    # ------------------------------------------------------- per-face machinery
    for name, nodes, mults, H, nu in FACES:
        P, G, hs, es, r, r_eff = face_data(nodes, mults, H)
        print(f"\n{name}")
        print(f"  nodes={nodes} m={mults} h={hs} e={es} r={r} r_eff={r_eff}")
        check("  r_eff = sum_i e_i", r_eff == sum(es), f"{r_eff} vs {sum(es)}")

        if r_eff == 0:
            for k in range(1, r + 1):
                mom = moments_residue(G, nodes, es, 2 * k - 2)
                Jk = sp.expand(sp.Matrix(k, k, lambda s, t: mom[s + t]).det())
                check(f"  r_eff=0: J_{k} == 0", Jk == 0, f"J={Jk}")
            continue

        kmax = min(r, r_eff + 1)
        mom = moments_residue(G, nodes, es, 2 * kmax - 2)

        for k in range(1, kmax + 1):
            M = sp.Matrix(k, k, lambda s, t: mom[s + t])

            # --- STEP 1: M = V Gamma V^T
            Vs, Gs = [], []
            for z, e in zip(nodes, es):
                if e == 0:
                    continue
                g = laurent_g(G, z, e)
                Vs.append(Vblock(z, e, k))
                Gi = sp.Matrix(e, e, lambda a, b: gamma_poly(g, e, a + b))
                Gs.append((z, e, g, Gi))
            V = sp.Matrix.hstack(*Vs)
            Gam = sp.zeros(sum(e for _, e, _, _ in Gs))
            off = 0
            for z, e, g, Gi in Gs:
                Gam[off:off + e, off:off + e] = (X ** z) * Gi
                off += e
            check(f"  k={k} STEP 1: M = V Gamma V^T",
                  sp.expand(M - V * Gam * V.T) == sp.zeros(k, k))

            for z, e, g, Gi in Gs:
                pred = sp.Integer(-1) ** (e * (e - 1) // 2) * g[e] ** e
                check(f"  k={k} STEP 1: det Gamma_(zeta={z}) = +-g_(e)^e",
                      sp.simplify(Gi.det() - pred) == 0,
                      f"det={sp.simplify(Gi.det())}")

            # --- STEP 2: support in X, and the k > r_eff vanishing
            Jk = sp.expand(M.det())
            adm = [kk for kk in itertools.product(*[range(e + 1) for e in es])
                   if sum(kk) == k and all(a <= b for a, b in zip(kk, es))]
            sums = sorted({sum(a * z for a, z in zip(kk, nodes)) for kk in adm})
            if k > r_eff:
                check(f"  k={k}>r_eff STEP 2: J_k == 0 identically", Jk == 0,
                      f"J={Jk}")
                continue
            check(f"  k={k} STEP 2: admissible multi-indices exist", bool(adm))
            pol = sp.Poly(Jk, X)
            got_sums = sorted(m[0] for m in pol.monoms())
            check(f"  k={k} STEP 2: X-support = admissible sums {sums}",
                  got_sums == sums, f"got {got_sums}")

            # --- STEP 3/4: greedy index and its top-degree coefficient
            kk0 = greedy(nodes, es, k)
            S0 = sum(a * z for a, z in zip(kk0, nodes))
            check(f"  k={k} STEP 3: greedy {kk0} maximizes the exponent",
                  S0 == max(sums), f"S0={S0} max={max(sums)}")
            uniq = [kk for kk in adm
                    if sum(a * z for a, z in zip(kk, nodes)) == S0]
            check(f"  k={k} STEP 3: greedy maximizer unique", len(uniq) == 1)

            C0 = sp.Poly(Jk, X).coeff_monomial(X ** S0)
            C0 = sp.expand(C0)
            check(f"  k={k} STEP 4: C_(k^0) not identically 0", C0 != 0)

            idx = [i for i in range(len(nodes)) if es[i] > 0]
            part = [i for i in idx if 0 < kk0[i] < es[i]]
            check(f"  k={k} STEP 4: at most one partially filled block",
                  len(part) <= 1)
            Sfull = [i for i in idx if kk0[i] == es[i]]
            q = 0 if not part else kk0[part[0]]
            e_star = es[part[0]] if part else None
            deg_pred = q * (e_star - q) if part else 0
            deg_got = sp.Poly(C0, cc).degree() if C0.has(cc) else 0
            check(f"  k={k} STEP 4: deg_c C_(k^0) = q(e-q) = {deg_pred}",
                  deg_got == deg_pred, f"got {deg_got}")

            # predicted leading coefficient
            cols, lead = [], sp.Integer(1)
            off = 0
            for i, (z, e) in enumerate(zip(nodes, es)):
                if e == 0:
                    continue
                g = laurent_g(G, z, e)
                if i in Sfull:
                    cols += list(range(off, off + e))
                    lead *= sp.Integer(-1) ** (e * (e - 1) // 2) * g[e] ** e
                elif part and i == part[0]:
                    cols += list(range(off, off + q))
                    N = e - 1
                    D = (sp.Integer(-1) ** (q * (q - 1) // 2)
                         * sp.prod([sp.Integer(factorial(j)) for j in range(q)])
                         / sp.prod([sp.Integer(factorial(N - s)) for s in range(q)]))
                    lead *= g[e] ** q * D
                off += e
            VA = V[:, cols]
            check(f"  k={k} STEP 4: det V_(A^0) != 0 (Hermite unisolvence)",
                  sp.simplify(VA.det()) != 0, f"det={sp.simplify(VA.det())}")
            pred_lead = sp.simplify(VA.det() ** 2 * lead)
            got_lead = sp.simplify(sp.Poly(C0, cc).coeff_monomial(cc ** deg_pred)
                                   if deg_pred else C0)
            check(f"  k={k} STEP 4: |leading coeff| matches the product formula",
                  sp.simplify(abs(pred_lead) - abs(got_lead)) == 0,
                  f"pred={pred_lead} got={got_lead}")

            # --- dominance, numerically along c = R (psi = 0)
            Phi = Jk.subs(X, sp.exp(cc))
            for R in (12, 18, 24):
                num = complex(sp.N(Phi.subs(cc, R), 40))
                den = complex(sp.N((sp.exp(cc * S0) * C0).subs(cc, R), 40))
                check(f"  k={k} dominance at c={R}: Phi/dominant -> 1",
                      abs(num / den - 1) < 0.02,
                      f"ratio={num/den:.6f}")

    # ------------- the scaling identity J_k(l(sigma)) = c^{...} Phi_k(c) itself
    print("\nscaling identity  J_k(l(sigma)) = c^{k(k-1)-k(r-1)+k nu} Phi_k(c)")
    lam = sp.symbols("lam")
    for label, Pfun, Hfun, r, nu, kk in [
        ("P=(z-l)^2(z-2l)^2, H=1",
         lambda L: (w - L) ** 2 * (w - 2 * L) ** 2, lambda L: sp.Integer(1), 4, 0,
         (1, 2, 3, 4)),
        ("P=(z-l)^3(z-2l), H=(z-l)",
         lambda L: (w - L) ** 3 * (w - 2 * L), lambda L: w - L, 4, 1, (1, 2, 3)),
    ]:
        for c0 in (2, 3):
            for k in kk:
                G1 = sp.cancel(Hfun(1) / Pfun(1))
                Gc = sp.cancel(Hfun(c0) / Pfun(c0))
                nodes1 = [1, 2]
                nodesc = [c0, 2 * c0]
                m1 = moments_residue(G1, nodes1, [2, 2], 2 * k - 2)
                mc = moments_residue(Gc, nodesc, [2, 2], 2 * k - 2)
                Phi = sp.expand(sp.Matrix(k, k, lambda s, t: m1[s + t]).det())
                Jk = sp.expand(sp.Matrix(k, k, lambda s, t: mc[s + t]).det())
                Phi = Phi.subs(X, sp.exp(cc)).subs(cc, c0)
                Jk = Jk.subs(X, sp.exp(cc)).subs(cc, 1)
                pref = sp.Integer(c0) ** (k * (k - 1) - k * (r - 1) + k * nu)
                check(f"  {label}, c={c0}, k={k}",
                      sp.simplify(Jk - pref * Phi) == 0)

    print()
    if FAILURES:
        raise AssertionError(f"{len(FAILURES)} FAILED: " + "; ".join(FAILURES[:8]))
    print("ALL CHECKS PASSED")
    print("=> the converse of lem:appNF-effective-rank holds with no hypothesis")
    print("   on the multiplicities: r_eff >= k  =>  J_k not== 0, via")
    print("   M = V Gamma V^T, Cauchy-Binet, greedy dominance, and the two")
    print("   nonvanishing factors det V_(A^0) (Hermite) and D_{q,N}.")


if __name__ == "__main__":
    main()
