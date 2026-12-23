import EdreiClass.MixedTerm

/-!
# The mixed contour–residue term: its bound, and when it vanishes

Formalizes `shields-2026-edrei-spectral-classification.tex`, Appendix A
(`prop:app-local-extraction`, `eq:app-local-error`, `eq:app-packet-extraction`).

`MixedTerm.torusIntegral_andreief_factored` writes a mixed torus integral of the Andréief
integrand as a finite sum over pairs of permutations of products of one-variable circle
integrals.  Two consequences follow, and they are the two halves the error estimate of
`prop:app-local-extraction` needs.

* **A per-configuration bound.**  `norm_torusIntegral_andreief_le` bounds the whole term by
  `(k!)²` times the product of per-variable bounds on those circle integrals.  The exponent a
  variable carries is `σ(a) + τ(a) < 2k`, so a bound over that finite range suffices;
  `MixedTerm.norm_circleIntegral_factor_outer` supplies it on the outer contour and
  `MixedTerm.circleIntegral_factor_at_root` evaluates it exactly on a small circle.

* **The vanishing of a repeated residue root.**  `sum_signed_prod_eq_zero_of_repeat` is the
  step the proof of `prop:app-local-extraction` states as `Δ(t)²` vanishing when two variables
  coincide.  In the torus reading that reason does not apply, since two variables on the same
  small circle are distinct points.  In the *factored* reading it does, and this is what
  factoring bought: `circleIntegral_factor_at_root` collapses an inner variable to a point
  evaluation `j ↦ K ζ^j`, so two inner variables at the same root are two evaluations at the
  same `ζ`, exactly the paper's situation.  Concretely, transposing the two positions inside
  `σ` leaves every factor of the product unchanged — the exponents merely exchange partners and
  `ζ^x ζ^y` is symmetric — while flipping `sgn σ`, so the sum cancels in pairs.  The hypothesis
  is only that the two variables carry the *same* point evaluation, which is what "the same
  root" means after factoring.

`scripts/verify_lean_mixed_bound.py` checks the pairing cancellation summand by summand, the
per-configuration bound against direct quadrature, and that the vanishing fails when the two
inner variables sit at *different* roots — so the hypothesis is not idle.

Sorry-free.
-/

open scoped Real BigOperators
open Set Filter Topology MeasureTheory Complex

namespace EdreiClass.MixedBound

open EdreiClass.ResidueEval EdreiClass.MixedTerm

/-! ## A repeated residue root makes the term vanish -/

/-- **The `σ`-transposition cancels a repeated point evaluation.**  If two variables carry the
same one-variable factor `j ↦ K ζ^j` — which is what
`MixedTerm.circleIntegral_factor_at_root` makes of two variables on the same small circle about
the same root — then the signed sum over pairs of permutations vanishes.

This is the abstract form; the exponents enter only through `ζ^{x} ζ^{y} = ζ^{y} ζ^{x}`. -/
theorem sum_signed_prod_eq_zero_of_repeat {k : ℕ} {a b : Fin k} (hab : a ≠ b)
    (I : Fin k → ℕ → ℂ) {K ζ : ℂ}
    (hIa : ∀ j : ℕ, I a j = K * ζ ^ j) (hIb : ∀ j : ℕ, I b j = K * ζ ^ j) :
    ∑ q : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
        (((Equiv.Perm.sign q.1 : ℤ) : ℂ) * ((Equiv.Perm.sign q.2 : ℤ) : ℂ))
          * ∏ c, I c ((q.1 c : ℕ) + (q.2 c : ℕ)) = 0 := by
  classical
  have hbmem : b ∈ (Finset.univ : Finset (Fin k)).erase a :=
    Finset.mem_erase.mpr ⟨fun h => hab h.symm, Finset.mem_univ b⟩
  have hre : ∀ F : Fin k → ℂ,
      ∏ c, F c
        = F a * F b * ∏ c ∈ ((Finset.univ : Finset (Fin k)).erase a).erase b, F c := by
    intro F
    rw [← Finset.mul_prod_erase Finset.univ F (Finset.mem_univ a),
      ← Finset.mul_prod_erase _ F hbmem, mul_assoc]
  -- transposing `a` and `b` inside `σ` leaves the product unchanged
  have hprod : ∀ q : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
      (∏ c, I c ((((q.1 * Equiv.swap a b) c : Fin k) : ℕ) + ((q.2 c : Fin k) : ℕ)))
        = ∏ c, I c ((q.1 c : ℕ) + (q.2 c : ℕ)) := by
    intro q
    rw [hre, hre]
    congr 1
    · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
        hIa, hIb, pow_add]
      ring
    · refine Finset.prod_congr rfl fun c hc => ?_
      have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
      have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hca hcb]
  refine Finset.sum_involution (fun q _ => (q.1 * Equiv.swap a b, q.2)) ?_ ?_ ?_ ?_
  · intro q _
    have hsgn : ((Equiv.Perm.sign (q.1 * Equiv.swap a b) : ℤ) : ℂ)
        = -((Equiv.Perm.sign q.1 : ℤ) : ℂ) := by
      rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab]
      push_cast
      ring
    change _ + (((Equiv.Perm.sign (q.1 * Equiv.swap a b) : ℤ) : ℂ)
      * ((Equiv.Perm.sign q.2 : ℤ) : ℂ)) * _ = 0
    rw [hsgn, hprod q]
    ring
  · intro q _ _ h
    have h1 : q.1 * Equiv.swap a b = q.1 := congrArg Prod.fst h
    have h2 : (q.1 * Equiv.swap a b) a = q.1 a := by rw [h1]
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left] at h2
    exact hab (q.1.injective h2).symm
  · intro q _
    exact Finset.mem_univ _
  · intro q _
    simp [mul_assoc, Equiv.swap_mul_self]

/-- **`prop:app-local-extraction`'s distinctness step, at the Andréief integrand.**  A
configuration placing two variables on the same small circle about the same simple root
contributes nothing.  The two variables are distinct points of the contour, so `Δ(t)²` does not
vanish there; what vanishes is the integral, because after factoring each of the two variables
is evaluated at `ζ`. -/
theorem torusIntegral_andreief_eq_zero_of_repeat {k : ℕ} {p : ℂ} {A C : Polynomial ℂ} (m : ℤ)
    {c : Fin k → ℂ} {r : Fin k → ℝ} (hgood : GoodConfig p A C c r)
    {a b : Fin k} (hab : a ≠ b) {ζ : ℂ} {ε δ : ℝ}
    (hca : c a = ζ) (hcb : c b = ζ) (hra : r a = ε) (hrb : r b = ε)
    (hε : 0 < ε) (hεδ : ε < δ) (hζ0 : ζ ≠ 0)
    (hroot : (hpPoly p A C).eval ζ = 0) (hd0 : (hpPoly p A C).derivative.eval ζ ≠ 0)
    (hpunct : ∀ z ∈ Metric.ball ζ δ, z ≠ ζ → z ≠ 0 ∧ (hpPoly p A C).eval z ≠ 0) :
    (∯ t in T(c, r), vandermondeProd t ^ 2 * ∏ x, t x ^ m * pencilSymbol p A C (t x)) = 0 := by
  rw [torusIntegral_andreief_factored m hgood]
  refine sum_signed_prod_eq_zero_of_repeat hab
    (fun x j => ∮ z in C(c x, r x), kernelFactor p A C j m z)
    (K := 2 * π * I * (ζ ^ m * C.eval ζ / (hpPoly p A C).derivative.eval ζ)) (ζ := ζ)
    ?_ ?_
  · intro j
    rw [hca, hra, circleIntegral_factor_at_root j m hε hεδ hζ0 hroot hd0 hpunct]
    ring
  · intro j
    rw [hcb, hrb, circleIntegral_factor_at_root j m hε hεδ hζ0 hroot hd0 hpunct]
    ring

/-! ## The per-configuration bound -/

/-- **A mixed term is bounded by `(k!)²` times the product of its one-variable factors.**  The
exponent a variable carries is `σ(a) + τ(a) < 2k`, so the per-variable bound is only needed on
that finite range.  `MixedTerm.norm_circleIntegral_factor_outer` supplies it on the outer
contour, and `MixedTerm.circleIntegral_factor_at_root` evaluates it exactly on a small circle,
so the two together bound every configuration `eq:app-packet-extraction` reaches. -/
theorem norm_torusIntegral_andreief_le {k : ℕ} {p : ℂ} {A C : Polynomial ℂ} (m : ℤ)
    {c : Fin k → ℂ} {r : Fin k → ℝ} (hgood : GoodConfig p A C c r)
    {B : Fin k → ℝ}
    (hB : ∀ a : Fin k, ∀ j < 2 * k,
      ‖∮ z in C(c a, r a), kernelFactor p A C j m z‖ ≤ B a) :
    ‖∯ t in T(c, r), vandermondeProd t ^ 2 * ∏ a, t a ^ m * pencilSymbol p A C (t a)‖
      ≤ (Nat.factorial k : ℝ) ^ 2 * ∏ a, B a := by
  classical
  have hunit : ∀ u : ℤˣ, ‖((u : ℤ) : ℂ)‖ = 1 := by
    intro u
    rcases Int.units_eq_one_or u with h | h <;> simp [h]
  rw [torusIntegral_andreief_factored m hgood]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ q : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
      ‖(((Equiv.Perm.sign q.1 : ℤ) : ℂ) * ((Equiv.Perm.sign q.2 : ℤ) : ℂ))
          * ∏ a, ∮ z in C(c a, r a), kernelFactor p A C ((q.1 a : ℕ) + (q.2 a : ℕ)) m z‖
        ≤ ∏ a, B a := by
    intro q
    rw [norm_mul, norm_mul, hunit, hunit, one_mul, one_mul, norm_prod]
    refine Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) fun a _ => ?_
    refine hB a _ ?_
    have h1 := (q.1 a).isLt
    have h2 := (q.2 a).isLt
    omega
  calc ∑ q : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
        ‖(((Equiv.Perm.sign q.1 : ℤ) : ℂ) * ((Equiv.Perm.sign q.2 : ℤ) : ℂ))
          * ∏ a, ∮ z in C(c a, r a), kernelFactor p A C ((q.1 a : ℕ) + (q.2 a : ℕ)) m z‖
      ≤ ∑ _q : Equiv.Perm (Fin k) × Equiv.Perm (Fin k), ∏ a, B a :=
        Finset.sum_le_sum fun q _ => hterm q
    _ = (Nat.factorial k : ℝ) ^ 2 * ∏ a, B a := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
          Fintype.card_perm, Fintype.card_fin]
        push_cast
        ring

/-! ## Axiom-footprint guards -/

/-- info: 'EdreiClass.MixedBound.sum_signed_prod_eq_zero_of_repeat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_signed_prod_eq_zero_of_repeat

/-- info: 'EdreiClass.MixedBound.torusIntegral_andreief_eq_zero_of_repeat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms torusIntegral_andreief_eq_zero_of_repeat

/-- info: 'EdreiClass.MixedBound.norm_torusIntegral_andreief_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_torusIntegral_andreief_le

end EdreiClass.MixedBound
