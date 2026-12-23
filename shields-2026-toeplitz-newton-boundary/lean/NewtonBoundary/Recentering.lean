/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.Profile
import Shields.Analysis.Complex.CircleDeformation

/-!
# `eq:appNF-translation` at repeated roots

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, appendix A (`app:Newton-proof`),
the recentering identity `eq:appNF-translation` of `lem:appNF-collision`, without the
distinct-root hypothesis `Profile.Jk_translate` carries.

The obstruction is that recentering moves the **center** of the contour: the translate of a
circle about the origin is a circle about `-α`, and Mathlib's Cauchy theorem for an annulus
requires the two circles to be concentric.  Three ingredients remove it.

* `circleIntegral_comp_sub_const` — translating the variable translates the center, from the
  definition of `circleMap` alone, since the derivative factor `Rie^{iθ}` does not see the center.
* `exists_rootSeq` — a nonzero complex polynomial is its leading coefficient times a product of
  `natDegree` linear factors indexed by `ℕ`, built by peeling one root at a time.  This is what
  puts `H/P` into the shape `h/∏_{i<k}(z - a_i)` that
  `Shields.circleIntegral_prod_indep_of_lt` moves between circles of **different centers**.
* `profileIntegrand_translate`, already unconditional, applied **before** the integrand is
  separated.  Separating first would be wrong: expanding `Δ(z)²` puts a monomial `z^m` in front
  of each factor, and `z^m` is not translation covariant, while the full integrand is.

## Main results

* `Jk_translate_rootsInside` — `eq:appNF-translation` for every pair of admissible circles,
  repeated roots included.
* `Jk_eq_zero_iff_translate_rootsInside` — the invariance of the zero set that the paper uses it
  for, likewise unconditional.

Sorry-free.
-/

open scoped Real BigOperators
open Complex MeasureTheory Set Polynomial Metric

namespace NewtonBoundary

/-! ## Translating the variable translates the center -/

/-- `∮_{C(c,R)} f(z-α)\,dz = ∮_{C(c-α,R)} f(w)\,dw`.  The derivative factor `Rie^{iθ}` of
`circleMap` does not depend on the center, so this is an equality of integrands. -/
theorem circleIntegral_comp_sub_const (f : ℂ → ℂ) (c α : ℂ) (R : ℝ) :
    (∮ z in C(c, R), f (z - α)) = ∮ w in C(c - α, R), f w := by
  simp only [circleIntegral, deriv_circleMap]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hmap : circleMap c R θ - α = circleMap (c - α) R θ := by
    simp only [circleMap]
    ring
  rw [hmap]

/-! ## A polynomial as a product of linear factors indexed by `ℕ` -/

/-- **A nonzero complex polynomial factors into `natDegree` linear factors**, indexed by `ℕ` and
constant past the degree.  Peeling one root at a time keeps the indexing on `Finset.range` and
needs no multiset-to-list bridge; repeated roots appear repeatedly, as they must. -/
theorem exists_rootSeq : ∀ (n : ℕ) (P : ℂ[X]), P.natDegree = n → P ≠ 0 → ∀ c : ℂ,
    ∃ a : ℕ → ℂ, (∀ i, i < n → P.eval (a i) = 0) ∧ (∀ i, n ≤ i → a i = c) ∧
      ∀ z, P.eval z = P.leadingCoeff * ∏ i ∈ Finset.range n, (z - a i) := by
  intro n
  induction n with
  | zero =>
    intro P hdeg _ c
    refine ⟨fun _ => c, by omega, fun _ _ => rfl, fun z => ?_⟩
    have h1 : P.eval z = P.coeff 0 := by
      conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
      simp
    have h2 : P.leadingCoeff = P.coeff 0 := by rw [Polynomial.leadingCoeff, hdeg]
    simp [h1, h2]
  | succ n ih =>
    intro P hdeg hP c
    have hdegpos : 0 < P.degree := by
      rw [Polynomial.degree_eq_natDegree hP, hdeg]
      exact_mod_cast Nat.succ_pos n
    obtain ⟨r, hr⟩ := Complex.exists_root hdegpos
    obtain ⟨Q, hQfac⟩ := (Polynomial.dvd_iff_isRoot.mpr hr)
    have hQ0 : Q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hQfac
      exact hP hQfac
    have hXne : (X - C r : ℂ[X]) ≠ 0 := X_sub_C_ne_zero r
    have hdegQ : Q.natDegree = n := by
      have hmul := Polynomial.natDegree_mul hXne hQ0
      rw [← hQfac, hdeg, Polynomial.natDegree_X_sub_C] at hmul
      omega
    have hlc : P.leadingCoeff = Q.leadingCoeff := by
      rw [hQfac, Polynomial.leadingCoeff_mul, (Polynomial.monic_X_sub_C r).leadingCoeff, one_mul]
    have hev : ∀ z : ℂ, P.eval z = (z - r) * Q.eval z := by
      intro z
      rw [hQfac]
      simp
    obtain ⟨a', ha'root, ha'c, ha'prod⟩ := ih Q hdegQ hQ0 c
    refine ⟨fun i => if i = n then r else a' i, ?_, ?_, ?_⟩
    · intro i hi
      by_cases hin : i = n
      · simpa [hin] using hr
      · have hlt : i < n := by omega
        simp only [ite_eq_right hin]
        rw [hev, ha'root i hlt, mul_zero]
    · intro i hi
      have hin : i ≠ n := by omega
      simp only [ite_eq_right hin]
      exact ha'c i (by omega)
    · intro z
      have hcongr : ∏ i ∈ Finset.range (n + 1), (z - if i = n then r else a' i)
          = (∏ i ∈ Finset.range n, (z - a' i)) * (z - r) := by
        rw [Finset.prod_range_succ, ite_eq_left rfl]
        congr 1
        exact Finset.prod_congr rfl fun i hi => by
          rw [ite_eq_right (Finset.mem_range.mp hi).ne]
      change P.eval z
        = P.leadingCoeff * ∏ i ∈ Finset.range (n + 1), (z - if i = n then r else a' i)
      rw [hcongr, hev z, ha'prod z, hlc]
      ring

/-! ## The recentering identity -/

/-- The translated one-variable factor `(z-α)^m e^{z-α}G(z-α)/Q(z-α)` is continuous on the
polycircle whenever `Q(\cdot-α)` has all its roots strictly inside. -/
theorem continuousOn_translated_monomial_prod {G Q : ℂ[X]} {k : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {α : ℂ} (hQ : RootsInside (Q.comp (X - C α)) ρ) (e : Fin k → ℕ) :
    ContinuousOn (fun t : Fin k → ℂ => ∏ a, ((t a - α) ^ e a *
      (Complex.exp (t a - α) * G.eval (t a - α) / Q.eval (t a - α)))) (polyCircle k ρ) := by
  refine continuousOn_finsetProd _ fun a _ => ?_
  have hbase : ContinuousOn (fun t : Fin k → ℂ => t a - α) (polyCircle k ρ) :=
    ((continuous_apply a).continuousOn).sub continuousOn_const
  refine (hbase.pow _).mul (ContinuousOn.div ?_ ?_ ?_)
  · exact (Complex.continuous_exp.continuousOn.comp hbase (fun _ _ => mem_univ _)).mul
      ((Polynomial.continuous G).continuousOn.comp hbase (fun _ _ => mem_univ _))
  · exact (Polynomial.continuous Q).continuousOn.comp hbase (fun _ _ => mem_univ _)
  · intro t ht
    rw [← eval_comp_sub_C]
    exact eval_ne_zero_of_mem_polyCircle hρ hQ ht a

/-- **One translated factor moves between circles of different centers.**  With `Q ≠ 0` and both
circles enclosing every root of the relevant polynomial, `∮_{C(0,ρ)}(z-α)^m e^{z-α}G(z-α)/Q(z-α)`
equals `∮_{C(0,ρ')} w^m e^w G(w)/Q(w)`.  Writing `Q = \mathrm{lc}(Q)∏(w - a_i)` puts the
integrand in the shape `Shields.circleIntegral_prod_indep_of_lt` moves. -/
theorem circleIntegral_translated_monomial {G Q : ℂ[X]} (hQ : Q ≠ 0) {α : ℂ} {ρ ρ' : ℝ}
    (hρ : 0 < ρ) (hρ' : 0 < ρ') (h : RootsInside (Q.comp (X - C α)) ρ)
    (h' : RootsInside Q ρ') (m : ℕ) :
    (∮ z in C((0 : ℂ), ρ), (z - α) ^ m * (Complex.exp (z - α) * G.eval (z - α)
        / Q.eval (z - α)))
      = ∮ w in C((0 : ℂ), ρ'), w ^ m * (Complex.exp w * G.eval w / Q.eval w) := by
  classical
  obtain ⟨a, haroot, -, haprod⟩ := exists_rootSeq Q.natDegree Q rfl hQ 0
  -- Put the integrand in the shape `g/∏(w - a i)`, with `g` entire.
  have hsplit : ∀ w : ℂ, w ^ m * (Complex.exp w * G.eval w / Q.eval w)
      = (w ^ m * (Complex.exp w * G.eval w) / Q.leadingCoeff)
        / ∏ i ∈ Finset.range Q.natDegree, (w - a i) := by
    intro w
    rw [haprod w, ← mul_div_assoc, div_div]
  have hgan : AnalyticOnNhd ℂ
      (fun w : ℂ => w ^ m * (Complex.exp w * G.eval w) / Q.leadingCoeff) univ := by
    refine (Differentiable.differentiableOn ?_).analyticOnNhd isOpen_univ
    exact fun w => (((differentiable_pow m) w).mul
      ((Complex.differentiable_exp w).mul ((Polynomial.differentiable G) w))).div_const _
  -- Every node lies inside both circles: inside `C(-α,ρ)` because `a i + α` is a root of the
  -- composed polynomial, and inside `C(0,ρ')` because `a i` is a root of `Q`.
  have hn₁ : ∀ i < Q.natDegree, a i ∈ ball (-α) ρ := by
    intro i hi
    have hroot : (Q.comp (X - C α)).eval (a i + α) = 0 := by
      rw [eval_comp_sub_C, add_sub_cancel_right]
      exact haroot i hi
    have hlt := h _ hroot
    rw [mem_ball, dist_eq_norm, sub_neg_eq_add]
    exact hlt
  have hn₂ : ∀ i < Q.natDegree, a i ∈ ball (0 : ℂ) ρ' := by
    intro i hi
    rw [mem_ball, dist_zero_right]
    exact h' _ (haroot i hi)
  -- Translate the first contour, then move it.
  calc (∮ z in C((0 : ℂ), ρ), (z - α) ^ m * (Complex.exp (z - α) * G.eval (z - α)
          / Q.eval (z - α)))
      = ∮ w in C((0 : ℂ) - α, ρ), w ^ m * (Complex.exp w * G.eval w / Q.eval w) :=
        circleIntegral_comp_sub_const
          (fun w => w ^ m * (Complex.exp w * G.eval w / Q.eval w)) 0 α ρ
    _ = ∮ w in C(-α, ρ), (w ^ m * (Complex.exp w * G.eval w) / Q.leadingCoeff)
          / ∏ i ∈ Finset.range Q.natDegree, (w - a i) := by
        rw [zero_sub]
        simp only [hsplit]
    _ = ∮ w in C((0 : ℂ), ρ'), (w ^ m * (Complex.exp w * G.eval w) / Q.leadingCoeff)
          / ∏ i ∈ Finset.range Q.natDegree, (w - a i) :=
        Shields.circleIntegral_prod_indep_of_lt isOpen_univ hgan Q.natDegree a hρ hρ'
          (subset_univ _) (subset_univ _) hn₁ hn₂
    _ = ∮ w in C((0 : ℂ), ρ'), w ^ m * (Complex.exp w * G.eval w / Q.eval w) := by
        simp only [hsplit]

set_option maxHeartbeats 1000000 in
-- The `calc` chain rewrites a `k`-fold product of translated factors under two circle
-- integrals, and each step re-elaborates the whole product; it exceeds the default budget.
/-- **`eq:appNF-translation` without the distinct-root hypothesis.**  `𝒥_k(G(\cdot-α),
Q(\cdot-α)) = e^{kα}𝒥_k(G,Q)`, each profile taken on any circle enclosing its own roots, for
every nonzero `Q` — repeated roots included. -/
theorem Jk_translate_rootsInside {G Q : ℂ[X]} (hQ : Q ≠ 0) (α : ℂ) {k : ℕ} {ρ ρ' : ℝ}
    (hρ : 0 < ρ) (hρ' : 0 < ρ') (h : RootsInside (Q.comp (X - C α)) ρ)
    (h' : RootsInside Q ρ') :
    Jk (G.comp (X - C α)) (Q.comp (X - C α)) k ρ = Complex.exp (k * α) * Jk G Q k ρ' := by
  classical
  have hstep : circleIntegralPow k ρ (profileIntegrand (G.comp (X - C α)) (Q.comp (X - C α)) k)
      = Complex.exp (k * α) * circleIntegralPow k ρ' (profileIntegrand G Q k) := by
    have h1 : circleIntegralPow k ρ (profileIntegrand (G.comp (X - C α)) (Q.comp (X - C α)) k)
        = Complex.exp (k * α) *
          circleIntegralPow k ρ (fun t => ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
            ((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ) *
              ∏ a, ((t a - α) ^ ((p.1 a : ℕ) + (p.2 a : ℕ)) *
                (Complex.exp (t a - α) * G.eval (t a - α) / Q.eval (t a - α)))) := by
      rw [← circleIntegralPow_const_mul]
      refine circleIntegralPow_congr fun t _ => ?_
      rw [profileIntegrand_translate G Q α k t, profileIntegrand_eq_sum (H := G) (P := Q)]
    rw [h1, circleIntegralPow_finset_sum _ _ (fun p _ =>
      (CircleIntegrablePow.of_continuousOn
        (continuousOn_translated_monomial_prod hρ h
          (fun a => (p.1 a : ℕ) + (p.2 a : ℕ)))).const_mul _)]
    rw [circleIntegralPow_profileIntegrand_eq hρ' h']
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [circleIntegralPow_const_mul, circleIntegralPow_prod (k := k) ρ
      (fun a z => (z - α) ^ ((p.1 a : ℕ) + (p.2 a : ℕ)) *
        (Complex.exp (z - α) * G.eval (z - α) / Q.eval (z - α)))]
    refine congrArg _ (Finset.prod_congr rfl fun a _ => ?_)
    exact circleIntegral_translated_monomial hQ hρ hρ' h h' _
  rw [Jk, Jk, hstep]
  ring

/-- The zero set of the profile is unmoved by recentering, for every nonzero denominator.  This
is the form in which `eq:appNF-translation` is used: `r_eff` is a translation invariant. -/
theorem Jk_eq_zero_iff_translate_rootsInside {G Q : ℂ[X]} (hQ : Q ≠ 0) (α : ℂ) {k : ℕ} {ρ ρ' : ℝ}
    (hρ : 0 < ρ) (hρ' : 0 < ρ') (h : RootsInside (Q.comp (X - C α)) ρ)
    (h' : RootsInside Q ρ') :
    Jk (G.comp (X - C α)) (Q.comp (X - C α)) k ρ = 0 ↔ Jk G Q k ρ' = 0 := by
  rw [Jk_translate_rootsInside hQ α hρ hρ' h h', mul_eq_zero]
  simp [Complex.exp_ne_zero]

end NewtonBoundary
