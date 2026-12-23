-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/DistinctLeadingProof.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/DistinctLeadingProof.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/DistinctLeadingProof.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.DistinctGenerators

/-!
# `lem:distinct-leading`

Formalizes `lem:distinct-leading` in `shields-2026-skew-ribbon-period.tex` (`app:aligned`)
(`distinct_leading : DistinctLeading`).

From the generator formula (`generator_formula`), a product of generators of total weight `w` has
initial form `ε^w Φ_{η₀}(ι_γ ·)` of its own core image and order `w r(U₀)`.  Every monomial of a
weighted-homogeneous `f` of weight `d` therefore contributes in the single degree `d r(U₀)`, and
the sum of those contributions is `ε^d Φ_{η₀}(ι_γ f)`, nonzero by triangular independence.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial

/-- The good-product property: a nonzero `u`, weighted homogeneous of weight `w`, whose image has
initial form `ε^w Ψ(u)` and order `w r`. -/
def GoodProduct (η η₀ : MarkedInner) (γ : Bool) (ε : ℤ) (r : ℕ) (u : Lambda) : Prop :=
  u ≠ 0 ∧ ∃ w : ℕ, IsWeightedHomogeneous (fun j : ℕ+ => (j : ℕ)) u w ∧
    inOrd (compositionMap η u) = (ε : Lambda) ^ w * compositionMap η₀ (carriedInvolution γ u) ∧
    ordLow (compositionMap η u) = w * r

theorem GoodProduct.mul {η η₀ : MarkedInner} (hη : η.IsLegal) {γ : Bool} {ε : ℤ} {r : ℕ}
    {u v : Lambda} (hu : GoodProduct η η₀ γ ε r u) (hv : GoodProduct η η₀ γ ε r v) :
    GoodProduct η η₀ γ ε r (u * v) := by
  obtain ⟨hu0, wu, hwu, hiu, hou⟩ := hu
  obtain ⟨hv0, wv, hwv, hiv, hov⟩ := hv
  have hΦu := compositionMap_ne_zero hη hu0
  have hΦv := compositionMap_ne_zero hη hv0
  refine ⟨mul_ne_zero hu0 hv0, wu + wv, hwu.mul hwv, ?_, ?_⟩
  · rw [map_mul, (inOrd_mul hΦu hΦv).1, hiu, hiv, map_mul, map_mul, pow_add]; ring
  · rw [map_mul, (inOrd_mul hΦu hΦv).2, hou, hov]; ring

theorem goodProduct_one {η η₀ : MarkedInner} {γ : Bool} {ε : ℤ} {r : ℕ} :
    GoodProduct η η₀ γ ε r 1 := by
  refine ⟨one_ne_zero, 0, isWeightedHomogeneous_one ℚ _, ?_, ?_⟩
  · rw [map_one, map_one, map_one, (inOrd_of_isHomogeneous (isHomogeneous_one ℕ+ ℚ)
      one_ne_zero).1]; simp
  · rw [map_one, (inOrd_of_isHomogeneous (isHomogeneous_one ℕ+ ℚ) one_ne_zero).2]; simp

/-- **`lem:distinct-leading`.** -/
theorem distinct_leading : DistinctLeading := by
  intro η η₀ γ hηn hη₀ hE hper _ _ hcore
  have hη := hηn.1
  obtain ⟨ε, hε, hgen⟩ := generator_formula γ hη hη₀ hE hper hcore
  set r := numRows η₀.E
  have hX : ∀ i : ℕ+, GoodProduct η η₀ γ ε r (X i) := by
    intro i
    obtain ⟨h1, h2⟩ := hgen i i.pos
    rw [hPos_pnat] at h1 h2
    exact ⟨X_ne_zero _, i, isWeightedHomogeneous_X ℚ _ _, h1, h2⟩
  have hmono : ∀ m : ℕ+ →₀ ℕ, GoodProduct η η₀ γ ε r (monomial m 1) := by
    intro m
    rw [monomial_eq, C_1, one_mul, Finsupp.prod]
    refine Finset.prod_induction _ _ (fun a b ha hb => ha.mul hη hb) goodProduct_one
      fun i _ => ?_
    induction m i with
    | zero => rw [pow_zero]; exact goodProduct_one
    | succ e ih => rw [pow_succ]; exact ih.mul hη (hX i)
  refine ⟨ε, hε, fun d f hf hfw => ?_⟩
  set Ψ := fun u => compositionMap η₀ (carriedInvolution γ u)
  -- each monomial of `f` contributes nothing below degree `d r`, and `ε^d Ψ` there
  have hm : ∀ m ∈ f.support,
      (∀ k < d * r, homogeneousComponent k (compositionMap η (monomial m 1)) = 0) ∧
      homogeneousComponent (d * r) (compositionMap η (monomial m 1)) =
        (ε : Lambda) ^ d * Ψ (monomial m 1) := by
    intro m hmf
    obtain ⟨hu0, w, hw, hin, hord⟩ := hmono m
    have hwd : w = d := by
      have hdm : Finsupp.weight (fun j : ℕ+ => (j : ℕ)) m = d := hfw (mem_support_iff.1 hmf)
      have hwm := isWeightedHomogeneous_monomial (fun j : ℕ+ => (j : ℕ)) m (1 : ℚ) hdm
      exact hw.inj_right hu0 hwm
    subst hwd
    refine ⟨fun k hk => homogeneousComponent_eq_zero_of_lt_ordLow (by rw [hord]; exact hk), ?_⟩
    rw [← hord]; exact hin
  have hf' : compositionMap η f =
      ∑ m ∈ f.support, f.coeff m • compositionMap η (monomial m 1) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]
  have hΨf : Ψ f = ∑ m ∈ f.support, f.coeff m • Ψ (monomial m 1) := by
    conv_lhs => rw [f.as_sum]
    simp only [Ψ, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← map_smul, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
  have hlow : ∀ k < d * r, homogeneousComponent k (compositionMap η f) = 0 := by
    intro k hk
    rw [hf', map_sum]
    refine Finset.sum_eq_zero fun m hmf => ?_
    rw [map_smul, (hm m hmf).1 k hk, smul_zero]
  have hat : homogeneousComponent (d * r) (compositionMap η f) = (ε : Lambda) ^ d * Ψ f := by
    rw [hf', map_sum, hΨf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hmf => ?_
    rw [map_smul, (hm m hmf).2, mul_smul_comm]
  have hne : (ε : Lambda) ^ d * Ψ f ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (sign_ne_zero hε))
      (fun h => hf (coreMap_injective hη₀ γ (h.trans (by simp))))
  have hord : ordLow (compositionMap η f) = d * r :=
    ordLow_eq_of_components hlow (by rw [hat]; exact hne)
  refine ⟨?_, hord⟩
  unfold inOrd; rw [hord, hat]

end SkewRibbonPeriod
