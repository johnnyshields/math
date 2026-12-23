-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/AlgIndepFrac.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/AlgIndepFrac.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/AlgIndepFrac.lean (dependency closure of the cell admission)
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Algebraic independence over a ring of fractions

If `y` is algebraically independent over a subalgebra `A` of a field `K`, it is algebraically
independent over every intermediate field `F` whose elements are quotients of elements of `A`.
Mathlib has `AlgebraicIndependent.sumElim_iff` for the adjoin of a subfamily, which is a
subalgebra, and no localization lemma; the transfer of `PosTransfer` needs coefficients in the
fraction field.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finset

theorem algebraicIndependent_of_fractions {ι K : Type*} [Field K] [Algebra ℚ K]
    (A : Subalgebra ℚ K) (F : IntermediateField ℚ K)
    (hAF : ∀ x ∈ F, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) (y : ι → K)
    (hy : AlgebraicIndependent A y) : AlgebraicIndependent F y := by
  classical
  rw [algebraicIndependent_iff_injective_aeval] at hy ⊢
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hne
  obtain ⟨m0, hm0⟩ := MvPolynomial.ne_zero_iff.1 hne
  have key : ∀ m ∈ p.support, ∃ a b : K, a ∈ A ∧ b ∈ A ∧ b ≠ 0 ∧ ((p.coeff m : F) : K) = a / b :=
    fun m _ => by
      obtain ⟨a, ha, b, hb, hb0, h⟩ := hAF ((p.coeff m : F) : K) (p.coeff m).2
      exact ⟨a, b, ha, hb, hb0, h⟩
  choose! a b ha hb hb0 hab using key
  set δ : K := ∏ m ∈ p.support, b m with hδ
  have hδ0 : δ ≠ 0 := Finset.prod_ne_zero_iff.2 fun m hm => hb0 m hm
  have hcl : ∀ m ∈ p.support, a m * ∏ m' ∈ p.support.erase m, b m' ∈ A := fun m hm =>
    A.mul_mem (ha m hm) (Subalgebra.prod_mem _ fun m' hm' => hb m' (Finset.mem_of_mem_erase hm'))
  have hcA : ∀ m, ∃ c : A, m ∈ p.support → (c : K) = a m * ∏ m' ∈ p.support.erase m, b m' :=
    fun m => by
      by_cases hm : m ∈ p.support
      · exact ⟨⟨_, hcl m hm⟩, fun _ => rfl⟩
      · exact ⟨0, fun h => absurd h hm⟩
  choose c hc using hcA
  have hcoef : ∀ m ∈ p.support, ((p.coeff m : F) : K) * δ =
      a m * ∏ m' ∈ p.support.erase m, b m' := by
    intro m hm
    rw [hab m hm, hδ, ← Finset.mul_prod_erase _ _ hm]
    field_simp [hb0 m hm]
  let p' : MvPolynomial ι A := ∑ m ∈ p.support, monomial m (c m)
  have hev : aeval y p' = δ * aeval y p := by
    conv_rhs => rw [p.as_sum]
    simp only [p', map_sum, aeval_monomial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have := hcoef m hm
    rw [← hc m hm] at this
    change ((c m : A) : K) * _ = δ * (((p.coeff m : F) : K) * _)
    rw [← this]; ring
  have h0 : p' = 0 := hy (by rw [hev, hp, mul_zero, map_zero])
  have hm0' : m0 ∈ p.support := MvPolynomial.mem_support_iff.2 hm0
  have hcm : c m0 = 0 := by
    have := congrArg (fun q : MvPolynomial ι A => q.coeff m0) h0
    simpa [p', MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hm0'] using this
  have h1 := hcoef m0 hm0'
  rw [← hc m0 hm0', hcm] at h1
  simp only [ZeroMemClass.coe_zero] at h1
  exact hm0 (by
    have : ((p.coeff m0 : F) : K) = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact h
      · exact absurd h hδ0
    exact_mod_cast this)

end SkewRibbonRecognition
