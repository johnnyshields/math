/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.Data.Set.Finite.Lattice

/-!
# Independence from successive field extensions

Formalizes the successive recovery of independent coefficients used in
`sec:distinct` and `sec:reflection` of `shields-2026-skew-ribbon-thickening.tex`.
The coefficient fields may include all unselected letters; only the chosen
coordinates are introduced successively.
-/

namespace SkewRibbonThickening

open Set

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- A sequence is algebraically independent if each term is transcendental over the preceding
terms. Every polynomial relation is supported in a finite prefix. -/
theorem algebraicIndependent_of_prefix (y : ℕ → F)
    (h : ∀ n, Transcendental (Algebra.adjoin K (y '' Iio n)) (y n)) :
    AlgebraicIndependent K y := by
  have hprefix (n : ℕ) : AlgebraicIndepOn K y (Iio n) := by
    induction n with
    | zero =>
      rw [show Iio (0 : ℕ) = ∅ from Set.eq_empty_iff_forall_notMem.mpr (by simp)]
      exact algebraicIndependent_empty_type_iff.mpr (FaithfulSMul.algebraMap_injective K F)
    | succ n ih =>
      rw [show Iio (n + 1) = insert n (Iio n) by
        ext i
        simp only [mem_Iio, mem_insert_iff]
        omega]
      exact ih.insert (h n)
  apply algebraicIndependent_of_finite_type
  intro s hs
  obtain ⟨n, hn⟩ := hs.bddAbove
  have hsub : s ⊆ Iio (n + 1) := fun i hi => Nat.lt_succ_of_le (hn hi)
  exact (hprefix (n + 1)).comp (Set.inclusion hsub) (Set.inclusion_injective hsub)

/-- One nonzero affine response to a transcendental coordinate is again transcendental. -/
theorem transcendental_affine {x a b : F} (E : IntermediateField K F)
    (ha : a ∈ E) (hb : b ∈ E) (ha0 : a ≠ 0) (hx : Transcendental E x) :
    Transcendental E (a * x + b) := by
  intro h
  apply hx
  have hb' : IsIntegral E b := isIntegral_algebraMap (x := (⟨b,hb⟩ : E))
  have ha' : IsIntegral E a⁻¹ := isIntegral_algebraMap (x := (⟨a,ha⟩ : E)⁻¹)
  have ht := ha'.mul (h.isIntegral.sub hb')
  rw [add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ ha0, one_mul] at ht
  exact ht.isAlgebraic

/-- To prove successive independence it suffices to exhibit a field containing all earlier
responses and an affine fresh letter over that field at each step. -/
theorem algebraicIndependent_of_affine_prefix (y x a b : ℕ → F)
    (E : ℕ → IntermediateField K F)
    (hprior : ∀ n i, i < n → y i ∈ E n)
    (ha : ∀ n, a n ∈ E n) (hb : ∀ n, b n ∈ E n) (ha0 : ∀ n, a n ≠ 0)
    (hx : ∀ n, Transcendental (E n) (x n)) (hy : ∀ n, y n = a n * x n + b n) :
    AlgebraicIndependent K y := by
  apply algebraicIndependent_of_prefix
  intro n
  have hsub : Algebra.adjoin K (y '' Iio n) ≤ (E n).toSubalgebra := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, hi, rfl⟩
    exact hprior n i hi
  have h := transcendental_affine (E n) (ha n) (hb n) (ha0 n) (hx n)
  rw [← hy] at h
  exact h.of_tower_top_of_subalgebra_le hsub

end SkewRibbonThickening
