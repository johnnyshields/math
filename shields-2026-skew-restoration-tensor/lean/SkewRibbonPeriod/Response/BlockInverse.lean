-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Response/BlockInverse.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Response/BlockInverse.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Response/BlockInverse.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Response.NuOrder
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The inverse of a core-and-unit block matrix

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `lem:first-response`, `eq:vacancy-resolvent`) and section "The complete
scalar and its second channel" (`sec:response`, `lem:boolean`).

A return matrix is `[[A, X], [Y, νI + E]]` with the core block `A` and the cross blocks `X`, `Y`
constant and the unit block carrying `ν` on the diagonal.  When `A` is invertible its inverse is
given by the Schur complement `νI + E'`, `E' = E - Y A⁻¹ X`, whose inverse is `ν⁻¹ I + O(ν⁻²)`
(`exists_inv_nuAdd`).

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open Matrix HahnSeries

section Generic

variable {α : Type*} [CommRing α] {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p]
  [DecidableEq q]

/-- The explicit inverse of a block matrix with an invertible corner and invertible Schur
complement. -/
theorem fromBlocks_inverse_explicit (A Ai : Matrix p p α) (X : Matrix p q α) (Y : Matrix q p α)
    (D T : Matrix q q α) (hA1 : A * Ai = 1) (hA2 : Ai * A = 1)
    (hT1 : T * (D - Y * Ai * X) = 1) (hT2 : (D - Y * Ai * X) * T = 1) :
    fromBlocks A X Y D *
        fromBlocks (Ai + Ai * X * T * Y * Ai) (-(Ai * X * T)) (-(T * Y * Ai)) T = 1 ∧
    fromBlocks (Ai + Ai * X * T * Y * Ai) (-(Ai * X * T)) (-(T * Y * Ai)) T *
        fromBlocks A X Y D = 1 := by
  letI iA : Invertible A := ⟨Ai, hA2, hA1⟩
  have e1 : ⅟A = Ai := invOf_eq_right_inv hA1
  letI iS : Invertible (D - Y * ⅟A * X) := by
    rw [e1]; exact ⟨T, hT1, hT2⟩
  have e2 : ⅟(D - Y * ⅟A * X) = T := by
    apply invOf_eq_right_inv
    rw [e1]; exact hT2
  letI iB := fromBlocks₁₁Invertible A X Y D
  have h := invOf_fromBlocks₁₁_eq A X Y D
  rw [e2, e1] at h
  exact ⟨by rw [← h]; exact mul_invOf_self _, by rw [← h]; exact invOf_mul_self _⟩

end Generic

section Orders

variable {K : Type*} [Field K]

/-- The constant embedding `K → K((t))`. -/
noncomputable abbrev cK : K →+* HahnSeries ℤ K := HahnSeries.C

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p]
  [DecidableEq q]

/-- The return block matrix over the Laurent series. -/
noncomputable def retMat (A : Matrix p p K) (X : Matrix p q K) (Y : Matrix q p K)
    (E : Matrix q q K) : Matrix (p ⊕ q) (p ⊕ q) (HahnSeries ℤ K) :=
  fromBlocks (A.map cK) (X.map cK) (Y.map cK) (nuAdd E)

/-- The inverse of the return matrix: its unit block is `T = (νI + E')⁻¹`, `E' = E - Y A⁻¹ X`. -/
theorem exists_inv_retMat (A : Matrix p p K) (hA : A.det ≠ 0) (X : Matrix p q K)
    (Y : Matrix q p K) (E : Matrix q q K) :
    ∃ T : Matrix q q (HahnSeries ℤ K),
      (∀ i j, Small 1 (T i j)) ∧
      (∀ i j, Small 2 (T i j - if i = j then (tinv : HahnSeries ℤ K) else 0)) ∧
      retMat A X Y E *
          fromBlocks ((A⁻¹).map cK + (A⁻¹).map cK * X.map cK * T
              * Y.map cK * (A⁻¹).map cK)
            (-((A⁻¹).map cK * X.map cK * T))
            (-(T * Y.map cK * (A⁻¹).map cK)) T = 1 ∧
        fromBlocks ((A⁻¹).map cK + (A⁻¹).map cK * X.map cK * T
              * Y.map cK * (A⁻¹).map cK)
            (-((A⁻¹).map cK * X.map cK * T))
            (-(T * Y.map cK * (A⁻¹).map cK)) T * retMat A X Y E = 1 := by
  obtain ⟨T, hT1, hT2, hs1, hs2⟩ := exists_inv_nuAdd (E - Y * A⁻¹ * X)
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hAAi : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hu
  have hAiA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hu
  have hS : nuAdd E - (Y.map cK) * (A⁻¹).map cK * (X.map cK)
      = nuAdd (E - Y * A⁻¹ * X) := by
    unfold nuAdd
    rw [Matrix.map_sub _ (map_sub cK), Matrix.map_mul, Matrix.map_mul]
    abel
  have hC1 : (1 : Matrix p p K).map (cK) = 1 := by
    ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  refine ⟨T, hs1, hs2, ?_⟩
  have key := fromBlocks_inverse_explicit (A.map cK) ((A⁻¹).map cK)
    (X.map cK) (Y.map cK) (nuAdd E) T
    (by rw [← Matrix.map_mul, hAAi]; exact hC1)
    (by rw [← Matrix.map_mul, hAiA]; exact hC1)
    (by rw [hS]; exact hT1) (by rw [hS]; exact hT2)
  exact key

theorem Small.sum {ι : Type*} (s : Finset ι) {a : ℤ} {f : ι → HahnSeries ℤ K}
    (h : ∀ i ∈ s, Small a (f i)) : Small a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Small.zero a
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem small_const (a : K) : Small 0 (cK a) := fun j hj => by
  change (HahnSeries.C a).coeff j = 0
  rw [HahnSeries.C_apply, coeff_single, if_neg (by omega)]

/-- The first-order projection of a vector supported on the unit columns: with `v = (0, v_z)` and
`v_z = O(1)`, the solution `y = v B⁻¹` of `y B = v` is `ν⁻¹ v_z` on the units and
`-ν⁻¹ v_z Y A⁻¹` on the core rows, up to `O(ν⁻²)`. -/
theorem proj_first_order (A : Matrix p p K) (hA : A.det ≠ 0) (X : Matrix p q K)
    (Y : Matrix q p K) (E : Matrix q q K) (vz : q → HahnSeries ℤ K)
    (hvz : ∀ j, Small 0 (vz j)) :
    ∃ N : Matrix (p ⊕ q) (p ⊕ q) (HahnSeries ℤ K),
      retMat A X Y E * N = 1 ∧ N * retMat A X Y E = 1 ∧
      (∀ j, Small 2 ((Sum.elim (fun _ => (0 : HahnSeries ℤ K)) vz ᵥ* N) (Sum.inr j)
          - tinv * vz j)) ∧
      (∀ i, Small 2 ((Sum.elim (fun _ => (0 : HahnSeries ℤ K)) vz ᵥ* N) (Sum.inl i)
          + tinv * ∑ j, vz j * (Y * A⁻¹).map cK j i)) := by
  obtain ⟨T, hs1, hs2, hm1, hm2⟩ := exists_inv_retMat A hA X Y E
  refine ⟨_, hm1, hm2, ?_, ?_⟩
  · intro j
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      zero_mul, Finset.sum_const_zero, zero_add, Matrix.fromBlocks, Matrix.of_apply]
    have : ∑ i, vz i * T i j - tinv * vz j = ∑ i, vz i * (T i j - if i = j then tinv else 0) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      congr 1
      simp [mul_comm]
    rw [this]
    refine Small.sum _ fun i _ => ?_
    simpa using (hvz i).mul (hs2 i j)
  · intro i
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      zero_mul, Finset.sum_const_zero, zero_add, Matrix.fromBlocks, Matrix.of_apply,
      Matrix.neg_apply]
    have hW : (Y * A⁻¹).map cK = Y.map cK * (A⁻¹).map cK := Matrix.map_mul
    have e : ∀ k, (T * Y.map cK * (A⁻¹).map cK) k i = ∑ m, T k m * (Y * A⁻¹).map cK m i := by
      intro k
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      simp only [hW]
    have : ∑ k, vz k * -(T * Y.map cK * (A⁻¹).map cK) k i
        + tinv * ∑ j, vz j * (Y * A⁻¹).map cK j i
        = -∑ k, vz k * ∑ m, (T k m - if k = m then tinv else 0) * (Y * A⁻¹).map cK m i := by
      simp only [e, mul_neg, Finset.sum_neg_distrib, sub_mul, Finset.sum_sub_distrib, mul_sub,
        ite_mul, zero_mul, Finset.mul_sum]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_ite, mul_zero]
      have : ∀ k, tinv * (vz k * (Y * A⁻¹).map cK k i) = vz k * (tinv * (Y * A⁻¹).map cK k i) := by
        intro k; ring
      simp only [this]
      ring
    rw [this]
    refine Small.neg (Small.sum _ fun k _ => ?_)
    have := (hvz k).mul (Small.sum Finset.univ fun m _ =>
      (hs2 k m).mul (small_const ((Y * A⁻¹) m i)))
    simpa using this

end Orders


end SkewRibbonPeriod.Response
