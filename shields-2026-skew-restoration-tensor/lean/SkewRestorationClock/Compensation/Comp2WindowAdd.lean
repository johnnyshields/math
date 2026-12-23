/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2WindowAdd.lean (dependency closure of the cell admission)
import SkewRestorationClock.Operators.Projection

/-!
# Adding a column seat and a row seat to a padded inverse

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:include`: "The difference of the two solves is therefore a multiple of the initial creation
column") for flags that differ from the initial flags by one column seat and one row seat.

`padded_add_seat`: let `L₀` be a padded inverse of `T` with flags `(C₀, I₀)`, `z ∉ C₀` the seat of
the column to be restored, `k ∉ I₀` the new row seat, `T k c = 0` for `c ∈ C₀` and `T k z ≠ 0`.
Then `L₀ + u ⊗ (T k z)⁻¹ e_k` is a padded inverse of `T` with the flags
`(insert z C₀, insert k I₀)`, hence the one, where `u = e_z - L₀ (T e_z)` is the creation column.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewRestorationClock.Operators
open scoped Matrix

section Add

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-- The creation column `e_z - L₀ (T e_z)`. -/
def creationCol (T L₀ : Matrix n n K) (z : n) : n → K :=
  fun c => (if c = z then 1 else 0) - ∑ i, L₀ c i * T i z

/-- The new row seat as a row vector `(T k z)⁻¹ e_k`. -/
def seatRow (T : Matrix n n K) (z k : n) : n → K := fun i => if i = k then (T k z)⁻¹ else 0

/-- **The padded inverse with one more column seat and one more row seat.** -/
theorem padded_add_seat {T L₀ : Matrix n n K} {C₀ I₀ : Finset n}
    (h₀ : IsPaddedInverse T L₀ C₀ I₀) (z k : n) (hz : z ∉ C₀) (hk : k ∉ I₀)
    (hTk : ∀ c ∈ C₀, T k c = 0) (ha : T k z ≠ 0) :
    IsPaddedInverse T (L₀ + Matrix.vecMulVec (creationCol T L₀ z) (seatRow T z k))
      (insert z C₀) (insert k I₀) := by
  classical
  set u := creationCol T L₀ z with hu
  set g := seatRow T z k with hg
  -- the support of `u` and the row `z`
  have huz : u z = 1 := by
    simp only [hu, creationCol, ↓reduceIte]
    rw [Finset.sum_eq_zero fun i _ => by rw [h₀.row_eq_zero z hz i, zero_mul]]; simp
  have hu0 : ∀ c, c ∉ insert z C₀ → u c = 0 := by
    intro c hc
    have hcz : c ≠ z := fun h => hc (h ▸ Finset.mem_insert_self _ _)
    have hcC : c ∉ C₀ := fun h => hc (Finset.mem_insert_of_mem h)
    simp only [hu, creationCol, hcz, ↓reduceIte]
    rw [Finset.sum_eq_zero fun i _ => by rw [h₀.row_eq_zero c hcC i, zero_mul]]; simp
  have hg0 : ∀ i, i ∉ insert k I₀ → g i = 0 := by
    intro i hi
    have : i ≠ k := fun h => hi (h ▸ Finset.mem_insert_self _ _)
    simp [hg, seatRow, this]
  have hgk : g k = (T k z)⁻¹ := by simp [hg, seatRow]
  -- the products of `T` with `L₀`
  have F1 : ∀ i ∈ I₀, ∀ i' ∈ I₀, (T * L₀) i i' = if i = i' then 1 else 0 := fun i hi i' hi' => by
    rw [h₀.mul_apply_right]; exact h₀.right i hi i' hi'
  have F2 : ∀ i i', i' ∉ I₀ → (T * L₀) i i' = 0 := fun i i' hi' => by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun c _ => by rw [h₀.col_eq_zero c i' hi', mul_zero]
  have F3 : ∀ i', (T * L₀) k i' = 0 := fun i' => by
    rw [h₀.mul_apply_right]
    exact Finset.sum_eq_zero fun c hc => by rw [hTk c hc, zero_mul]
  -- `T u`
  have Tu_I : ∀ i ∈ I₀, (T *ᵥ u) i = 0 := by
    intro i hi
    have e1 : T *ᵥ u = (fun i => T i z) - (T * L₀) *ᵥ (fun i => T i z) := by
      have : u = Pi.single z 1 - L₀ *ᵥ (fun i => T i z) := by
        ext c
        simp only [hu, creationCol, Pi.sub_apply, Pi.single_apply, Matrix.mulVec, dotProduct]
      rw [this, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
      congr 1
      ext i'
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [e1, Pi.sub_apply, sub_eq_zero]
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single i]
    · rw [F1 i hi i hi]; simp
    · intro i'' _ hne
      by_cases hi'' : i'' ∈ I₀
      · rw [F1 i hi i'' hi'']; simp [Ne.symm hne]
      · rw [F2 i i'' hi'', zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h
  have Tu_k : (T *ᵥ u) k = T k z := by
    have e1 : T *ᵥ u = (fun i => T i z) - (T * L₀) *ᵥ (fun i => T i z) := by
      have : u = Pi.single z 1 - L₀ *ᵥ (fun i => T i z) := by
        ext c
        simp only [hu, creationCol, Pi.sub_apply, Pi.single_apply, Matrix.mulVec, dotProduct]
      rw [this, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
      congr 1
      ext i'
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [e1, Pi.sub_apply]
    simp [Matrix.mulVec, dotProduct, F3]
  -- `g T`
  have gT : ∀ c', (g ᵥ* T) c' = (T k z)⁻¹ * T k c' := by
    intro c'
    simp only [Matrix.vecMul, dotProduct, hg, seatRow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ k) h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc i
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, h₀.row_eq_zero c
      (fun h => hc (Finset.mem_insert_of_mem h)) i, hu0 c hc, zero_mul, add_zero]
  · intro c i hi
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, h₀.col_eq_zero c i
      (fun h => hi (Finset.mem_insert_of_mem h)), hg0 i hi, mul_zero, add_zero]
  · -- left identity
    intro c hc c' hc'
    have hsum : ∑ i ∈ insert k I₀, (L₀ + Matrix.vecMulVec u g) c i * T i c' =
        ((L₀ + Matrix.vecMulVec u g) * T) c c' := by
      rw [Matrix.mul_apply]
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      simp only [Matrix.add_apply, Matrix.vecMulVec_apply, h₀.col_eq_zero c i
        (fun h => hi (Finset.mem_insert_of_mem h)), hg0 i hi, mul_zero, add_zero, zero_mul]
    have hprod : ((L₀ + Matrix.vecMulVec u g) * T) c c' =
        (L₀ * T) c c' + u c * ((T k z)⁻¹ * T k c') := by
      rw [Matrix.add_mul, Matrix.vecMulVec_mul, Matrix.add_apply, Matrix.vecMulVec_apply, gT]
    rw [hsum, hprod]
    rcases Finset.mem_insert.mp hc' with hc'z | hc'C
    · subst hc'z
      have h1 : (L₀ * T) c c' = (if c = c' then 1 else 0) - u c := by
        simp only [hu, creationCol, Matrix.mul_apply]
        ring
      rw [h1]
      field_simp
      ring
    · have hne : c' ≠ z := fun h => hz (h ▸ hc'C)
      rw [hTk c' hc'C, mul_zero, mul_zero, add_zero]
      rcases Finset.mem_insert.mp hc with rfl | hcC
      · simp [Ne.symm hne, Matrix.mul_apply, h₀.row_eq_zero c hz]
      · rw [h₀.mul_apply_left]; exact h₀.left c hcC c' hc'C
  · -- right identity
    intro i hi i' hi'
    have hsum : ∑ c ∈ insert z C₀, T i c * (L₀ + Matrix.vecMulVec u g) c i' =
        (T * (L₀ + Matrix.vecMulVec u g)) i i' := by
      rw [Matrix.mul_apply]
      refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
      simp only [Matrix.add_apply, Matrix.vecMulVec_apply, h₀.row_eq_zero c
        (fun h => hc (Finset.mem_insert_of_mem h)) i', hu0 c hc, zero_mul, add_zero, mul_zero]
    have hprod : (T * (L₀ + Matrix.vecMulVec u g)) i i' =
        (T * L₀) i i' + (T *ᵥ u) i * g i' := by
      rw [Matrix.mul_add, Matrix.mul_vecMulVec, Matrix.add_apply, Matrix.vecMulVec_apply]
    rw [hsum, hprod]
    rcases Finset.mem_insert.mp hi with hik | hiI
    · rw [hik, F3, Tu_k]
      rcases Finset.mem_insert.mp hi' with hi'k | hi'I
      · rw [hi'k, hgk]; simp [mul_inv_cancel₀ ha]
      · have hne : i' ≠ k := fun h => hk (h ▸ hi'I)
        have : g i' = 0 := by simp [hg, seatRow, hne]
        rw [this]; simp [Ne.symm hne]
    · rw [Tu_I i hiI, zero_mul, add_zero]
      rcases Finset.mem_insert.mp hi' with hi'k | hi'I
      · have hne : i ≠ i' := fun h => hk (hi'k ▸ h ▸ hiI)
        rw [F2 i i' (hi'k ▸ hk)]; simp [hne]
      · exact F1 i hiI i' hi'I

end Add

end SkewRestorationClock.Compensation
