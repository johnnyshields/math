/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PivotAlgebra.lean (spanning ribbon head inclusions)
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Pivot sets and differences of projections

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:order-two`): "Since `AT = T(1 - Ã)`, `T` carries the kernel and image of `Ã`
onto the image and kernel of `A`. ...  Lower invertible triangular maps preserve least nonzero
positions."

* `HasPivot v j`: the least nonzero position of `v` is `j`.  `HasPivot.lower_mulVec`: a lower
  triangular matrix with nonzero diagonal preserves it.
* `pivots_coord`, `pivots_map_lower`: the pivots of the coordinate subspace `K^J`, and of its image
  under a lower triangular matrix with nonzero diagonal, are `J`.
* `ker_image_of_diff`, `image_ker_of_diff`: for idempotents `A`, `Ã` with `T = A - Ã` invertible,
  `T` carries `ker Ã` onto `im A` and `im Ã` onto `ker A`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open Matrix

variable {K : Type*} [Field K] {n : ℕ}

/-- A matrix is lower triangular. -/
def IsLower (T : Matrix (Fin n) (Fin n) K) : Prop := ∀ i j : Fin n, i < j → T i j = 0

/-- The least nonzero position of `v` is `j`. -/
def HasPivot (v : Fin n → K) (j : Fin n) : Prop := (∀ i, i < j → v i = 0) ∧ v j ≠ 0

theorem HasPivot.unique {v : Fin n → K} {j j' : Fin n} (h : HasPivot v j) (h' : HasPivot v j') :
    j = j' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact h.2 (h'.1 j hlt)
  · exact h'.2 (h.1 j' hlt)

theorem exists_pivot {v : Fin n → K} (hv : v ≠ 0) : ∃ j, HasPivot v j := by
  classical
  have hne : (Finset.univ.filter fun i => v i ≠ 0).Nonempty := by
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra h; push Not at h; exact hv (funext h)
    exact ⟨i, by simp [hi]⟩
  refine ⟨(Finset.univ.filter fun i => v i ≠ 0).min' hne, fun i hi => ?_, ?_⟩
  · by_contra hvi
    exact absurd (Finset.min'_le _ i (by simp [hvi])) (not_le.mpr hi)
  · have := Finset.min'_mem _ hne
    simpa using this

/-- A lower triangular matrix with nonzero diagonal preserves the pivot. -/
theorem HasPivot.lower_mulVec {T : Matrix (Fin n) (Fin n) K} (hT : IsLower T)
    (hd : ∀ i, T i i ≠ 0) {v : Fin n → K} {j : Fin n} (h : HasPivot v j) :
    HasPivot (T *ᵥ v) j := by
  refine ⟨fun i hi => ?_, ?_⟩
  · simp only [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k < j
    · rw [h.1 k hk, mul_zero]
    · have : i < k := lt_of_lt_of_le hi (not_lt.mp hk)
      rw [hT i k this, zero_mul]
  · simp only [mulVec, dotProduct]
    rw [Finset.sum_eq_single j]
    · exact mul_ne_zero (hd j) h.2
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with hlt | hlt
      · rw [h.1 k hlt, mul_zero]
      · rw [hT j k hlt, zero_mul]
    · simp

/-- The coordinate subspace `K^J`. -/
def coordSpace (J : Set (Fin n)) : Submodule K (Fin n → K) where
  carrier := {v | ∀ i, i ∉ J → v i = 0}
  add_mem' := fun ha hb i hi => by simp [ha i hi, hb i hi]
  zero_mem' := fun i _ => rfl
  smul_mem' := fun c _ hv i hi => by simp [hv i hi]

/-- The pivots of a subspace. -/
def pivots (V : Submodule K (Fin n → K)) : Set (Fin n) := {j | ∃ v ∈ V, HasPivot v j}

theorem pivots_coord (J : Set (Fin n)) : pivots (coordSpace (K := K) J) = J := by
  classical
  ext j
  constructor
  · rintro ⟨v, hv, hp⟩
    by_contra hj
    exact hp.2 (hv j hj)
  · intro hj
    refine ⟨Pi.single j 1, fun i hi => ?_, ⟨fun i hi => ?_, ?_⟩⟩
    · have : i ≠ j := fun h => hi (h ▸ hj)
      simp [Pi.single_apply, this]
    · simp [Pi.single_apply, ne_of_lt hi]
    · simp

/-- The image of a subspace under a matrix. -/
def imageOf (T : Matrix (Fin n) (Fin n) K) (V : Submodule K (Fin n → K)) :
    Submodule K (Fin n → K) := V.map (Matrix.toLin' T)

theorem pivots_imageOf_lower {T : Matrix (Fin n) (Fin n) K} (hT : IsLower T)
    (hd : ∀ i, T i i ≠ 0) (V : Submodule K (Fin n → K)) : pivots (imageOf T V) = pivots V := by
  ext j
  constructor
  · rintro ⟨w, ⟨v, hv, rfl⟩, hp⟩
    have hv0 : v ≠ 0 := by
      rintro rfl
      simp [toLin'_apply] at hp
      exact hp.2 rfl
    obtain ⟨j', hj'⟩ := exists_pivot hv0
    have := hj'.lower_mulVec hT hd
    have e : j' = j := this.unique (by simpa [toLin'_apply] using hp)
    exact ⟨v, hv, e ▸ hj'⟩
  · rintro ⟨v, hv, hp⟩
    exact ⟨T *ᵥ v, ⟨v, hv, by simp [toLin'_apply]⟩, hp.lower_mulVec hT hd⟩

/-- `A T = T (1 - Ã)` for idempotents `A`, `Ã` and `T = A - Ã`. -/
theorem idem_diff_left {A B : Matrix (Fin n) (Fin n) K} (hA : A * A = A) (hB : B * B = B) :
    A * (A - B) = (A - B) * (1 - B) := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hA, hB]
  abel

/-- `(1 - A) T = T Ã`. -/
theorem idem_diff_right {A B : Matrix (Fin n) (Fin n) K} (hA : A * A = A) (hB : B * B = B) :
    (1 - A) * (A - B) = (A - B) * B := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hA, hB]
  abel

/-- An inverse of an invertible difference. -/
theorem exists_inv_of_isUnit {T : Matrix (Fin n) (Fin n) K} (hT : IsUnit T) :
    ∃ T', T * T' = 1 ∧ T' * T = 1 :=
  ⟨T⁻¹, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hT),
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hT)⟩

/-- For idempotents `A`, `Ã` with `T = A - Ã` invertible, `T` carries `ker Ã` onto `im A`. -/
theorem ker_image_of_diff {A B : Matrix (Fin n) (Fin n) K} (hA : A * A = A) (hB : B * B = B)
    (hT : IsUnit (A - B)) :
    imageOf (A - B) (LinearMap.ker (Matrix.toLin' B)) = LinearMap.range (Matrix.toLin' A) := by
  obtain ⟨T', hT1, hT2⟩ := exists_inv_of_isUnit hT
  have h1 : T' * A = (1 - B) * T' := by
    calc T' * A = T' * (A * 1) := by simp
      _ = T' * (A * ((A - B) * T')) := by rw [hT1]
      _ = T' * ((A * (A - B)) * T') := by rw [← Matrix.mul_assoc A]
      _ = T' * (((A - B) * (1 - B)) * T') := by rw [idem_diff_left hA hB]
      _ = (T' * (A - B)) * ((1 - B) * T') := by simp only [Matrix.mul_assoc]
      _ = (1 - B) * T' := by rw [hT2, Matrix.one_mul]
  ext y
  simp only [imageOf, Submodule.mem_map, LinearMap.mem_ker, LinearMap.mem_range, toLin'_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, ?_⟩
    simp only [Matrix.sub_mulVec, hx, sub_zero]
  · rintro ⟨x, rfl⟩
    refine ⟨T' *ᵥ (A *ᵥ x), ?_, ?_⟩
    · have e : B * (T' * A) = 0 := by
        rw [h1, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, hB, sub_self,
          Matrix.zero_mul]
      simp only [Matrix.mulVec_mulVec]
      rw [e, Matrix.zero_mulVec]
    · have e : (A - B) * (T' * A) = A := by
        rw [← Matrix.mul_assoc, hT1, Matrix.one_mul]
      simp only [Matrix.mulVec_mulVec]
      rw [e]

/-- For idempotents `A`, `Ã` with `T = A - Ã` invertible, `T` carries `im Ã` onto `ker A`. -/
theorem image_ker_of_diff {A B : Matrix (Fin n) (Fin n) K} (hA : A * A = A) (hB : B * B = B)
    (hT : IsUnit (A - B)) :
    imageOf (A - B) (LinearMap.range (Matrix.toLin' B)) = LinearMap.ker (Matrix.toLin' A) := by
  obtain ⟨T', hT1, hT2⟩ := exists_inv_of_isUnit hT
  have h2 : T' * (1 - A) = B * T' := by
    calc T' * (1 - A) = T' * ((1 - A) * 1) := by simp
      _ = T' * ((1 - A) * ((A - B) * T')) := by rw [hT1]
      _ = T' * (((1 - A) * (A - B)) * T') := by rw [← Matrix.mul_assoc (1 - A)]
      _ = T' * (((A - B) * B) * T') := by rw [idem_diff_right hA hB]
      _ = (T' * (A - B)) * (B * T') := by simp only [Matrix.mul_assoc]
      _ = B * T' := by rw [hT2, Matrix.one_mul]
  ext y
  simp only [imageOf, Submodule.mem_map, LinearMap.mem_ker, LinearMap.mem_range, toLin'_apply]
  constructor
  · rintro ⟨x, ⟨z, rfl⟩, rfl⟩
    have e : A * ((A - B) * B) = 0 := by
      rw [Matrix.sub_mul, hB, Matrix.mul_sub, ← Matrix.mul_assoc, hA, sub_self]
    simp only [Matrix.mulVec_mulVec]
    rw [e, Matrix.zero_mulVec]
  · intro hy
    refine ⟨T' *ᵥ y, ⟨T' *ᵥ y, ?_⟩, ?_⟩
    · calc B *ᵥ (T' *ᵥ y) = (B * T') *ᵥ y := Matrix.mulVec_mulVec _ _ _
        _ = (T' * (1 - A)) *ᵥ y := by rw [h2]
        _ = T' *ᵥ ((1 - A) *ᵥ y) := by rw [Matrix.mulVec_mulVec]
        _ = T' *ᵥ y := by rw [Matrix.sub_mulVec, hy, sub_zero, Matrix.one_mulVec]
    · rw [Matrix.mulVec_mulVec, hT1, Matrix.one_mulVec]

end SkewRestorationClock.Domino
