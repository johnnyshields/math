/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryZeroPencil
import SkewRestorationBash.ReflectedResidual

/-!
# The flags of a weak board are read off its physical inverse

The physical inverse of a weak board is nonzero exactly on its retained output rows and retained
input columns, because the board's own inverse is invertible.  So two boards over the same raw
matrix with equal physical inverses, or with equal normalized physical inverses in a common gauge,
have equal flags.  This is the converse of `normalized_inverse_eq_of_board_flags`.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- Entry of the physical inverse of a board on retained flags. -/
theorem gapBoard_physicalInverse_apply {H : Matrix ι ι K} (B : OrdinaryGapBoard H)
    {i j : ι} (hi : i ∈ B.cols) (hj : j ∈ B.rows) :
    B.physicalInverse i j = -B.inverse ⟨i, hi⟩ ⟨j, hj⟩ := by
  unfold OrdinaryGapBoard.physicalInverse
  rw [Contact.embedded_apply]
  congr 1
  rw [Finset.sum_eq_single (⟨i, hi⟩ : B.cols)]
  · rw [Finset.sum_eq_single (⟨j, hj⟩ : B.rows)]
    · change (if ((⟨i, hi⟩ : B.cols) : ι) = i then (1 : K) else 0) * B.inverse ⟨i, hi⟩ ⟨j, hj⟩ *
        (if ((⟨j, hj⟩ : B.rows) : ι) = j then (1 : K) else 0) = _
      simp
    · intro r _ hr
      have : (r : ι) ≠ j := fun h => hr (Subtype.ext h)
      change (if ((⟨i, hi⟩ : B.cols) : ι) = i then (1 : K) else 0) * B.inverse ⟨i, hi⟩ r *
        (if (r : ι) = j then (1 : K) else 0) = 0
      simp [this]
    · simp
  · intro c _ hc
    refine Finset.sum_eq_zero fun r _ => ?_
    have : (c : ι) ≠ i := fun h => hc (Subtype.ext h)
    change (if (c : ι) = i then (1 : K) else 0) * B.inverse c r *
      (if (r : ι) = j then (1 : K) else 0) = 0
    simp [this]
  · simp

/-- A retained output flag has a nonzero row in the physical inverse. -/
theorem gapBoard_cols_nonzero {H : Matrix ι ι K} (B : OrdinaryGapBoard H) {i : ι}
    (hi : i ∈ B.cols) : ∃ j, B.physicalInverse i j ≠ 0 := by
  by_contra hall
  push_neg at hall
  have h1 := congrFun (congrFun B.inverse_mul_raw ⟨i, hi⟩) ⟨i, hi⟩
  rw [Matrix.mul_apply] at h1
  have : ∀ r : B.rows, B.inverse ⟨i, hi⟩ r = 0 := fun r => by
    have := hall r.1
    rw [gapBoard_physicalInverse_apply B hi r.2] at this
    simpa using this
  simp only [this, zero_mul, Finset.sum_const_zero] at h1
  simp at h1

/-- A retained input flag has a nonzero column in the physical inverse. -/
theorem gapBoard_rows_nonzero {H : Matrix ι ι K} (B : OrdinaryGapBoard H) {j : ι}
    (hj : j ∈ B.rows) : ∃ i, B.physicalInverse i j ≠ 0 := by
  by_contra hall
  push_neg at hall
  have h1 := congrFun (congrFun B.raw_mul_inverse ⟨j, hj⟩) ⟨j, hj⟩
  rw [Matrix.mul_apply] at h1
  have : ∀ c : B.cols, B.inverse c ⟨j, hj⟩ = 0 := fun c => by
    have := hall c.1
    rw [gapBoard_physicalInverse_apply B c.2 hj] at this
    simpa using this
  simp only [this, mul_zero, Finset.sum_const_zero] at h1
  simp at h1

/-- **Equal physical inverses give equal flags.** -/
theorem gapBoard_flags_of_inverse_eq {H : Matrix ι ι K} (A B : OrdinaryGapBoard H)
    (h : A.physicalInverse = B.physicalInverse) : A.rows = B.rows ∧ A.cols = B.cols := by
  have hc : ∀ A B : OrdinaryGapBoard H, A.physicalInverse = B.physicalInverse →
      ∀ i, i ∈ A.cols → i ∈ B.cols := fun A B h i hi => by
    by_contra hnot
    obtain ⟨j, hj⟩ := gapBoard_cols_nonzero A hi
    rw [h, B.output_absent hnot] at hj
    exact hj rfl
  have hr : ∀ A B : OrdinaryGapBoard H, A.physicalInverse = B.physicalInverse →
      ∀ j, j ∈ A.rows → j ∈ B.rows := fun A B h j hj => by
    by_contra hnot
    obtain ⟨i, hi⟩ := gapBoard_rows_nonzero A hj
    rw [h, B.input_absent hnot] at hi
    exact hi rfl
  exact ⟨Finset.ext fun x => ⟨hr A B h x, hr B A h.symm x⟩,
    Finset.ext fun x => ⟨hc A B h x, hc B A h.symm x⟩⟩

/-- **Equal normalized physical inverses in a common gauge give equal flags.** -/
theorem gapBoard_flags_of_normalized_eq {H : Matrix ι ι K} (A B : OrdinaryGapBoard H)
    (G : (Matrix ι ι K)ˣ)
    (h : normalizedInverse G A.physicalInverse = normalizedInverse G B.physicalInverse) :
    A.rows = B.rows ∧ A.cols = B.cols := by
  apply gapBoard_flags_of_inverse_eq
  unfold normalizedInverse at h
  have h2 := congrArg (fun X => (↑G : Matrix ι ι K) * X * (↑G⁻¹ : Matrix ι ι K)) h
  simpa [Matrix.mul_assoc] using h2

end SkewRestorationBash
