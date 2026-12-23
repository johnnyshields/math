/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedMateCapInclusions
import SkewRestorationBash.Exit.CellsBoardTurn
import SkewRestorationBash.Exit.FrameTurnGauge

/-!
# The two heads of a mate are reflections of each other

`subsec:two-mixed-tails-e51`: the head windows of the forward and turned readings are frame turns of
one another (`head_window_turn`).  When each is the normalized inverse of a board of the physical
raw matrix in its own cap gauge, the frame turn is the half-turn of the physical inverse, boards are
determined by their physical inverses, and the flags of the turned head are the reversed opposite
flags of the forward head: rows against columns, `i ↦ w - i`.  This is the reflection relation that
`MixedCapKeepsRows` is stated against.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

/-- A board of the physical raw matrix has its input flags read off its physical inverse. -/
theorem board_rows_subset_of_physicalInverse_eq {w : ℕ}
    (A B : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (h : A.physicalInverse = B.physicalInverse) : A.rows ⊆ B.rows := by
  classical
  intro r hr
  by_contra hrB
  have hlow := physicalRawMatrix_lowerTriangular (w + 1)
  have hz : ∀ i : Fin (w + 1), i ≤ r → A.physicalInverse i r = 0 := fun i _ => by
    rw [h]; exact B.input_absent hrB
  have heq := A.row_equation hr r
  rw [Matrix.mul_apply, Finset.sum_eq_zero] at heq
  · simp at heq
  · intro k _
    by_cases hk : k ≤ r
    · rw [hz k hk, mul_zero]
    · rw [hlow (show r < k from not_le.mp hk), zero_mul]

theorem board_rows_eq_of_physicalInverse_eq {w : ℕ}
    (A B : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (h : A.physicalInverse = B.physicalInverse) : A.rows = B.rows :=
  Finset.Subset.antisymm (board_rows_subset_of_physicalInverse_eq A B h)
    (board_rows_subset_of_physicalInverse_eq B A h.symm)

/-- **Reflection of the heads.**  If the frame turn of the forward head window, normalized by the
forward cap gauge, is the turned head window in the turned cap gauge, the turned head board has the
reversed opposite flags. -/
theorem head_flags_reflect {w : ℕ}
    (Z₁ Z₂ : OrdinaryGapBoard (physicalRawMatrix (w + 1))) (g₁ g₂ : (PowerSeries CohField)ˣ)
    (hWin : ordinaryCapFrameTurn g₂ g₁
        (normalizedInverse (capSeriesGauge w g₁) Z₁.physicalInverse) =
      normalizedInverse (capSeriesGauge w g₂) Z₂.physicalInverse) :
    (∀ i : Fin (w + 1), i ∈ Z₂.rows ↔ i.rev ∈ Z₁.cols) ∧
      ∀ i : Fin (w + 1), i ∈ Z₂.cols ↔ i.rev ∈ Z₁.rows := by
  have hnorm := ordinary_cap_frame_turn_normalized (w := w) g₂ g₁ Z₁.physicalInverse
  rw [hWin] at hnorm
  have hturn : Z₂.physicalInverse = ordinaryCapTurn Z₁.physicalInverse := by
    have hG := Units.mul_inv (capSeriesGauge w g₂)
    have hGi := Units.inv_mul (capSeriesGauge w g₂)
    unfold normalizedInverse at hnorm
    have h2 := congrArg (fun X => (↑(capSeriesGauge w g₂) : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) * X *
      (↑(capSeriesGauge w g₂)⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)) hnorm
    simp only [← Matrix.mul_assoc] at h2
    rw [show (↑(capSeriesGauge w g₂) : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *
        ↑(capSeriesGauge w g₂)⁻¹ = 1 from hG] at h2
    simp only [Matrix.one_mul, Matrix.mul_assoc] at h2
    rw [show (↑(capSeriesGauge w g₂) : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *
        ↑(capSeriesGauge w g₂)⁻¹ = 1 from hG] at h2
    simpa [Matrix.mul_one] using h2
  obtain ⟨B₀, hB₀, hf₀⟩ := ordinary_board_turn_of_symmetric (physicalRawMatrix (w + 1))
    (physical_raw_turn w) Z₁
  obtain ⟨B₁, hB₁, hf₁⟩ := ordinary_board_turn_of_symmetric (physicalRawMatrix (w + 1))
    (physical_raw_turn w) Z₂
  have e₀ : B₀.rows = Z₂.rows :=
    board_rows_eq_of_physicalInverse_eq B₀ Z₂ (by rw [hB₀, hturn])
  have e₁ : B₁.rows = Z₁.rows := by
    apply board_rows_eq_of_physicalInverse_eq B₁ Z₁
    rw [hB₁, hturn, ordinaryCapTurn_involutive]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [← e₀]; exact (hf₀ i).1
  · have := (hf₁ i.rev).1
    rw [e₁, Fin.rev_rev] at this
    exact this.symm

/-- The reflection of the heads, as flag sets of integers. -/
theorem head_flags_reflect_int {w : ℕ}
    (Z₁ Z₂ : OrdinaryGapBoard (physicalRawMatrix (w + 1))) (g₁ g₂ : (PowerSeries CohField)ˣ)
    (hWin : ordinaryCapFrameTurn g₂ g₁
        (normalizedInverse (capSeriesGauge w g₁) Z₁.physicalInverse) =
      normalizedInverse (capSeriesGauge w g₂) Z₂.physicalInverse) :
    let cast := fun (S : Finset (Fin (w + 1))) => S.image fun i => (i.val : ℤ)
    cast Z₂.rows = mixedReflectFlags (w : ℤ) (cast Z₁.cols) ∧
      cast Z₂.cols = mixedReflectFlags (w : ℤ) (cast Z₁.rows) := by
  intro cast
  obtain ⟨hr, hc⟩ := head_flags_reflect Z₁ Z₂ g₁ g₂ hWin
  have key : ∀ (S T : Finset (Fin (w + 1))), (∀ i : Fin (w + 1), i ∈ S ↔ i.rev ∈ T) →
      cast S = mixedReflectFlags (w : ℤ) (cast T) := by
    intro S T hST
    ext x
    simp only [cast, mem_mixedReflectFlags, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨i.rev, (hST i).mp hi, ?_⟩
      simp only [Fin.val_rev]
      have := i.isLt
      omega
    · rintro ⟨j, hj, hjx⟩
      refine ⟨j.rev, (hST j.rev).mpr (by rwa [Fin.rev_rev]), ?_⟩
      simp only [Fin.val_rev]
      have := j.isLt
      omega
  exact ⟨key _ _ hr, key _ _ hc⟩

end SkewRestorationBash
