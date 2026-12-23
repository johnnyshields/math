/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryOneTailPhysicalReference
import SkewRestorationBash.Exit.CellsPairGaps

/-!
# Half-turns of boards of a turn-symmetric raw matrix

A board of a raw matrix fixed by the half-turn has a half-turned board whose flags are the
reversed opposite flags and whose physical inverse is the half-turn of the physical inverse.
-/

namespace SkewRestorationBash

open scoped Matrix
open SkewCoframeRigidity.Coframe (CohField)

theorem ordinary_board_turn_of_symmetric {w : ℕ} (H : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hH : ordinaryCapTurn H = H) (A : OrdinaryGapBoard H) :
    ∃ B : OrdinaryGapBoard H,
      B.physicalInverse = ordinaryCapTurn A.physicalInverse ∧
      ∀ i : Fin (w + 1), (i ∈ B.rows ↔ i.rev ∈ A.cols) ∧ (i ∈ B.cols ↔ i.rev ∈ A.rows) := by
  let r := capFlag A.rows
  let c := capFlag A.cols
  let rt := c.trans Fin.revPerm.toEmbedding
  let ct := r.trans Fin.revPerm.toEmbedding
  have hraw : H.submatrix rt ct = (H.submatrix r c).transpose := by
    apply Matrix.ext
    intro i j
    change H (c i).rev (r j).rev = H (r j) (c i)
    exact congrArg (fun M : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField => M (r j) (c i)) hH
  have h₁ : H.submatrix rt ct * A.inverse.transpose = 1 := by
    rw [hraw, ← Matrix.transpose_mul,
      show A.inverse * H.submatrix r c = 1 from A.inverse_mul_raw,
      Matrix.transpose_one]
  have h₂ : A.inverse.transpose * H.submatrix rt ct = 1 := by
    rw [hraw, ← Matrix.transpose_mul,
      show H.submatrix r c * A.inverse = 1 from A.raw_mul_inverse,
      Matrix.transpose_one]
  let B := gapBoardOfFlags H rt ct A.inverse.transpose h₁ h₂
  have hrev {S : Finset (Fin (w + 1))} (i : Fin (w + 1)) :
      i ∈ Set.range ((capFlag S).trans Fin.revPerm.toEmbedding) ↔ i.rev ∈ S := by
    constructor
    · rintro ⟨j, hj⟩
      change (j.val : Fin (w + 1)).rev = i at hj
      have he := congrArg Fin.rev hj
      rw [Fin.rev_rev] at he
      exact he ▸ j.property
    · intro hi
      exact ⟨⟨i.rev, hi⟩, Fin.rev_rev i⟩
  refine ⟨B, ?_, fun i => ?_⟩
  · rw [gap_board_of_flags_inverse]
    apply Matrix.ext
    intro i j
    change embeddedNegativeInverse rt ct A.inverse.transpose i j =
      embeddedNegativeInverse r c A.inverse j.rev i.rev
    by_cases hi : i.rev ∈ A.rows
    · by_cases hj : j.rev ∈ A.cols
      · let ii : A.rows := ⟨i.rev, hi⟩
        let jj : A.cols := ⟨j.rev, hj⟩
        have hei : ct ii = i := Fin.rev_rev i
        have hej : rt jj = j := Fin.rev_rev j
        rw [← hei, ← hej]
        have hxi : (ct ii).rev = r ii := Fin.rev_rev _
        have hxj : (rt jj).rev = c jj := Fin.rev_rev _
        rw [hxi, hxj, embedded_entry_at_flags, embedded_entry_at_flags, Matrix.transpose_apply]
      · rw [embedded_entry_zero _ _ _ _ _ (Or.inr (fun h => hj ((hrev j).mp h)))]
        exact (A.output_absent (j := i.rev) hj).symm
    · rw [embedded_entry_zero _ _ _ _ _ (Or.inl (fun h => hi ((hrev i).mp h)))]
      exact (A.input_absent (i := j.rev) hi).symm
  · change (i ∈ Finset.univ.map rt ↔ _) ∧ (i ∈ Finset.univ.map ct ↔ _)
    simpa only [Finset.mem_map, Finset.mem_univ, true_and] using ⟨hrev i, hrev i⟩


theorem physical_raw_turn (w : ℕ) :
    ordinaryCapTurn (physicalRawMatrix (w + 1)) = physicalRawMatrix (w + 1) := by
  apply Matrix.ext
  intro i j
  change physicalRawMatrix (w + 1) j.rev i.rev = physicalRawMatrix (w + 1) i j
  unfold physicalRawMatrix
  rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
  have hi := i.isLt
  have hj := j.isLt
  have h₁ : i.rev.val ≤ j.rev.val ↔ j.val ≤ i.val := by simp only [Fin.val_rev]; omega
  have h₂ : j.rev.val - i.rev.val = i.val - j.val := by simp only [Fin.val_rev]; omega
  by_cases h : j.val ≤ i.val
  · rw [ite_eq_left (h₁.mpr h), ite_eq_left h, h₂]
  · rw [ite_eq_right (fun hh => h (h₁.mp hh)), ite_eq_right h]

theorem board_physicalInverse_eq_of_flags {w : ℕ}
    {H : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField} (A B : OrdinaryGapBoard H)
    (hr : A.rows = B.rows) (hc : A.cols = B.cols) : A.physicalInverse = B.physicalInverse := by
  apply OrdinaryGapBoard.solve_unique A _ _
    (fun i hi j => A.output_absent hi) (fun i hi j => B.output_absent (hc ▸ hi))
  intro i hi j
  rw [A.row_equation hi, B.row_equation (hr ▸ hi)]

/-- Boards of the physical raw matrix whose flags are the reversed opposite flags are half-turns
of each other.  This supplies the board turns of `pair_gap_laws_of_literal_caps` and the zero-table
turn of `pair_left_initial_of_boards` from the flag lists alone. -/
theorem physical_board_turn_of_flags {w : ℕ}
    (A B : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hr : ∀ i : Fin (w + 1), i ∈ B.rows ↔ i.rev ∈ A.cols)
    (hc : ∀ i : Fin (w + 1), i ∈ B.cols ↔ i.rev ∈ A.rows) :
    ordinaryCapTurn B.physicalInverse = A.physicalInverse := by
  obtain ⟨B₀, hB₀, hf⟩ := ordinary_board_turn_of_symmetric (physicalRawMatrix (w + 1))
    (physical_raw_turn w) A
  have h1 : B₀.rows = B.rows := by
    ext i; rw [(hf i).1, hr i]
  have h2 : B₀.cols = B.cols := by
    ext i; rw [(hf i).2, hc i]
  rw [← board_physicalInverse_eq_of_flags B₀ B h1 h2, hB₀]
  apply Matrix.ext
  intro i j
  simp [ordinaryCapTurn, Matrix.submatrix_apply, Fin.rev_rev]

end SkewRestorationBash
