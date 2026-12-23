/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryOneTailPhysicalReference

/-!
# The turn identity of two boards from their flags

Two gap boards of the raw matrix with the same flag lists have the same physical inverse.  A board
whose flags are the reversed opposite flags of another is therefore its half-turn.
-/

open scoped Matrix

namespace SkewRestorationBash

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)

/-- Boards of the raw matrix with equal flag lists have equal physical inverses. -/
theorem physicalInverse_eq_of_flags (A B : OrdinaryGapBoard (rawBeforePole w))
    (hr : A.rows = B.rows) (hc : A.cols = B.cols) :
    A.physicalInverse = B.physicalInverse := by
  apply OrdinaryGapBoard.solve_unique A _ _
    (fun i hi j => A.output_absent hi) (fun i hi j => B.output_absent (hc ▸ hi))
  intro i hi j
  rw [A.row_equation hi, B.row_equation (hr ▸ hi)]

theorem ordinaryCapTurn_involutive {K : Type*} [Field K] (M : Matrix Seat Seat K) :
    ordinaryCapTurn (ordinaryCapTurn M) = M := by
  ext i j
  simp [ordinaryCapTurn, Matrix.transpose_apply, Matrix.submatrix_apply, Fin.rev_rev]

/-- A board whose flags are the reversed opposite flags is the half-turn. -/
theorem turn_identity_of_flags (A B : OrdinaryGapBoard (rawBeforePole w))
    (hr : ∀ i : Seat, i ∈ B.rows ↔ i.rev ∈ A.cols)
    (hc : ∀ i : Seat, i ∈ B.cols ↔ i.rev ∈ A.rows) :
    ordinaryCapTurn B.physicalInverse = A.physicalInverse := by
  obtain ⟨B₀, hB₀, hf⟩ := ordinary_one_tail_turn_board A
  have h1 : B₀.rows = B.rows := by
    ext i; rw [(hf i).1, hr i]
  have h2 : B₀.cols = B.cols := by
    ext i; rw [(hf i).2, hc i]
  rw [← physicalInverse_eq_of_flags B₀ B h1 h2, hB₀, ordinaryCapTurn_involutive]

end SkewRestorationBash
