/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsBoardTurn
import SkewRestorationBash.Exit.CellsPairGaps

/-!
# The reflected initial board

If the initial block of a read is the physical inverse of a board `Ib`, its half-turned board `Tb`
has `turn Tb.physicalInverse = initial`, and its flags are the reversed opposite flags of `Ib`.
Two inclusions between the head flags and the zero-table flags then give the flag inclusions
required by the initial law of the opposite read.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

theorem reflected_initial_board {w : ℕ} (L R : H8NativeRead w)
    (Ib : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hIb : Ib.physicalInverse = L.initial)
    (hRrows : ∀ i : Fin (w + 1), i ∈ R.zero.rows ↔ i.rev ∈ L.zero.cols)
    (hRcols : ∀ i : Fin (w + 1), i ∈ R.zero.cols ↔ i.rev ∈ L.zero.rows)
    (hincl₁ : Ib.rows ⊆ L.zero.rows) (hincl₂ : L.zero.cols ⊆ insert 0 Ib.cols) :
    ∃ Tb : OrdinaryGapBoard (physicalRawMatrix (w + 1)),
      ordinaryCapTurn Tb.physicalInverse = L.initial ∧
      R.zero.rows ⊆ insert (Fin.last w) Tb.rows ∧ Tb.cols ⊆ R.zero.cols := by
  obtain ⟨Tb, hTb, hf⟩ := ordinary_board_turn_of_symmetric (physicalRawMatrix (w + 1))
    (physical_raw_turn w) Ib
  refine ⟨Tb, ?_, ?_, ?_⟩
  · rw [hTb, ← hIb]
    apply Matrix.ext
    intro i j
    simp [ordinaryCapTurn, Matrix.submatrix_apply, Fin.rev_rev]
  · intro i hi
    have hc := (hRrows i).mp hi
    rcases Finset.mem_insert.mp (hincl₂ hc) with h0 | hc'
    · have : i = Fin.last w := by
        have := congrArg Fin.rev h0
        rw [Fin.rev_rev, Fin.rev_zero] at this
        exact this
      exact Finset.mem_insert.mpr (Or.inl this)
    · exact Finset.mem_insert_of_mem ((hf i).1.mpr hc')
  · intro i hi
    have hr := (hf i).2.mp hi
    exact (hRcols i).mpr (hincl₁ hr)

end SkewRestorationBash
