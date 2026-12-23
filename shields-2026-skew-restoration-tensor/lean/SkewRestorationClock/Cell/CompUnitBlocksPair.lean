/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CompUnitBlocksPair.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.CompUnitBlocks
import SkewRestorationClock.Cell.CompUnitInstances
import SkewRestorationClock.Cell.FreeFirstGenPair

/-!
# `cellBlocksEq_of_board` at the `N = 20` mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`eq:cell-blocks`).  The cell `[6, 11]` of the mate with the end heads `pairE K` of its board
`K`: `CellBlocksEq` holds for the blocks of the two reads at the start of the cell.  The board `K`
is identified with the block of the proper cell inverse by `board_eq_blk_compInv`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words SkewRestorationClock.Domino Matrix
  PowerSeries

/-- **`eq:cell-blocks` at the cell `[6, 11]` of the mate**, with the end heads of its board. -/
theorem pairMate_cellBlocksEq (O₂ : ProfileOcc pairMate pairF 5)
    {K : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (hK : IsChildBoard O₂.mate 0 K CY IY)
    (hpaired : ∀ x, rhoRow 2 pairW ⬝ᵥ x = 0 →
      InKe 2 (((cellN0 K - cellNp K) - adj (gram 2 pairW) (cellN0 K - cellNp K)) *ᵥ x))
    (hs1 : (cellG : ℕ) + 2 < Prof.span pairMate + 1)
    (hs2 : (cellG : ℕ) + 3 + 2 < Prof.span pairMate + 1)
    (hs1' : (cellY.rev : ℕ) + 2 < Prof.span pairMate + 1)
    (hs2' : (cellY.rev : ℕ) + 3 + 2 < Prof.span pairMate + 1) :
    ∃ Ba Ba1 : ℤˣ → Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField,
      CellBlocksEq (pairE K hpaired) Ba Ba1
          (lVec (Prof.properPaddedInverse pairMate) cellG cellY pairW 3 2)
          (fun σ => if σ = 1
            then bVec jtSeries (Prof.properPaddedInverse pairMate) cellG cellY 3 2
            else bVec jtSeries (antiT (Prof.properPaddedInverse pairMate)) cellY.rev cellG.rev
              3 2) ∧
        Ba 1 = blk (bigP jtSeries (Prof.properPaddedInverse pairMate)) cellG hs1 := by
  have hspm : Prof.span pairMate = 20 := pairMate_span
  obtain ⟨e1, e2⟩ := pairG_childSel O₂ O₂.r_pos hK
  have hcut := pairG_childCuts O₂ O₂.r_pos hK
  obtain ⟨h0Y, hlY⟩ := ischild_zero_last O₂.mate O₂.r_pos hK
  obtain ⟨hhead, hgram⟩ := pairG_window_heads O₂ O₂.r_pos hK
  obtain ⟨hT1, -⟩ := pairE_T hK hpaired
  have hR : CellRead jtSeries (Prof.properPaddedInverse pairMate)
      (Finset.univ.image (Prof.properCol pairMate)) (Finset.univ.image (Prof.properRow pairMate))
      cellG cellY 3 2 pairW := by
    refine { pairMate_cellRead_flags with hW := fun k hk => ?_ }
    show coeff k (boardW _ _ jtSeries) = _
    unfold boardW wOf
    rw [uSer_eq_unitU, uSer_eq_unitU, mul_assoc]
  have hLY : ∀ x z : Fin (3 + 2 + 1), K x z =
      compInv (Prof.properPaddedInverse pairMate) cellG cellY
      ⟨cellG + x, by have := cellY.2; have := hR.hy; have := x.2; omega⟩
      ⟨cellG + z, by have := cellY.2; have := hR.hy; have := z.2; omega⟩ := by
    refine board_eq_blk_compInv pairMate_compData (S := 3 + 2) (by simp [cellG, cellY]) hK.1 ?_ ?_
    · intro x
      rw [e1, Finset.mem_erase, Finset.mem_inter, pairMate_memC, Finset.mem_Icc]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, pairMate_cols, cellG, cellY,
        Fin.le_def]
      fin_cases x <;> simp
    · intro x
      rw [e2, Finset.mem_erase, Finset.mem_inter, pairMate_memR, Finset.mem_Icc]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, pairMate_rows, cellG, cellY,
        Fin.le_def]
      fin_cases x <;> simp
  obtain ⟨Ba, Ba1, h, h1, -⟩ := cellBlocksEq_of_board hR (pairE K hpaired) hLY hK.1 h0Y hlY hcut
    hcut (fun i hi => hgram i hi) (by simp [pairE]) hT1 hs1 hs2 hs1' hs2'
  exact ⟨Ba, Ba1, h, h1⟩

end SkewRestorationClock.Cell
