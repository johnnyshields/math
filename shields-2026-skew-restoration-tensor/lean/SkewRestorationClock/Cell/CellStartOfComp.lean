/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CellStartOfComp.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.NoLaterRowsCell
import SkewRestorationClock.Cell.TwoStartsBoardCut
import SkewRestorationClock.Cell.TwoStartsPaperAux
import SkewRestorationClock.Cell.CompUnitCellRead
import SkewRestorationClock.Cell.CopyPair
import SkewRestorationClock.Cell.FreeStopPaperStart

/-!
# A cell start of a board from a positive component of its flags

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`): "For a cell starting at `a p`".

`CellStartY p w a L`: a cell read of `L` starting at `a` with the cut of `compInv` after its first
window, the first-window flags, and the cut of `L` after the cell.

* `cellStartY_of_posComp`: a positive component `[g, y]`, `y = g + p + w`, of the flags of a profile
  `P`, with the cuts of the proper board at `w + 1` and `p` in both reads and the window flags of the
  component (`comp_window_flags`: from the flags of the inner `K`), gives `CellStartY p w g` of the
  proper board: the plain read starts a cell at `g`.
* `cellStartY_turn_of_posComp`: the same component starts a cell at `Prof.span P - y` in the turned
  read: `CellStartY p w (span - y) (antiT L)`.
* `noLaterRows_of_cellStartY`: `NoLaterRows` at the start (`noLaterRows_of_cell_start`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows Matrix PowerSeries Finset

/-- **A cell of the board starts at `a`**, with the cut of the board after the cell. -/
def CellStartY {m : ℕ} (p w a : ℕ) (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) : Prop :=
  ∃ (C I : Finset (Fin (m + 1))) (W : LambdaField⟦X⟧) (g y : Fin (m + 1))
    (_ : CellRead (jtSeries : LambdaField⟦X⟧) L C I g y p w W),
    (g : ℕ) = a ∧ IsCut (compInv L g y) (g + (w + 1)) ∧
      (∀ c, 1 ≤ c → c < p → (c ∈ posSet C ↔ (g : ℕ) + c ∈ posSet C)) ∧
      (∀ c, c < p → (c ∈ posSet I ↔ (g : ℕ) + c ∈ posSet I)) ∧ (g : ℕ) + w < m + 1 ∧
      IsCut L (y + 1)

theorem CellStartY.toAt {m p w a : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (h : CellStartY p w a L) : CellStartAt p w a L := by
  obtain ⟨C, I, W, g, y, R, hg, hcA, hC, hI, hs, -⟩ := h
  exact ⟨C, I, W, g, y, R, hg, hcA, hC, hI, hs⟩

theorem noLaterRows_of_cellStartY {m p w a : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} (h : CellStartY p w a L) :
    NoLaterRows m w a L := by
  obtain ⟨C, I, W, g, y, R, hg, hcA, hC, hI, hs, hy1⟩ := h
  rw [← hg]
  exact noLaterRows_of_cell_start R hcA hy1

/-- **The cuts of the proper board outside a positive component.** -/
theorem cuts_of_posComp {n : ℕ} (P : Profile n) {g y : ℕ} (hgy : g < y) (hy : y ≤ Prof.span P)
    (hpc : IsPosComp (profRows P, profCols P) g y) :
    IsCut (Prof.properPaddedInverse P) g ∧ IsCut (Prof.properPaddedInverse P) (y + 1) := by
  have hg1 : 1 ≤ g := by
    have := cols_pos _ (posComp_a hpc).1
    omega
  refine ⟨isCut_of_hAt_zero P hg1 (by omega) hpc.2.1, ?_⟩
  by_cases hys : y + 1 ≤ Prof.span P
  · exact isCut_of_hAt_zero P (by omega) hys hpc.2.2.2
  · intro k l hk hl
    unfold Operators.ext
    rw [dite_eq_right_iff]
    intro h
    omega

/-- **The plain read starts a cell at `g`.** -/
theorem cellStartY_of_posComp {n : ℕ} (P : Profile n) {g y p w : ℕ} (hgy : g < y)
    (hy : y ≤ Prof.span P) (hpc : IsPosComp (profRows P, profCols P) g y)
    (hyd : y = g + (p + w)) (hwp : w < p)
    (cw : IsCut (Prof.properPaddedInverse P) (w + 1))
    (cp : IsCut (Prof.properPaddedInverse P) p)
    (cpT : IsCut (antiT (Prof.properPaddedInverse P)) p)
    (hC : ∀ c, 1 ≤ c → c < p → (c ∈ profCols P ↔ g + c ∈ profCols P))
    (hI : ∀ c, c < p → (c ∈ profRows P ↔ g + c ∈ profRows P))
    (hCT : ∀ c, 1 ≤ c → c < p → (Prof.span P - c ∈ profRows P ↔ y - c ∈ profRows P))
    (hIT : ∀ c, c < p → (Prof.span P - c ∈ profCols P ↔ y - c ∈ profCols P)) :
    CellStartY p w g (Prof.properPaddedInverse P) := by
  have R := cellRead_of_posComp P hgy hy hpc hyd hwp cp cpT hC hI hCT hIT
  have posC : ∀ c, c ≤ Prof.span P →
      (c ∈ posSet (Finset.univ.image (Prof.properCol P)) ↔ c ∈ profCols P) :=
    fun c hc => mem_posSet_properCol P hc
  have posI : ∀ c, c ≤ Prof.span P →
      (c ∈ posSet (Finset.univ.image (Prof.properRow P)) ↔ c ∈ profRows P) :=
    fun c hc => mem_posSet_properRow P hc
  have hC' : ∀ c, 1 ≤ c → c < p → (c ∈ posSet (Finset.univ.image (Prof.properCol P)) ↔
      g + c ∈ posSet (Finset.univ.image (Prof.properCol P))) := fun c h1 h2 =>
    (posC c (by omega)).trans ((hC c h1 h2).trans (posC (g + c) (by omega)).symm)
  have hI' : ∀ c, c < p → (c ∈ posSet (Finset.univ.image (Prof.properRow P)) ↔
      g + c ∈ posSet (Finset.univ.image (Prof.properRow P))) := fun c h2 =>
    (posI c (by omega)).trans ((hI c h2).trans (posI (g + c) (by omega)).symm)
  obtain ⟨hcA, -⟩ := compInv_cuts_of_board R.comp R.hy hwp R.zero_not_col cw cp hC' hI'
  exact ⟨_, _, _, _, _, R, rfl, hcA, hC', hI', by simp only; omega,
    (cuts_of_posComp P hgy hy hpc).2⟩

/-- **The turned read starts a cell at `span - y`.** -/
theorem cellStartY_turn_of_posComp {n : ℕ} (P : Profile n) {g y p w : ℕ} (hgy : g < y)
    (hy : y ≤ Prof.span P) (hpc : IsPosComp (profRows P, profCols P) g y)
    (hyd : y = g + (p + w)) (hwp : w < p)
    (cwT : IsCut (antiT (Prof.properPaddedInverse P)) (w + 1))
    (cp : IsCut (Prof.properPaddedInverse P) p)
    (cpT : IsCut (antiT (Prof.properPaddedInverse P)) p)
    (hC : ∀ c, 1 ≤ c → c < p → (c ∈ profCols P ↔ g + c ∈ profCols P))
    (hI : ∀ c, c < p → (c ∈ profRows P ↔ g + c ∈ profRows P))
    (hCT : ∀ c, 1 ≤ c → c < p → (Prof.span P - c ∈ profRows P ↔ y - c ∈ profRows P))
    (hIT : ∀ c, c < p → (Prof.span P - c ∈ profCols P ↔ y - c ∈ profCols P)) :
    CellStartY p w (Prof.span P - y) (antiT (Prof.properPaddedInverse P)) := by
  have R := (cellRead_of_posComp P hgy hy hpc hyd hwp cp cpT hC hI hCT hIT).turn
  have posC : ∀ c, c ≤ Prof.span P →
      (c ∈ posSet (Finset.univ.image (Prof.properCol P)) ↔ c ∈ profCols P) :=
    fun c hc => mem_posSet_properCol P hc
  have posI : ∀ c, c ≤ Prof.span P →
      (c ∈ posSet (Finset.univ.image (Prof.properRow P)) ↔ c ∈ profRows P) :=
    fun c hc => mem_posSet_properRow P hc
  have hrev : ((⟨y, by omega⟩ : Fin (Prof.span P + 1)).rev : ℕ) = Prof.span P - y := by
    simp only [Fin.val_rev]; omega
  have hCt : ∀ c, 1 ≤ c → c < p → (c ∈ posSet ((Finset.univ.image (Prof.properRow P)).map
        Fin.revPerm.toEmbedding) ↔
      (((⟨y, by omega⟩ : Fin (Prof.span P + 1)).rev : Fin _) : ℕ) + c ∈
        posSet ((Finset.univ.image (Prof.properRow P)).map Fin.revPerm.toEmbedding)) :=
    fun c h1 h2 => by
    rw [hrev, mem_posSet_map_rev (by omega), mem_posSet_map_rev (by omega),
      show Prof.span P - (Prof.span P - y + c) = y - c by omega]
    exact (posI _ (by omega)).trans ((hCT c h1 h2).trans (posI _ (by omega)).symm)
  have hIt : ∀ c, c < p → (c ∈ posSet ((Finset.univ.image (Prof.properCol P)).map
        Fin.revPerm.toEmbedding) ↔
      (((⟨y, by omega⟩ : Fin (Prof.span P + 1)).rev : Fin _) : ℕ) + c ∈
        posSet ((Finset.univ.image (Prof.properCol P)).map Fin.revPerm.toEmbedding)) :=
    fun c h2 => by
    rw [hrev, mem_posSet_map_rev (by omega), mem_posSet_map_rev (by omega),
      show Prof.span P - (Prof.span P - y + c) = y - c by omega]
    exact (posC _ (by omega)).trans ((hIT c h2).trans (posC _ (by omega)).symm)
  obtain ⟨hcA, -⟩ := compInv_cuts_of_board R.comp R.hy hwp R.zero_not_col cwT cpT hCt hIt
  have hgcut := (cuts_of_posComp P hgy hy hpc).1
  refine ⟨_, _, _, _, _, R, hrev, hcA, hCt, hIt, by simp only [Fin.val_rev]; omega, ?_⟩
  refine isCut_antiT_of _ ?_
  have : Prof.span P + 1 - ((⟨g, by omega⟩ : Fin (Prof.span P + 1)).rev + 1 : ℕ) = g := by
    simp only [Fin.val_rev]; omega
  rw [this]; exact hgcut

end SkewRestorationClock.Cell
