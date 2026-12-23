/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/NoLaterRowsCell.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeStopStartCell
import SkewRestorationClock.Grid.PrivateBands

/-!
# The positive rows of a head see no later input: by the cut of a free head or at a cell start

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:free-stop`): "These rows see no later inputs, by the cut for a free head or the border
expression at a start", and «The whole cell and the first internal head» (`eq:border`,
`eq:cell-blocks`).

* `noLaterRows_of_cut`: the cut of `L` at `a + w + 1` gives `NoLaterRows` at `a` (a free head).
* `bigP_row_eq_properP`: for a cell read `[g, y]`, the entry `(g + i, z)`, `1 ≤ i < p`, `z ∈ [g, y]`,
  of the projection of the board is that of the intrinsic projection `properP` of the cell (the
  border term of `eq:border` has first factor `[z^i] Q = 0`).
* `noLaterRows_of_cell_start`: at the start `g` of a cell with the cut of its inverse after the first
  window and the cut of the board after the cell, the rows `1, …, w` of the window at `g` of the
  projection have no input beyond the window: inside the cell they are rows of `properP`, which
  inherits the cut of `compInv`; beyond the cell, the cut of the board.

No unit comparison with the source enters.  Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Ribbon SkewRestorationClock.Grid SkewRestorationClock.Windows Matrix
  PowerSeries Finset

/-- **A cut at the end of the window gives the rows.** -/
theorem noLaterRows_of_cut {m w a : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (h : IsCut L (a + (w + 1))) : NoLaterRows m w a L := by
  intro i l h1 h2 h3
  by_cases hm : i < m + 1 ∧ l < m + 1
  · have := cutAt_projOp_of_isCut L jtSeries h ⟨i, hm.1⟩ ⟨l, hm.2⟩ (by simp only; omega)
      (by simp only; omega)
    rw [show Operators.ext (projOp m L jtSeries) i l = projOp m L jtSeries ⟨i, hm.1⟩ ⟨l, hm.2⟩ from
      ext_fin _ ⟨i, hm.1⟩ ⟨l, hm.2⟩]
    exact this
  · unfold Operators.ext
    rw [dif_neg hm]

/-- **The rows `i ≥ 1` of the projection of a board inside a cell are those of `properP`.** -/
theorem bigP_row_eq_properP {m p w : ℕ} {H : LambdaField⟦X⟧}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    {g y : Fin (m + 1)} {W : LambdaField⟦X⟧} (R : CellRead H L C I g y p w W) {i : ℕ}
    (hi1 : 1 ≤ i) (hip : i < p) (hlt : (g : ℕ) + i < m + 1) {z : Fin (m + 1)}
    (hz : z ∈ Icc g y) :
    bigP H L ⟨(g : ℕ) + i, hlt⟩ z = properP H L g y ⟨(g : ℕ) + i, hlt⟩ z := by
  have hy := R.hy
  have hx : (⟨(g : ℕ) + i, hlt⟩ : Fin (m + 1)) ∈ Icc g y :=
    Finset.mem_Icc.mpr ⟨Fin.mk_le_mk.mpr (by omega), Fin.mk_le_mk.mpr (by have := R.hwp; omega)⟩
  have hbr := block_rank_one R.comp (isLower_toep' (uSer H L)⁻¹) (isLower_toep' (H * uSer H L))
    R.hAd R.hBd hx hz
  unfold bigP properP
  rw [hbr, first_factor R.comp _ hx]
  simp only [Nat.add_sub_cancel_left]
  rw [mul_comm (uSer H L)⁻¹, R.coeffQ (k := i) hip, if_neg (by omega), zero_mul, add_zero]

/-- **The rows `1, …, w` of the window at the start of a cell see no later input.** -/
theorem noLaterRows_of_cell_start {m p w : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} {W : LambdaField⟦X⟧} {g y : Fin (m + 1)}
    (R : CellRead (jtSeries : LambdaField⟦X⟧) L C I g y p w W)
    (hcA : IsCut (compInv L g y) (g + (w + 1))) (hy1 : IsCut L (y + 1)) :
    NoLaterRows m w g L := by
  intro i l h1 h2 h3
  have hy := R.hy
  have hwp := R.hwp
  by_cases hm : i < m + 1 ∧ l < m + 1
  · rcases le_or_gt l y with hly | hly
    · obtain ⟨r, hr⟩ : ∃ r, i = (g : ℕ) + r := ⟨i - g, by omega⟩
      have hlt : (g : ℕ) + r < m + 1 := by omega
      have hz : (⟨l, hm.2⟩ : Fin (m + 1)) ∈ Icc g y :=
        Finset.mem_Icc.mpr ⟨Fin.mk_le_mk.mpr (by omega), Fin.mk_le_mk.mpr hly⟩
      have e := bigP_row_eq_properP R (i := r) (by omega) (by omega) hlt hz
      have hcp : CutAt (properP jtSeries L g y) (g + (w + 1)) := by
        rw [properP_eq_projOpOf]
        exact cutAt_projOpOf _ _ hcA
      rw [show Operators.ext (projOp m L jtSeries) i l = projOp m L jtSeries ⟨i, hm.1⟩ ⟨l, hm.2⟩ from ext_fin _ ⟨i, hm.1⟩ ⟨l, hm.2⟩, show (⟨i, hm.1⟩ : Fin (m + 1)) = ⟨(g : ℕ) + r, hlt⟩ from Fin.ext hr]
      rw [← bigP_eq_projOp, e]
      exact hcp _ _ (by simp only; omega) (by simp only; omega)
    · have := cutAt_projOp_of_isCut L jtSeries hy1 ⟨i, hm.1⟩ ⟨l, hm.2⟩ (by simp only; omega)
        (by simp only; omega)
      rw [show Operators.ext (projOp m L jtSeries) i l = projOp m L jtSeries ⟨i, hm.1⟩ ⟨l, hm.2⟩ from ext_fin _ ⟨i, hm.1⟩ ⟨l, hm.2⟩]; exact this
  · unfold Operators.ext
    rw [dif_neg hm]

end SkewRestorationClock.Cell
