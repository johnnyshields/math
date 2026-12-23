/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CrossCell.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.CellStartOfComp

/-!
# The entries of a cell across the grid boundaries of reach below `p`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, proof): "In `𝒦` the rank-one term has no upper entry between different bands
except at the two extremes of the cell. [...] Thus at cross-band entries of reach below `p` the
paired source value and every covering cell contribution vanish."

For a cell read `[g, y]`, `y = g + p + w`, of a board `L`, the entries `(a, b)` of the projection
with `a < q ≤ b`, `b - a < p` vanish at the two boundaries `q = g`, `q = g + p` of the cell:

* a row `a < g` is cut off by the cut of `L` at `g`;
* a row `a = g + r`, `1 ≤ r < p`, is a row of the intrinsic projection `properP`
  (`bigP_row_eq_properP`), which has the cut of the cell inverse at `g + p`; the row `g` itself has
  reach `≥ p` at `q = g + p`;
* a column `b > y` is cut off by the cut of `L` after the cell.

`cell_crossZero` is this statement for a `CellRead`; `cellCross_plain` and `cellCross_turn` read it
off a positive component `[g, g + p + w]` of the flags of a profile, in the plain and in the turned
read, from the cuts of the board at `w + 1` and `p` and the window flags of the component.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Ribbon SkewRestorationClock.Grid SkewRestorationClock.Windows Matrix
  PowerSeries Finset

/-- **The crossing entries of reach below `p` at the boundary `g` or `g + p` of a cell vanish.** -/
theorem cell_crossZero {m p w : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} {W : LambdaField⟦X⟧} {g y : Fin (m + 1)}
    (R : CellRead (jtSeries : LambdaField⟦X⟧) L C I g y p w W)
    (hg : IsCut L g) (hcp : IsCut (compInv L g y) (g + p)) (hy1 : IsCut L (y + 1))
    {q : ℕ} (hq : q = g ∨ q = g + p) (a b : Fin (m + 1)) (ha : (a : ℕ) < q) (hb : q ≤ (b : ℕ))
    (hr : (b : ℕ) - (a : ℕ) < p) : projOp m L jtSeries a b = 0 := by
  have hy := R.hy
  have hwp := R.hwp
  rcases lt_or_ge (a : ℕ) g with hag | hag
  · exact cutAt_projOp_of_isCut L jtSeries hg a b hag (by omega)
  · have hq' : q = g + p := by
      rcases hq with h | h
      · omega
      · exact h
    obtain ⟨r, hr0⟩ : ∃ r, (a : ℕ) = (g : ℕ) + r := ⟨a - g, by omega⟩
    have hr1 : 1 ≤ r := by omega
    have hrp : r < p := by omega
    rcases le_or_gt (b : ℕ) y with hby | hby
    · have hlt : (g : ℕ) + r < m + 1 := by omega
      have hz : b ∈ Icc g y :=
        Finset.mem_Icc.mpr ⟨Fin.le_def.mpr (by omega), Fin.le_def.mpr hby⟩
      have e := bigP_row_eq_properP R (i := r) hr1 hrp hlt hz
      have hcp' : CutAt (properP jtSeries L g y) (g + p) := by
        rw [properP_eq_projOpOf]
        exact cutAt_projOpOf _ _ hcp
      have ha' : a = ⟨(g : ℕ) + r, hlt⟩ := Fin.ext hr0
      subst ha'
      rw [← bigP_eq_projOp jtSeries L, e]
      exact hcp' _ _ (by simp only; omega) (by omega)
    · exact cutAt_projOp_of_isCut L jtSeries hy1 a b (by omega) (by omega)

/-- **A cell of the plain read: the crossing entries at its two boundaries vanish.**  `[g, y]`,
`y = g + p + w`, is a positive component of the flags of `P`; the cuts of the proper board at
`w + 1` and `p` in both reads and the window flags of the component are those of the setting of
`lem:windows`. -/
theorem cellCross_plain {n : ℕ} (P : Profile n) {g y p w : ℕ} (hgy : g < y)
    (hy : y ≤ Prof.span P) (hpc : IsPosComp (profRows P, profCols P) g y)
    (hyd : y = g + (p + w)) (hwp : w < p)
    (cw : IsCut (Prof.properPaddedInverse P) (w + 1))
    (cp : IsCut (Prof.properPaddedInverse P) p)
    (cpT : IsCut (antiT (Prof.properPaddedInverse P)) p)
    (hC : ∀ c, 1 ≤ c → c < p → (c ∈ profCols P ↔ g + c ∈ profCols P))
    (hI : ∀ c, c < p → (c ∈ profRows P ↔ g + c ∈ profRows P))
    (hCT : ∀ c, 1 ≤ c → c < p → (Prof.span P - c ∈ profRows P ↔ y - c ∈ profRows P))
    (hIT : ∀ c, c < p → (Prof.span P - c ∈ profCols P ↔ y - c ∈ profCols P))
    {q : ℕ} (hq : q = g ∨ q = g + p) (a b : Fin (Prof.span P + 1)) (ha : (a : ℕ) < q)
    (hb : q ≤ (b : ℕ)) (hr : (b : ℕ) - (a : ℕ) < p) :
    projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries a b = 0 := by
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
  obtain ⟨-, hcA⟩ := compInv_cuts_of_board R.comp R.hy hwp R.zero_not_col cw cp hC' hI'
  obtain ⟨hg, hy1⟩ := cuts_of_posComp P hgy hy hpc
  exact cell_crossZero R hg hcA hy1 hq a b ha hb hr

/-- **A cell of the turned read: the crossing entries at its two boundaries vanish.**  The cell
`[g, y]` of the plain read is the cell `[span - y, span - g]` of the turned read; the boundaries are
`span - y` and `span - y + p`. -/
theorem cellCross_turn {n : ℕ} (P : Profile n) {g y p w : ℕ} (hgy : g < y)
    (hy : y ≤ Prof.span P) (hpc : IsPosComp (profRows P, profCols P) g y)
    (hyd : y = g + (p + w)) (hwp : w < p)
    (cwT : IsCut (antiT (Prof.properPaddedInverse P)) (w + 1))
    (cp : IsCut (Prof.properPaddedInverse P) p)
    (cpT : IsCut (antiT (Prof.properPaddedInverse P)) p)
    (hC : ∀ c, 1 ≤ c → c < p → (c ∈ profCols P ↔ g + c ∈ profCols P))
    (hI : ∀ c, c < p → (c ∈ profRows P ↔ g + c ∈ profRows P))
    (hCT : ∀ c, 1 ≤ c → c < p → (Prof.span P - c ∈ profRows P ↔ y - c ∈ profRows P))
    (hIT : ∀ c, c < p → (Prof.span P - c ∈ profCols P ↔ y - c ∈ profCols P))
    {q : ℕ} (hq : q = Prof.span P - y ∨ q = Prof.span P - y + p) (a b : Fin (Prof.span P + 1))
    (ha : (a : ℕ) < q) (hb : q ≤ (b : ℕ)) (hr : (b : ℕ) - (a : ℕ) < p) :
    projOp (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries a b = 0 := by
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
  obtain ⟨-, hcA⟩ := compInv_cuts_of_board R.comp R.hy hwp R.zero_not_col cwT cpT hCt hIt
  obtain ⟨hgcut, hycut⟩ := cuts_of_posComp P hgy hy hpc
  have hstart : IsCut (antiT (Prof.properPaddedInverse P))
      (((⟨y, by omega⟩ : Fin (Prof.span P + 1)).rev : Fin _) : ℕ) := by
    refine isCut_antiT_of _ ?_
    rw [hrev, show Prof.span P + 1 - (Prof.span P - y) = y + 1 by omega]
    exact hycut
  have hend : IsCut (antiT (Prof.properPaddedInverse P))
      ((((⟨g, by omega⟩ : Fin (Prof.span P + 1)).rev : Fin _) : ℕ) + 1) := by
    refine isCut_antiT_of _ ?_
    have : Prof.span P + 1 - ((⟨g, by omega⟩ : Fin (Prof.span P + 1)).rev + 1 : ℕ) = g := by
      simp only [Fin.val_rev]; omega
    rw [this]; exact hgcut
  refine cell_crossZero R hstart hcA hend (q := q) ?_ a b ha hb hr
  rw [hrev]
  exact hq

end SkewRestorationClock.Cell
