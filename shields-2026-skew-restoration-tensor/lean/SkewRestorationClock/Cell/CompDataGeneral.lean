/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CompDataGeneral.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2PairCellRead
import SkewRestorationClock.Windows.BordersWinSpanWindow

/-!
# The data of a positive component of the flags as a `CompData`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`): the cell `[g, y]` of a profile is a component of the padded inverse of the Toeplitz
square with its two outside cuts, the selected column `g`, the selected row `y` and the nonzero extreme
entry `L[g, y]`.

`compData_of_posComp`: for a profile `P` and a positive component `[g, y]` of its proper flags, `g < y`,
with the cuts of the proper board at `g` and `y + 1`, `CompData` holds for `toep` of `jtSeries`.  The
extreme entry is `corner_ne_zero_of_posComp_window`.  This is the general form of
`pairMate_compData`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Domino Matrix PowerSeries

/-- **`CompData` of a positive component of the flags, from its two outside cuts.** -/
theorem compData_of_posComp {n : ℕ} (P : Profile n) {g y : ℕ} (hgy : g < y) (hy : y ≤ Prof.span P)
    (h : IsPosComp (profRows P, profCols P) g y)
    (c1 : IsCut (Prof.properPaddedInverse P) g) (c2 : IsCut (Prof.properPaddedInverse P) (y + 1)) :
    CompData (toep (Prof.span P + 1) jtSeries) (Prof.properPaddedInverse P)
      (Finset.univ.image (Prof.properCol P)) (Finset.univ.image (Prof.properRow P))
      (⟨g, by omega⟩ : Fin (Prof.span P + 1)) (⟨y, by omega⟩ : Fin (Prof.span P + 1)) := by
  have hL := Prof.isPaddedInverse_properPaddedInverse P
  have memC : ∀ k : Fin (Prof.span P + 1),
      k ∈ Finset.univ.image (Prof.properCol P) ↔ (k : ℕ) ∈ profCols P := fun k =>
    (mem_image_col P k).trans (mem_profCols_iff P k).symm
  have memR : ∀ k : Fin (Prof.span P + 1),
      k ∈ Finset.univ.image (Prof.properRow P) ↔ (k : ℕ) ∈ profRows P := fun k =>
    (mem_image_row P k).trans (mem_profRows_iff P k).symm
  rw [toep_eq_mulMat_gen]
  refine ⟨fun i c hic => ?_, hL, fun x k hx hk => ?_, fun x k hx hk => ?_, ?_, ?_, ?_, ?_⟩
  · simp only [mulMat, Matrix.of_apply]
    rw [if_neg (by have := Fin.lt_def.mp hic; omega)]
  · have := c1 x k (by have := Fin.lt_def.mp hx; simpa using this)
      (by have := Fin.le_def.mp hk; simpa using this)
    simp only [Operators.ext] at this
    rw [dif_pos ⟨x.2, k.2⟩] at this
    simpa using this
  · have := c2 x k (by have := Fin.le_def.mp hx; simp at this; omega)
      (by have := Fin.lt_def.mp hk; simp at this; omega)
    simp only [Operators.ext] at this
    rw [dif_pos ⟨x.2, k.2⟩] at this
    simpa using this
  · rw [memC]; exact (posComp_a h).1
  · rw [memR]; exact (posComp_b h).1
  · exact Fin.mk_le_mk.mpr hgy.le
  · have hne := corner_ne_zero_of_posComp_window P (a := g) (w := y - g) (by omega)
      (by omega) c1 (by have : g + (y - g + 1) = y + 1 := by omega
                        rw [this]; exact c2)
      (by have : g + (y - g) = y := by omega
          rw [this]; exact h)
    have hb : Operators.blk (Prof.properPaddedInverse P) g g (y - g + 1) 0 (Fin.last (y - g)) =
        Prof.properPaddedInverse P ⟨g, by omega⟩ ⟨y, by omega⟩ := by
      simp only [Operators.blk, Matrix.of_apply, Operators.ext, Fin.val_zero, add_zero,
        Fin.val_last]
      rw [dif_pos ⟨by omega, by omega⟩]
      exact congrArg₂ (fun a b => Prof.properPaddedInverse P a b) (Fin.ext (by simp))
        (Fin.ext (by simp; omega))
    rwa [hb] at hne

end SkewRestorationClock.Cell
