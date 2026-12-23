/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/TwoStartsKBoard.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.TwoStartsFromSource
import SkewRestorationClock.Cell.N17Unique

/-!
# The child board of a cell component is the proper board of `K`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`): every cell component of the mate is a translate of the diagram `K` of `lem:windows`,
so the proper inverse of a component (its child board) is the proper board of `K`.

`castBoard_padded`: the proper board of a profile `P`, transported to the span `m'`, is a padded
inverse with the selections `{j | j ∈ profCols P}` and `{j | j ∈ profRows P}`.
`child_eq_board`: the shifted block of the proper inverse of a component `[g, y]`, `y = g + (p +
w)`,
is any padded inverse `Y` of the square of span `p + w` whose selections are those of the component
(the flags of `g + x` in `(C ∩ [g, y]) \ {g}` and `(I ∩ [g, y]) \ {y}`): padded inverses are
determined by their selections.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows Matrix PowerSeries Finset

theorem mem_imageCol_iff {n : ℕ} (P : Profile n) (x : Fin (Prof.span P + 1)) :
    x ∈ Finset.univ.image (Prof.properCol P) ↔ (x : ℕ) ∈ profCols P := by
  rw [mem_profCols_iff]
  simp [Finset.mem_image, Fin.ext_iff]

theorem mem_imageRow_iff {n : ℕ} (P : Profile n) (x : Fin (Prof.span P + 1)) :
    x ∈ Finset.univ.image (Prof.properRow P) ↔ (x : ℕ) ∈ profRows P := by
  rw [mem_profRows_iff]
  simp [Finset.mem_image, Fin.ext_iff]

/-- **The proper board of a profile, transported to the span `m'`, with its selections as the
flags.** -/
theorem castBoard_padded {n : ℕ} (P : Profile n) {m' : ℕ} (h : Prof.span P = m') :
    IsPaddedInverse (mulMat m' (jtSeries : LambdaField⟦X⟧)) (castBoard P h)
      (Finset.univ.filter fun j : Fin (m' + 1) => (j : ℕ) ∈ profCols P)
      (Finset.univ.filter fun j : Fin (m' + 1) => (j : ℕ) ∈ profRows P) := by
  subst h
  have hP := Prof.isPaddedInverse_properPaddedInverse P
  have e1 : Finset.univ.image (Prof.properCol P) =
      Finset.univ.filter fun j : Fin (Prof.span P + 1) => (j : ℕ) ∈ profCols P := by
    ext j; exact (mem_imageCol_iff P j).trans (by simp)
  have e2 : Finset.univ.image (Prof.properRow P) =
      Finset.univ.filter fun j : Fin (Prof.span P + 1) => (j : ℕ) ∈ profRows P := by
    ext j; exact (mem_imageRow_iff P j).trans (by simp)
  rw [e1, e2] at hP
  exact hP

variable {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
  {C I : Finset (Fin (m + 1))} {W : LambdaField⟦X⟧}

/-- **The child board of a component is determined by its selections.** -/
theorem child_eq_board {g y : Fin (m + 1)} {p w : ℕ}
    (R : CellRead (jtSeries : LambdaField⟦X⟧) L C I g y p w W)
    {Y : Matrix (Fin (p + w + 1)) (Fin (p + w + 1)) LambdaField} {CY IY : Finset (Fin (p + w + 1))}
    (hY : IsPaddedInverse (mulMat (p + w) (jtSeries : LambdaField⟦X⟧)) Y CY IY)
    (hC : ∀ x : Fin (p + w + 1),
      (⟨(g : ℕ) + x, by have := R.hy; have := y.2; omega⟩ : Fin (m + 1)) ∈
        (C ∩ Icc g y).erase g ↔ x ∈ CY)
    (hI : ∀ x : Fin (p + w + 1),
      (⟨(g : ℕ) + x, by have := R.hy; have := y.2; omega⟩ : Fin (m + 1)) ∈
        (I ∩ Icc g y).erase y ↔ x ∈ IY) :
    Operators.blk (compInv L g y) g g (p + w + 1) = Y := by
  have hy := R.hy
  have hgm := y.2
  have hwg : (g : ℕ) + (p + w + 1) ≤ m + 1 := by omega
  have h' : IsPaddedInverse (mulMat m (jtSeries : LambdaField⟦X⟧)) (compInv L g y)
      ((C ∩ Icc g y).erase g) ((I ∩ Icc g y).erase y) := by
    rw [← toep_eq_mulMat_gen]; exact R.comp.compInv_isPaddedInverse
  have hb := isPaddedInverse_blk h' hwg (compInv_isCut_left L g y) (by
    have := compInv_isCut_right L g y
    rwa [show (g : ℕ) + (p + w + 1) = (y : ℕ) + 1 by omega])
  have e1 : (Finset.univ.filter fun j : Fin (p + w + 1) =>
      winEmb g (p + w) hwg j ∈ (C ∩ Icc g y).erase g) = CY := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hC x
  have e2 : (Finset.univ.filter fun j : Fin (p + w + 1) =>
      winEmb g (p + w) hwg j ∈ (I ∩ Icc g y).erase y) = IY := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hI x
  rw [e1, e2] at hb
  exact hb.unique hY

end SkewRestorationClock.Cell
