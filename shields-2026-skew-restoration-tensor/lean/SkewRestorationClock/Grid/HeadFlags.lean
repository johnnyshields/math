/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/HeadFlags.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.NativeLineChart
import SkewRestorationClock.Grid.FreeHeadNativeHeld
import SkewRestorationClock.Strip.WordsWindows
import SkewRestorationClock.Cell.AdmitBoard

/-!
# The end caps as the image of the flags of a padded inverse of the end window

Formalizes `shields-2026-skew-restoration-clock.tex`, the proof of `thm:pitch` (the line condition of a free
head), in the form needed by `nativeLineData_of_chart_source`: the raw lists of the head at the first and last
window are the images of the flags of the principal block of the proper padded inverse.

* `headLists_zero_flags`: the initial head lists are `(rows, insert 0 cols)` for the window selections
  of the proper rows and columns in `[0, w]` (column `0` restored).
* `headLists_last_flags`: for the last window, `rev` of the head's rows is `insert 0` of `rev` of the selected
  rows (the last row restored) and `rev` of the head's columns is `rev` of the selected columns.
* `nativeLineData_of_chart_cuts`: `NativeLineData` for the two neutral heads of a base slot from the cap
  table of the two end heads and the cuts of the proper padded inverse at `w + 1` and `M p`, with the initial
  board `LA` the block at `0` and the initial board `LJ` of the turned read the turn of the terminal block.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Compensation PowerSeries Matrix

/-- **The initial head lists from the window selections.** -/
theorem headLists_zero_flags {n : ℕ} (P : Profile n) {p w : ℕ}
    (hw : 0 + (w + 1) ≤ Prof.span P + 1) (hlt : w < Prof.span P) :
    headLists (wordX P.cells) (wordY P.cells) p w 0 =
      ((winSel 0 w hw (Finset.univ.image (Prof.properRow P))).image Fin.val,
        insert 0 ((winSel 0 w hw (Finset.univ.image (Prof.properCol P))).image Fin.val)) := by
  have h1 := winSel_rows_map_zero (p := p) P hw hlt
  have h2 := winSel_cols_map_zero (p := p) P hw
  have h0 : 0 ∈ (headLists (wordX P.cells) (wordY P.cells) p w 0).2 := by
    rw [headLists_eq_flags P (by omega)]
    simp
  refine Prod.ext ?_ ?_
  · rw [← h1, Finset.map_eq_image]; rfl
  · have : (winSel 0 w hw (Finset.univ.image (Prof.properCol P))).image Fin.val =
        ((headLists (wordX P.cells) (wordY P.cells) p w 0).2).erase 0 := by
      rw [← h2, Finset.map_eq_image]; rfl
    rw [this, Finset.insert_erase h0]

/-- Column `0` is not a selected column of the first window. -/
theorem zero_notMem_winSel_cols {n : ℕ} (P : Profile n) {w : ℕ} (hw : 0 + (w + 1) ≤ Prof.span P + 1) :
    (0 : Fin (w + 1)) ∉ winSel 0 w hw (Finset.univ.image (Prof.properCol P)) := by
  intro h
  have := (mem_winSel_cols P hw 0).mp h
  simp at this

/-- **The terminal head lists from the window selections.**  The last window `[M p, M p + w]` has
`M p + w = span`; reversing the head's rows gives the selected rows reversed with `0` restored (the last row),
and reversing its columns gives the selected columns reversed. -/
theorem headLists_last_flags {n : ℕ} (P : Profile n) {p w M : ℕ}
    (hw : M * p + (w + 1) ≤ Prof.span P + 1) (hlast : M * p + w = Prof.span P) (hpos : 0 < M * p) :
    ((Finset.univ.filter fun r : Fin (w + 1) =>
        (r : ℕ) ∈ (headLists (wordX P.cells) (wordY P.cells) p w M).1).map Fin.revPerm.toEmbedding =
      insert 0 ((winSel (M * p) w hw (Finset.univ.image (Prof.properRow P))).map
        Fin.revPerm.toEmbedding)) ∧
    ((Finset.univ.filter fun c : Fin (w + 1) =>
        (c : ℕ) ∈ (headLists (wordX P.cells) (wordY P.cells) p w M).2).map Fin.revPerm.toEmbedding =
      (winSel (M * p) w hw (Finset.univ.image (Prof.properCol P))).map Fin.revPerm.toEmbedding) ∧
    (0 : Fin (w + 1)) ∉ (winSel (M * p) w hw (Finset.univ.image (Prof.properRow P))).map
        Fin.revPerm.toEmbedding := by
  have hr := winSel_rows_map_last (p := p) P hw hlast
  have hc := winSel_cols_map (P := P) (p := p) hw hpos
  have hwT : w ∈ (headLists (wordX P.cells) (wordY P.cells) p w M).1 := by
    rw [headLists_eq_flags P (by omega)]
    simp [hlast]
  refine ⟨?_, ?_, ?_⟩
  · have e : (Finset.univ.filter fun r : Fin (w + 1) =>
        (r : ℕ) ∈ (headLists (wordX P.cells) (wordY P.cells) p w M).1) =
        insert (Fin.last w) (winSel (M * p) w hw (Finset.univ.image (Prof.properRow P))) := by
      ext x
      have hx : x ∈ winSel (M * p) w hw (Finset.univ.image (Prof.properRow P)) ↔
          (x : ℕ) ∈ ((headLists (wordX P.cells) (wordY P.cells) p w M).1).erase w := by
        rw [← hr]
        exact (Finset.mem_map' Fin.valEmbedding).symm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hx,
        Finset.mem_erase]
      constructor
      · intro h
        by_cases hxw : (x : ℕ) = w
        · left; exact Fin.ext (by simpa using hxw)
        · right; exact ⟨hxw, h⟩
      · rintro (rfl | ⟨-, h⟩)
        · simpa using hwT
        · exact h
    rw [e, Finset.map_insert]
    simp
  · have e : (Finset.univ.filter fun c : Fin (w + 1) =>
        (c : ℕ) ∈ (headLists (wordX P.cells) (wordY P.cells) p w M).2) =
        winSel (M * p) w hw (Finset.univ.image (Prof.properCol P)) := by
      ext x
      rw [← hc]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Finset.mem_map' Fin.valEmbedding
    rw [e]
  · intro h
    rw [Finset.mem_map_equiv] at h
    have h' := (mem_winSel_rows P hw _).mp h
    simp only [Fin.revPerm_symm, Fin.rev_zero] at h'
    exact h'.2 (by simp [hlast])

/-- **`NativeLineData` at the free head of a base slot from the end cuts.**  `P` is the proper board of the
mate, `M p + w = span`, the cap table identification of the two end heads (`hI`, `hT`) and the cuts of the proper
padded inverse at `w + 1` and `M p` give the padded initial boards `LA = blk 0 0 (w + 1)` and
`LJ = antiT (blk (M p) (M p) (w + 1))` with the flags of the end caps.  The remaining input is the line
condition (L5). -/
theorem nativeLineData_of_chart_cuts {r p w M j : ℕ} (P : Profile (r + 1))
    {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ} (hbase : IsBase cs s t R C)
    (hspan : M * p + w = Prof.span P) (hpos : 0 < M * p)
    (hcut1 : IsCut (Prof.properPaddedInverse P) (w + 1))
    (hcut2 : IsCut (Prof.properPaddedInverse P) (M * p))
    (hI : headLists (wordX P.cells) (wordY P.cells) p w 0 = slotHead cs s t R C 0 1)
    (hT : headLists (wordX P.cells) (wordY P.cells) p w M = slotHead cs s t R C 1 0)
    (hline : ∀ L₀ L₁ : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField,
      IsPaddedInverse (mulMat w jtSeries) L₀
        (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ (slotHead cs s t R C 0 0).2)
        (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ (slotHead cs s t R C 0 0).1) →
      IsPaddedInverse (mulMat w jtSeries) L₁
        (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ (slotHead cs s t R C 1 1).2)
        (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ (slotHead cs s t R C 1 1).1) →
      ∃ e : LambdaField, projOpOf
        (Operators.blk (Prof.properPaddedInverse P) (j * p) (j * p) (w + 1)) jtSeries
        (unitU w (Operators.blk (Prof.properPaddedInverse P) 0 0 (w + 1)) jtSeries) -
          projOpOf L₀ jtSeries
            (unitU w (Operators.blk (Prof.properPaddedInverse P) 0 0 (w + 1)) jtSeries) =
          e • E0 w (jtSeries *
            unitU w (Operators.blk (Prof.properPaddedInverse P) 0 0 (w + 1)) jtSeries *
            unitU w (antiT (Operators.blk (Prof.properPaddedInverse P) (M * p) (M * p) (w + 1)))
              jtSeries)) :
    ∃ (W U : LambdaField⟦X⟧) (I T : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField),
      constantCoeff W ≠ 0 ∧ constantCoeff U ≠ 0 ∧ constantCoeff (jtSeries * U) ≠ 0 ∧
      NativeLineData (p := p) P j W U I T (slotHead cs s t R C 0 0) (slotHead cs s t R C 1 1) := by
  have hw0 : 0 + (w + 1) ≤ Prof.span P + 1 := by omega
  have hwM : M * p + (w + 1) ≤ Prof.span P + 1 := by omega
  have hlt : w < Prof.span P := by omega
  have hL := Prof.isPaddedInverse_properPaddedInverse P
  have hA := isPaddedInverse_blk hL hw0 (Cell.isCut_zero _) (by simpa using hcut1)
  have hB := isPaddedInverse_blk hL hwM hcut2
    (by rw [show M * p + (w + 1) = Prof.span P + 1 by omega]; exact Cell.isCut_top _)
  have hJ := hB.antiT
  rw [antiT_mulMat] at hJ
  obtain ⟨f1, f2, f3⟩ := headLists_last_flags P hwM hspan hpos
  exact nativeLineData_of_chart_source P hbase hA hJ (zero_notMem_winSel_cols P hw0) f3
    (by rw [← hI]; exact headLists_zero_flags P hw0 hlt) (by rw [← hT]; exact f1)
    (by rw [← hT]; exact f2) hline

end SkewRestorationClock.Grid
