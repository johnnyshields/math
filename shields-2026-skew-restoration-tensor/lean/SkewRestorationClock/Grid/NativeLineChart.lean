/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/NativeLineChart.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.TerminalCap
import SkewRestorationClock.Compensation.Comp2Between

/-!
# `NativeLineData` at a free head of a chart source

Formalizes `shields-2026-skew-restoration-clock.tex`, the proof of `thm:pitch` (the free head is native: (L3)-(L5)
of the line step), from the neutral heads lying between the real caps (`neutral_between`).

`nesting_of_between`: if `X` lies between the initial cap `(IA, insert 0 CA)` and a terminal cap `T` whose
reversal is `(IJ, insert 0 CJ)`, then both nestings of `lem:include` (initial: `IA ⊆ X.1`, `X.2 ⊆ insert 0 CA`;
terminal: `IJ ⊆ rev X.2`, `rev X.1 ⊆ insert 0 CJ`) hold, in the flag form of `nativeLineData_of_inclusions`.
`nativeLineData_of_chart_source`: `NativeLineData` for the two neutral heads of a base slot, from the cap-table
identification of the two initial boards and the line condition (L5).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Compensation
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows PowerSeries Matrix

/-- **Both nestings of `lem:include` from `BetweenCaps`.** -/
theorem nesting_of_between {w : ℕ} {IA CA IJ CJ : Finset (Fin (w + 1))}
    {I T X : Finset ℕ × Finset ℕ}
    (hI : I = (IA.image Fin.val, insert 0 (CA.image Fin.val)))
    (hT1 : (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ T.1).map Fin.revPerm.toEmbedding =
      insert 0 CJ)
    (hT2 : (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ T.2).map Fin.revPerm.toEmbedding = IJ)
    (hX : BetweenCaps I T X) :
    (IA ⊆ Finset.univ.filter (fun r : Fin (w + 1) => (r : ℕ) ∈ X.1) ∧
        (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ X.2) ⊆ insert 0 CA) ∧
      (IJ ⊆ (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ X.2).map Fin.revPerm.toEmbedding ∧
        (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ X.1).map Fin.revPerm.toEmbedding ⊆
          insert 0 CJ) := by
  obtain ⟨h1, h2, h3, h4⟩ := hX
  subst hI
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact h1 (Finset.mem_image_of_mem Fin.val hi)
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    have := h4 hc
    simp only [Finset.mem_insert, Finset.mem_image] at this ⊢
    rcases this with h0 | ⟨c', hc', hcc⟩
    · left; exact Fin.ext (by simpa using h0)
    · right; rwa [← Fin.val_injective hcc]
  · rw [← hT2]
    refine Finset.map_subset_map.mpr fun c hc => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact h3 hc
  · rw [← hT1]
    refine Finset.map_subset_map.mpr fun r hr => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact h2 hr

/-- **`NativeLineData` at the free head of a base slot.**  `LA` is the initial head board of the plus read and
`LJ` the initial head board of the turned read, both padded inverses of `H` of local size `w + 1` with column `0`
not a cut column.  The identification of their flags with the cap table is the hypotheses `hI` (the initial cap of
the slot is `(IA, insert 0 CA)`) and `hT1`, `hT2` (the reversed terminal cap is `(IJ, insert 0 CJ)`).  The input
`hline` is (L5). -/
theorem nativeLineData_of_chart_source {r p w j : ℕ} (PH : Profile (r + 1))
    {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ} (hbase : IsBase cs s t R C)
    {LA LJ : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    {CA IA CJ IJ : Finset (Fin (w + 1))}
    (hA : IsPaddedInverse (mulMat w jtSeries) LA CA IA)
    (hJ : IsPaddedInverse (mulMat w jtSeries) LJ CJ IJ) (h0A : 0 ∉ CA) (h0J : 0 ∉ CJ)
    (hI : slotHead cs s t R C 0 1 = (IA.image Fin.val, insert 0 (CA.image Fin.val)))
    (hT1 : (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ (slotHead cs s t R C 1 0).1).map
      Fin.revPerm.toEmbedding = insert 0 CJ)
    (hT2 : (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ (slotHead cs s t R C 1 0).2).map
      Fin.revPerm.toEmbedding = IJ)
    (hline : ∀ L₀ L₁ : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField,
      IsPaddedInverse (mulMat w jtSeries) L₀
        (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ (slotHead cs s t R C 0 0).2)
        (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ (slotHead cs s t R C 0 0).1) →
      IsPaddedInverse (mulMat w jtSeries) L₁
        (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ (slotHead cs s t R C 1 1).2)
        (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ (slotHead cs s t R C 1 1).1) →
      ∃ e : LambdaField, projOpOf
        (Operators.blk (Prof.properPaddedInverse PH) (j * p) (j * p) (w + 1)) jtSeries
        (unitU w LA jtSeries) - projOpOf L₀ jtSeries (unitU w LA jtSeries) =
          e • E0 w (jtSeries * unitU w LA jtSeries * unitU w LJ jtSeries)) :
    ∃ (W U : LambdaField⟦X⟧) (I T : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField),
      constantCoeff W ≠ 0 ∧ constantCoeff U ≠ 0 ∧ constantCoeff (jtSeries * U) ≠ 0 ∧
      NativeLineData (p := p) PH j W U I T (slotHead cs s t R C 0 0) (slotHead cs s t R C 1 1) := by
  obtain ⟨hb0, hb1⟩ := neutral_between hbase
  exact nativeLineData_of_inclusions PH hA hJ h0A h0J _ _
    (nesting_of_between hI hT1 hT2 hb0) (nesting_of_between hI hT1 hT2 hb1) hline

end SkewRestorationClock.Grid
