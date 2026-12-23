/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/AdmCellSpan.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.AdmCellFacts
import SkewRestorationClock.Cell.FreeStopSpanLocal
import SkewRestorationClock.Cell.FreeStopHeights
import SkewRestorationClock.Grid.EndCutsLt

/-!
# A spanning first head in the cell setting is a stop

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`, two free first heads, `lem:span-head`): "A spanning pair is a stop by the residue
proof of `lem:span-head`."

`incl_of_corner_cell`: in the cell setting with the earliest start `k ≥ 2`, if the plain corner of the
mate board at the first head, `L[p, p + w]`, is nonzero, the first head has the initial inclusion
`Incl`.  The six heights of the source that `incl_of_chart_corner` takes are derived: the cuts of the
source at `w + 1` and `M p` (`chart_source_end_cuts_of_lt`), the heights of the outer at `1` and `M - 2`
from the free first and last internal heads of the mate (`free_heads_heights`), and the identifications
of `chart_facts`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

theorem incl_of_corner_cell {r kk p w M k : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kk)
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M)
    (hspan : Prof.span P₂ = Prof.span P₁) (hk2 : 2 ≤ k) (hkM : k < M)
    (hsK : Prof.span K = p + w)
    (hini : ∀ j, j < p → wordX P₂.cells j = wordX K.cells j ∧ wordY P₂.cells j = wordY K.cells j)
    (hterm : ∀ c, c < p → wordX P₂.cells (Prof.span P₂ - c) = wordX K.cells (p + w - c) ∧
      wordY P₂.cells (Prof.span P₂ - c) = wordY K.cells (p + w - c))
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w))
    (hKwin : ∀ g, IsPosComp (profRows P₂, profCols P₂) g (g + (p + w)) →
      (∀ x, 1 ≤ x → x ≤ p + w → (g + x ∈ profCols P₂ ↔ x ∈ profCols K)) ∧
        (∀ x, x < p + w → (g + x ∈ profRows P₂ ↔ x ∈ profRows K)))
    (hearlyP : ∀ a l, LargeComp P₂ p w a l → k ≤ a)
    (hearlyT : ∀ a l, LargeComp P₂ p w a l → k ≤ M - (a + l))
    (hattain : (∃ l, LargeComp P₂ p w k l) ∨ ∃ a l, LargeComp P₂ p w a l ∧ a + l = M - k)
    (hw0 : 0 < w)
    (hcorner : Operators.blk (castBoard P₂ hspan) (1 * p) (1 * p) (w + 1) 0 (Fin.last w) ≠ 0)
    (D : EnterBoardData (Prof.span P₁) w p) (hLH : D.LH = castBoard P₂ hspan)
    (hw00 : 0 + (w + 1) ≤ Prof.span P₁ + 1) :
    Incl w p hw00 D.hws D.CH D.IH := by
  classical
  subst hwid
  obtain ⟨hfc, cbM, -, -, -⟩ := cellSetting_facts K hS hχ hch hper rfl hM hspan hk2 hkM hsK hini
    hterm hcells hKwin hearlyP hearlyT hattain
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hM] at hspF hM2
  have hsp : Prof.span P₁ = M * p + χ.ω.width := (Prof.span_cells (P := P₁)).symm.trans hspF
  have hfr := free_before_start hearlyP hearlyT 1 le_rfl (by omega)
  have cR : IsCut (castBoard P₂ hspan) (p + (χ.ω.width + 1)) := by
    have := (hfc 1 (by omega) hfr.1).2
    rwa [one_mul] at this
  have cL : IsCut (castBoard P₂ hspan) ((M - 1) * p) := (hfc (M - 1) (by omega) hfr.2).1
  obtain ⟨hh1, hh⟩ := free_heads_heights ⟨hχ, hper⟩ hch P₁ P₂ 0
    (SkewGluing.translate_zero).symm hS hspan cR (by rw [hM]; exact cL)
  rw [hM] at hh
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  obtain ⟨-, -, -, -, hfacts⟩ := chart_facts P₁.isConnectedSkew_cells hχ hch hper rfl hp2
    (by omega : 2 ≤ M' + 1) hwp hspF
  obtain ⟨⟨e1, -⟩, -, -, ⟨e4, -⟩⟩ := chart_source_end_cuts_of_lt (P₁ := P₁) (P₂ := P₁) rfl hχ hch
    hper rfl hp2 (by omega) hwp hspF
  have hpM : p ≤ (M' + 1) * p := Nat.le_mul_of_pos_left p (by omega)
  have hA : heightB P₁.cells χ.ω.width = 1 :=
    heightB_of_isCut P₁ (k := χ.ω.width) (by omega) (by simpa using e1)
  have hB : heightB P₁.cells ((M' + 1) * p - 1) = 1 := by
    have h' : (M' + 1) * p - 1 + 1 = (M' + 1) * p := by
      have := Nat.mul_le_mul_right p (show 1 ≤ M' + 1 by omega); omega
    exact heightB_of_isCut P₁ (k := (M' + 1) * p - 1) (by omega) (by rw [h']; exact e4)
  have f0 := hfacts 0 (by omega)
  have f1 := hfacts 1 (by omega)
  have fM1 := hfacts M' (by omega)
  have fM2 := hfacts (M' - 1) (by omega)
  have hC : heightB P₁.cells (1 * p - 1) = 1 := by
    have := f0.2.1
    simp only [zero_mul, zero_add, one_mul] at this
    rw [one_mul, ← this]; exact hA
  have hD : heightB P₁.cells (1 * p + χ.ω.width) = 1 := by
    have := f1.1
    rw [one_mul] at this ⊢
    rw [← this]; exact hh1
  have hE : heightB P₁.cells (M' * p + χ.ω.width) = 1 := by
    rw [fM1.2.1]; exact hB
  have hF : heightB P₁.cells (M' * p - 1) = 1 := by
    have h2 := fM2.2.1
    have h3 := fM2.1
    rw [show M' - 1 + 1 = M' by omega] at h2
    rw [← h2, ← h3]
    have : M' + 1 - 2 = M' - 1 := by omega
    rw [this] at hh; exact hh
  exact incl_of_chart_corner ⟨hχ, hper⟩ hch P₁ P₂ 0 (SkewGluing.translate_zero).symm hS hspan
    (t := 1) rfl hA (by rw [hM]; exact hB) hC hD (by rw [hM]; simpa using hE)
    (by rw [hM]; simpa using hF) (by rw [hM]; omega) hw0 hcorner D hLH hw00

end SkewRestorationClock.Cell
