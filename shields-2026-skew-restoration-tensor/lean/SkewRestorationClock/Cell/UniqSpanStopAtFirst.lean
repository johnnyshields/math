/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/UniqSpanStopAtFirst.lean (closure of the clock's thm_pitch)

import SkewRestorationClock.Cell.UniqSpanStopAt
import SkewRestorationClock.Cell.UniqFirstInputs

/-!
# A spanning head before the earliest cell start is a stop of the board data

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`, `lem:span-head`): "A spanning pair is a stop by the residue proof of `lem:span-head`."

`stopAt_of_spanning_cell_first`: in the cell setting with the earliest start `k`, a head `j₀`, `2 ≤ j₀ < k`, whose
plain mate corner is nonzero is a stop of the board data `D` of the first head (`StopAt D j₀`).  This is the
stop used inside `lem_free_stop_at_spanning_first`, stated for a given `D`.

The initial input is `hib : HiniBlocks P₁ P₂ hspan w`: the principal blocks at the window `0` of the plain and of the turned projections of the source and of the mate agree.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix


set_option maxHeartbeats 1600000 in
theorem stopAt_of_spanning_cell_first {r kk p w M k j₀ : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kk)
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
    (hib : HiniBlocks P₁ P₂ hspan w)
    (hw0 : 0 < w) (hj₀ : 2 ≤ j₀) (hj₀k : j₀ < k)
    (hspanning : Operators.blk (castBoard P₂ hspan) (j₀ * p) (j₀ * p) (w + 1) 0 (Fin.last w) ≠ 0)
    (D : EnterBoardData (Prof.span P₁) w p) (hLF : D.LF = Prof.properPaddedInverse P₁)
    (hLH : D.LH = castBoard P₂ hspan) : StopAt D j₀ := by
  classical
  obtain ⟨hfc, cbM, hpE, hfreeP, hfreeM⟩ := cellSetting_facts K hS hχ hch hper hwid hM hspan hk2 hkM
    hsK hini hterm hcells hKwin hearlyP hearlyT hattain
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  have hfr := free_before_start hearlyP hearlyT
  subst hwid
  subst hM
  have hsp : Prof.span P₁ = span χ.D * p + χ.ω.width := (Prof.span_cells (P := P₁)).symm.trans hspF
  have hsp₂ : Prof.span P₂ = span χ.D * p + χ.ω.width := hspan.trans hsp
  have hw0' : 0 < χ.ω.width := by omega
  have hnc0 : ¬ CoverHead P₂ p χ.ω.width 0 := not_cover_zero
  have hncM : ¬ CoverHead P₂ p χ.ω.width (span χ.D) := not_cover_top hsp₂
  have hf1 := hfr 1 le_rfl (by omega)
  have hfj := hfr j₀ (by omega) hj₀k
  have hfj' : ¬ CoverHead P₂ p χ.ω.width (span χ.D - j₀) ∧
      ¬ CoverHead P₂ p χ.ω.width (span χ.D - (span χ.D - j₀)) := by
    refine ⟨hfj.2, ?_⟩
    rw [show span χ.D - (span χ.D - j₀) = j₀ by omega]; exact hfj.1
  -- the cuts of the source at the free heads `j₀`, `M - j₀`, `M`
  have hfcD : FreeHeadCuts D.LH p χ.ω.width (span χ.D) (CoverHead P₂ p χ.ω.width) := by
    rw [hLH]; exact hfc
  obtain ⟨⟨a1, a2, a3, -, -, -⟩, -⟩ := twelve_cuts_of_free D.hF D.hH D.h0F D.h0H D.hlastF
    D.hlastH D.hχ hsp hfcD (j := j₀) (by omega) hnc0 hfj.1 hfj.2 hncM
  obtain ⟨⟨b1, b2, -, -, -, -⟩, -⟩ := twelve_cuts_of_free D.hF D.hH D.h0F D.h0H D.hlastF
    D.hlastH D.hχ hsp hfcD (j := span χ.D - j₀) (by omega) hnc0 hfj'.1 hfj'.2 hncM
  obtain ⟨⟨d1, -, -, -, -, -⟩, -⟩ := twelve_cuts_of_free D.hF D.hH D.h0F D.h0H D.hlastF
    D.hlastH D.hχ hsp hfcD (j := span χ.D) le_rfl hnc0 hncM
    (by rw [Nat.sub_self]; exact hnc0) hncM
  rw [hLF] at a1 a2 a3 b1 b2 d1
  have hh : ∀ d, 1 ≤ d → d ≤ Prof.span P₁ → IsCut (Prof.properPaddedInverse P₁) d →
      heightB P₁.cells (d - 1) = 1 := fun d h1 h2 h3 => Domino.heightB_of_isCut P₁ h1 h2 h3
  have hbd : ∀ i, i ≤ span χ.D → i * p ≤ span χ.D * p := fun i hi => Nat.mul_le_mul_right p hi
  have hjp : 1 ≤ p := by omega
  have hj0p : 1 ≤ j₀ * p := Nat.mul_pos (by omega) (by omega)
  have hMj0p : 1 ≤ (span χ.D - j₀) * p := Nat.mul_pos (by omega) (by omega)
  have hMp : 1 ≤ span χ.D * p := Nat.mul_pos (by omega) (by omega)
  have hj1p : (j₀ + 1) * p ≤ span χ.D * p := Nat.mul_le_mul_right p (by omega)
  have hj1p' : j₀ * p + p ≤ span χ.D * p := by rw [← Nat.succ_mul]; exact hj1p
  have hMjp : (span χ.D - j₀) * p + j₀ * p = span χ.D * p := by
    rw [← Nat.add_mul]; congr 1; omega
  have hA : heightB P₁.cells χ.ω.width = 1 := by
    have := hh (χ.ω.width + 1) (by omega) (by omega) (by rw [← hLF]; exact D.cF0)
    simpa using this
  have hB : heightB P₁.cells (span χ.D * p - 1) = 1 :=
    hh _ (Nat.mul_pos (by omega) (by omega)) (by omega) d1
  have hC : heightB P₁.cells (j₀ * p - 1) = 1 := hh _ hj0p (by omega) a1
  have hD : heightB P₁.cells (j₀ * p + χ.ω.width) = 1 := by
    have := hh _ (by omega) (by omega) a2
    rwa [show j₀ * p + (χ.ω.width + 1) - 1 = j₀ * p + χ.ω.width by omega] at this
  have hE : heightB P₁.cells ((span χ.D - j₀) * p + χ.ω.width) = 1 := by
    have := hh _ (by omega) (by omega) b2
    rwa [show (span χ.D - j₀) * p + (χ.ω.width + 1) - 1 = (span χ.D - j₀) * p + χ.ω.width by
      omega] at this
  have hF : heightB P₁.cells ((span χ.D - j₀) * p - 1) = 1 :=
    hh _ hMj0p (by omega) b1
  -- the stop at the spanning head
  have hstopAt : StopAt D j₀ := stopAt_of_chart_corner ⟨hχ, hper⟩ hch P₁ P₂ 0
    (SkewGluing.translate_zero).symm hS hspan hA hB hC hD hE hF (by omega) (by omega) hw0'
    hspanning D hLH
  exact hstopAt

end SkewRestorationClock.Cell
