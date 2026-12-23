/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/UniqSpanStopNW.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.StopStartNW
import SkewRestorationClock.Cell.FreeStopChartStartRef
import SkewRestorationClock.Cell.UniqSpanStop
import SkewRestorationClock.Cell.UniqFirstInputs
import SkewRestorationClock.Cell.UniqSpanStopCovFirst
import SkewRestorationClock.Cell.UniqSpanStopCovNW
import SkewRestorationClock.Cell.UniqSpanStopFirst

/-!
# `lem:free-stop` with a spanning head as the stop

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`, `lem:free-stop`, `lem:span-head`): "Otherwise stop at the first `k ≥ 2` with `X_k = 0`, at
latest at `a`, where only the positive rows are used.  A spanning pair is a stop by the residue proof of
`lem:span-head`."

`lem_free_stop_at_spanning_first`: in the cell setting with the earliest cell start `k`, let `j₀`, `2 ≤ j₀ < k`, be
a head of the mate whose plain corner is nonzero (a spanning head).  If the greatest signature of span
`d < w` occurs once at each window `i p`, `1 ≤ i < j₀`, and the corners of the first head vanish, then
`[z^c] X_1 e_w = 0`, `c = w - d`: the conclusion of `lem_free_stop_chart_final_first`, with the stop at `j₀`
(`stopAt_of_chart_corner`, `lem_free_stop_paper_stop_first`) instead of the cell start `k`.  The heights of the
source at the six sites of `lem:span-head` are the cuts of the source at the free heads `j₀`, `M - j₀`, `M`
(`twelve_cuts_of_free`, `heightB_of_isCut`).

The comparison of the first and last words of the source and of the mate, and the identification of their initial blocks (`HiniBlocks`), are not used: the stop and the heads are computed from the paired sums (`stopAt_of_starts_nw`, `hsrc_hm_at_window_nw`, `lem_free_stop_chart_start_ref`) and the initial-triple sum (`initial_triple_sum_all`) stands in for the identification.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

set_option maxHeartbeats 1600000 in
theorem lem_free_stop_at_spanning_nw {r kk p w M k j₀ d c : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kk)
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
    (hcd : c + d = w) (hc : 1 ≤ c) (hj₀ : 2 ≤ j₀) (hj₀k : j₀ < k)
    (hlo : ∀ j, 1 ≤ j → j < j₀ → LargestOnceAt (Prof.properPaddedInverse P₁)
      (antiT (Prof.properPaddedInverse P₁)) (j * p) w d)
    (hnsP : Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (1 * p) (1 * p)
        (w + 1) 0 (Fin.last w) = 0)
    (hnsM : Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (1 * p)
        (1 * p) (w + 1) 0 (Fin.last w) = 0)
    (hspanning : Operators.blk (castBoard P₂ hspan) (j₀ * p) (j₀ * p) (w + 1) 0 (Fin.last w) ≠ 0) :
    (devOf (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0 (w + 1))
      (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (1 * p) (1 * p)
        (w + 1)) *ᵥ mono w w) ⟨c, by omega⟩ = 0 := by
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
  -- the board data of the first head
  obtain ⟨D1, hLF1, hLH1⟩ := enterBoardData_of_chart_at ⟨hχ, hper⟩ hch P₁ P₂ 0
    (SkewGluing.translate_zero).symm hS hspan hfc (j := 1) le_rfl (by omega) hnc0 hf1.1 hf1.2 hncM
  obtain ⟨D, hLF, hLH⟩ := enterData_cast (one_mul p) D1
  rw [hLF1] at hLF
  rw [hLH1] at hLH
  -- the cuts of the source at the free heads `j₀`, `M - j₀`, `M`
  have hfcD : FreeHeadCuts D1.LH p χ.ω.width (span χ.D) (CoverHead P₂ p χ.ω.width) := by
    rw [hLH1]; exact hfc
  obtain ⟨⟨a1, a2, a3, -, -, -⟩, -⟩ := twelve_cuts_of_free D1.hF D1.hH D1.h0F D1.h0H D1.hlastF
    D1.hlastH D1.hχ hsp hfcD (j := j₀) (by omega) hnc0 hfj.1 hfj.2 hncM
  obtain ⟨⟨b1, b2, -, -, -, -⟩, -⟩ := twelve_cuts_of_free D1.hF D1.hH D1.h0F D1.h0H D1.hlastF
    D1.hlastH D1.hχ hsp hfcD (j := span χ.D - j₀) (by omega) hnc0 hfj'.1 hfj'.2 hncM
  obtain ⟨⟨d1, -, -, -, -, -⟩, -⟩ := twelve_cuts_of_free D1.hF D1.hH D1.h0F D1.h0H D1.hlastF
    D1.hlastH D1.hχ hsp hfcD (j := span χ.D) le_rfl hnc0 hncM
    (by rw [Nat.sub_self]; exact hnc0) hncM
  rw [hLF1] at a1 a2 a3 b1 b2 d1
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
    have := hh (χ.ω.width + 1) (by omega) (by omega) (by rw [← hLF1]; exact D1.cF0)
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
  have hstop : devOf (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0
        (χ.ω.width + 1)) (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries)
        (j₀ * p) (j₀ * p) (χ.ω.width + 1)) = 0 := by
    have h := hstopAt
    unfold StopAt at h
    rw [hLH] at h
    exact h
  have hreadP : IsCut (castBoard P₂ hspan) (j₀ * p + (χ.ω.width + 1)) ∨
      CellStartY p χ.ω.width (j₀ * p) (castBoard P₂ hspan) :=
    Or.inl (hfc j₀ (by omega) hfj.1).2
  have hreadT : IsCut (antiT (castBoard P₂ hspan)) (j₀ * p + (χ.ω.width + 1)) ∨
      CellStartY p χ.ω.width (j₀ * p) (antiT (castBoard P₂ hspan)) := by
    refine Or.inl (isCut_antiT_of _ ?_)
    have h1 := (hfc (span χ.D - j₀) (by omega) hfj.2).1
    have h3 := Nat.mul_le_mul_right p (show j₀ ≤ span χ.D by omega)
    rw [show Prof.span P₁ + 1 - (j₀ * p + (χ.ω.width + 1)) = (span χ.D - j₀) * p by
      rw [hsp, Nat.sub_mul]; omega]
    exact h1
  exact lem_free_stop_paper_stop_nw (b := span χ.D * p) hS hχ hch hper rfl rfl hspan hfc hcd hc hj₀ hjp
    (by omega) (fun i h1 h2 => hfr i h1 (by omega)) hnc0 hncM hsp (by omega) hpE hlo hnsP
    hnsM hfreeP hfreeM hreadP hreadT hstop


end SkewRestorationClock.Cell
