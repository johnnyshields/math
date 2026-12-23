/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpLiveCenter

/-!
# The live window is the calibrated overlap

A window export with the cap gauge residue `gres` realizes a head `V` whose right coframe is `gres`
through the width.  If `gres` is also the right coframe of the connected overlap `U` through the
width, and `V` and `U` have the same whole, recognition of coequal diagrams identifies them up to
translation, so the closed words of the live window are those of `U`.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)

/-- **The realized head of an export is the overlap.** -/
theorem tts_realized_head_eq_overlap {L : Type*} [Field L] [Algebra L PhysicalCoframeField]
    {w m : ℕ} {gres S : PowerSeries L} {Uj : BetaDiagram (m + 1)}
    (h : WindowExportData w gres S m Uj) {U : Diagram} (hU : IsConnectedSkew U)
    (hwhole : cellSchur (betaRealize Uj h.connected) = cellSchur U)
    (hgres : ∀ i ≤ w, algebraMap L PhysicalCoframeField (PowerSeries.coeff i gres) =
      (cellPhysicalCoframe U).coeff i) :
    ∃ u : ℤ × ℤ, betaRealize Uj h.connected = translate u U := by
  have hspan := betaRealize_span_eq Uj h.connected h.span_eq
  have hcoef : ∀ t ≤ w, PowerSeries.coeff t gres = PowerSeries.coeff t h.Rs := fun t ht => by
    have := congrArg (fun q : Polynomial L => q.coeff t) h.hg
    simpa [PowerSeries.coeff_trunc, Nat.lt_succ_of_le ht] using this
  refine head_recognition (betaRealize_connected Uj h.connected) hU hwhole (v := w) hspan.le ?_
  intro t ht
  rw [betaRealize_coframe, ← h.hR t (by omega), ← hcoef t (by omega)]
  exact hgres t (by omega)

open Polynomial in
/-- **The live window of a reading is the calibrated overlap.**  `D` is one reading of the mate with
the cut after the first window, `U` a connected overlap of the span of the mark whose words are those
of the first window of `D` with the row slot `x` deleted (the calibrated words), and `W` the end
window of the mark, with the same whole as `U`.  If the window at the pin `k` is the realized head of
an export with the cap gauge residue of `D` and a source series carrying the product of the coframes
of `W` and its rotation, then its closed words are those of a translate of `U`. -/
theorem tts_live_words_of_export {N p k w : ℕ} (D : NoTailRead N) (hD : IsConnectedSkew D.diagram)
    (hc : HasPhysicalSquareCutBefore D.diagram (w + 1)) (ha : 0 + (w + 1) ≤ N + 1)
    {U : Diagram} (hU : IsConnectedSkew U) (hUw : span U = w) (x : ℤ)
    (α : markedCapLowerField w)
    (hα : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile U).2)
    (hcal : ∀ j : ℤ, 0 ≤ j → j ≤ w →
      Xw D.diagram j = Xw U j - (if j = x then 1 else 0) ∧ Yw D.diagram j = Yw U j)
    {W : Diagram} (hW : IsConnectedSkew W) (hWw : span W = w) (hWU : cellSchur W = cellSchur U)
    (S : PowerSeries (markedCapLowerField w))
    (hS : ∀ i ≤ w, algebraMap (markedCapLowerField w) PhysicalCoframeField (PowerSeries.coeff i S) =
      (cellPhysicalCoframe W * cellPhysicalCoframe (rotate W)).coeff i)
    (hex : ∃ (m : ℕ) (Uk : BetaDiagram (m + 1))
        (h : WindowExportData w
          (liveCapGaugeResidue α (OneTailActualCap.ofCut D.diagram w hc).lowerInverse
            (OneTailActualCap.ofCut D.diagram w hc).no_zero :
              PowerSeries (markedCapLowerField w)) S m Uk),
      ∀ c : ℕ, c ≤ w →
        Xw D.diagram ((k * p + c : ℕ) : ℤ) = Xw (betaRealize Uk h.connected) c ∧
        Yw D.diagram ((k * p + c : ℕ) : ℤ) = Yw (betaRealize Uk h.connected) c) :
    ∃ u : ℤ × ℤ, ∀ c : ℕ, c ≤ w →
      Xw D.diagram ((k * p + c : ℕ) : ℤ) = Xw (translate u U) c ∧
      Yw D.diagram ((k * p + c : ℕ) : ℤ) = Yw (translate u U) c := by
  obtain ⟨m, Uk, h, hw⟩ := hex
  have hwhole : cellSchur (betaRealize Uk h.connected) = cellSchur U :=
    (tts_live_head_whole_eq h hW hWw hS).trans hWU
  have hgres : ∀ i ≤ w, algebraMap (markedCapLowerField w) PhysicalCoframeField
      (PowerSeries.coeff i (liveCapGaugeResidue α (OneTailActualCap.ofCut D.diagram w hc).lowerInverse
        (OneTailActualCap.ofCut D.diagram w hc).no_zero : PowerSeries (markedCapLowerField w))) =
      (cellPhysicalCoframe U).coeff i := fun i hi =>
    tts_cap_gauge_eq_coframe D hD hc ha hU hUw x α hα hcal ⟨i, by omega⟩
  obtain ⟨u, hu⟩ := tts_realized_head_eq_overlap h hU hwhole hgres
  refine ⟨u, fun c hc' => ?_⟩
  rw [hu] at hw
  exact hw c hc'

end SkewRestorationBash
