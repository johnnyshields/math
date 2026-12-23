/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.LiveCapComposeTurnedWords
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSector
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSourceBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailCalibration
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailReferenceProducts
import SkewRestorationBash.Exit.TwoTailLiveCapCompose
import SkewRestorationBash.Exit.TwoTailLiveCapOnePinChartTurnedWords
import SkewRestorationBash.OrdinaryOneTailCapFlags

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/LiveCapComposeTurnedWords.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSector`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# `lem:ordinary-live-cap` at a pin for `F = χ.ω.compose χ.D`, the turned head live

The mirror of `tt_live_cap_flags_of_one_pin_compose`: the turned head is the one nonzero head and the
forward head has zero residue.  The source caps and their flags are derived from the chart.
-/

open scoped Matrix

namespace SkewRestorationBash

open Polynomial SkewAreaInduction SkewGluing
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (rowSet colSet)

theorem tt_live_cap_flags_of_one_pin_compose_turned_words {H : Diagram} {χ : Chart} {N : ℕ} {s₀ t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hp : 2 ≤ χ.ω.period) (hph : χ.ω.IsPhases s₀ t) (hTT : TwoTailSector χ.ω s₀ t)
    (hshort : s₀ < χ.ω.widthZ)
    (hNH : span H = N + 1) (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width)
    (α : markedCapLowerField χ.ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hcapσ : ∀ σ : Bool, HasPhysicalSquareCutBefore (if σ then rotate H else H) (χ.ω.width + 1))
    (A : OneTailActualCap (χ.ω.compose χ.D) χ.ω.width) (B : OneTailActualCap (rotate (χ.ω.compose χ.D)) χ.ω.width)
    (hα' : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile (rotate χ.ω.W)).2)
    (hlivet : oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width j 0
      (Fin.last χ.ω.width) ≠ 0)
    (Qf Qt : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) PhysicalCoframeField)
    (hQt : Qt.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width j)
    (Vt : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) (markedCapLowerField χ.ω.width))
    (hVt : Vt ≠ 0)
    (hclt : HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α Qt Vt)
    (hZ : HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α Qf 0)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    (S₀ : PowerSeries (markedCapLowerField χ.ω.width)) (hS : PowerSeries.constantCoeff S₀ = 1)
    (hS0 : ∀ i ≤ χ.ω.width, algebraMap (markedCapLowerField χ.ω.width) PhysicalCoframeField
      (PowerSeries.coeff i S₀) =
        (cellPhysicalCoframe χ.ω.W * cellPhysicalCoframe (rotate χ.ω.W)).coeff i)
    (hF : HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α (Qf + Qt)
      (-coframeTensor χ.ω.width 1 S₀)) :
    ∃ (m : ℕ) (U : BetaDiagram (m + 1)) (hU : U.Connected),
      (∀ σ : Bool, ((OneTailActualCap.ofCut _ χ.ω.width (hcapσ σ)).cols.map Fin.valEmbedding =
          colSet (if σ then U else U.rotation)) ∧
        ∃ s ∈ insert χ.ω.width (rowSet (if σ then U else U.rotation)),
          s ∉ (OneTailActualCap.ofCut _ χ.ω.width (hcapσ σ)).rows.map Fin.valEmbedding ∧
          (OneTailActualCap.ofCut _ χ.ω.width (hcapσ σ)).rows.map Fin.valEmbedding =
            (insert χ.ω.width (rowSet (if σ then U else U.rotation))).erase s) ∧
      IsConnectedSkew (betaRealize U hU) ∧ span (betaRealize U hU) = χ.ω.width ∧
      cellSchur (betaRealize U hU) = cellSchur χ.ω.W ∧
      (∀ k : ℕ, k ≤ χ.ω.width →
        Xw (rotate H) ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Xw (betaRealize U hU) (k : ℤ) ∧
        Yw (rotate H) ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw (betaRealize U hU) (k : ℤ)) := by
  have hωL : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hD := hχ.1.1
  have hWc := hωL.nonemptyMark.2.1
  obtain ⟨-, -, -, hFspan, -⟩ := ordinary_one_tail_original_grid hχ hW hI hH hs
  have hsize : span (χ.ω.compose χ.D) = N + 1 := hFspan.trans hN.symm
  obtain ⟨a, b₀, -, -, hI₀, hI₁, -, -⟩ := two_tail_source_cap_flags hωL hHH hp hD hph hTT.2.1 hsize A B
  exact tt_live_cap_flags_of_one_pin_chart_turned_words hχ hW hHH hI hH hs hp hph hTT hshort hNH hN α hj hjM hcapσ A B
    (OneTailClosedFlags.ofSpan χ.ω.W hWc rfl)
    (OneTailClosedFlags.ofSpan (rotate χ.ω.W) (isConnectedSkew_rotate hWc) span_rotate) a hI₀ b₀ hI₁ hα'
    hlivet Qf Qt hQt Vt hVt hclt hZ hα S₀ hS hS0 hF

end SkewRestorationBash
