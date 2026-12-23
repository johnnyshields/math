/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpWindow
import SkewRestorationBash.Exit.LiveCapPinChartWords
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSectorSp
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailLiveCornerBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpanningCalibration
import SkewRestorationBash.Exit.TwoTailSpLiveCapPinFull
import SkewRestorationBash.Exit.LiveCapPinWords
import SkewRestorationBash.Exit.TwoTailSpLiveCapSourceProduct
import SkewRestorationBash.OrdinaryOneTailEntrance

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/LiveCapPinChartWords.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSectorSp`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# `lem:ordinary-live-cap` at a pin for a source-minimal source (`lem:ordinary-live-cap`)

`tts_live_cap_flags_of_pin` for a general source `F` with `χ.IsSourceMinimal F`, so `F` is a translate
of `χ.ω.compose χ.D`.  The grid cuts and spans come from `ordinary_one_tail_original_grid`, which is
already stated for such an `F`; the Schur function of the composite is that of `F` by translation
invariance of `cellSchur`.
-/

open scoped Matrix

namespace SkewRestorationBash

open Polynomial SkewAreaInduction SkewGluing
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (rowSet colSet)

theorem tts_live_cap_flags_of_pin_chart_words {F H : Diagram} {χ : Chart} {N : ℕ} {s₀ t : ℤ}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur F = cellSchur H) (hp : 2 ≤ χ.ω.period) (hph : χ.ω.IsPhases s₀ t) (hTT : TwoTailSectorSp χ.ω s₀ t)
    (hshort : s₀ < χ.ω.widthZ)
    (hNH : span H = N + 1) (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width)
    (α : markedCapLowerField χ.ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hcapF : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
    (hcapT : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1))
    (A : OneTailActualCap F χ.ω.width) (B : OneTailActualCap (rotate F) χ.ω.width)
    (I : OneTailClosedFlags χ.ω.W χ.ω.width) (I' : OneTailClosedFlags (rotate χ.ω.W) χ.ω.width)
    (a : Fin (χ.ω.width + 1)) (hI₀ : I.OmitsRow A.physicalBoard a)
    (b₀ : Fin (χ.ω.width + 1)) (hI₁ : I'.OmitsRow B.physicalBoard b₀)
    (hα' : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile (rotate χ.ω.W)).2)
    (hlivef : oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j 0
      (Fin.last χ.ω.width) =
      -(noTailTopEval χ.ω.width (X - C α))⁻¹)
    (hlivet : oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width j 0
      (Fin.last χ.ω.width) =
      -(noTailTopEval χ.ω.width (X - C α))⁻¹)
    (Qf Qt : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) PhysicalCoframeField)
    (hQf : Qf.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j)
    (hQt : Qt.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width j)
    (Vf Vt : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) (markedCapLowerField χ.ω.width))
    (hVf : Vf ≠ 0) (hVt : Vt ≠ 0)
    (hclf : HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α Qf Vf)
    (hclt : HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α Qt Vt)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    (S₀ : PowerSeries (markedCapLowerField χ.ω.width)) (hS : PowerSeries.constantCoeff S₀ = 1)
    (hS0 : ∀ i ≤ χ.ω.width, algebraMap (markedCapLowerField χ.ω.width) PhysicalCoframeField
      (PowerSeries.coeff i S₀) =
        (cellPhysicalCoframe χ.ω.W * cellPhysicalCoframe (rotate χ.ω.W)).coeff i)
    (hF : HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α (Qf + Qt)
      (-(coframeTensor χ.ω.width 1 S₀ + coframeTensor χ.ω.width 1 S₀))) :
    ∃ (m₀ m₁ : ℕ) (U₀ : BetaDiagram (m₀ + 1)) (U₁ : BetaDiagram (m₁ + 1)),
      m₁ = m₀ ∧
      (((OneTailActualCap.ofCut H χ.ω.width hcapF).cols.map Fin.valEmbedding = colSet U₀ ∧
        ∃ s ∈ insert χ.ω.width (rowSet U₀),
          s ∉ (OneTailActualCap.ofCut H χ.ω.width hcapF).rows.map Fin.valEmbedding ∧
          (OneTailActualCap.ofCut H χ.ω.width hcapF).rows.map Fin.valEmbedding =
            (insert χ.ω.width (rowSet U₀)).erase s) ∧
      ((OneTailActualCap.ofCut (rotate H) χ.ω.width hcapT).cols.map Fin.valEmbedding = colSet U₁ ∧
        ∃ s ∈ insert χ.ω.width (rowSet U₁),
          s ∉ (OneTailActualCap.ofCut (rotate H) χ.ω.width hcapT).rows.map Fin.valEmbedding ∧
          (OneTailActualCap.ofCut (rotate H) χ.ω.width hcapT).rows.map Fin.valEmbedding =
            (insert χ.ω.width (rowSet U₁)).erase s)) ∧
      (∃ (hU₀ : U₀.Connected) (hU₁ : U₁.Connected),
        IsConnectedSkew (betaRealize U₀ hU₀) ∧ IsConnectedSkew (betaRealize U₁ hU₁) ∧
        span (betaRealize U₀ hU₀) = χ.ω.width ∧ span (betaRealize U₁ hU₁) = χ.ω.width ∧
        cellSchur (betaRealize U₀ hU₀) = cellSchur χ.ω.W ∧
        cellSchur (betaRealize U₁ hU₁) = cellSchur χ.ω.W ∧
        (∀ k : ℕ, k ≤ χ.ω.width → Xw H ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Xw (betaRealize U₀ hU₀) (k : ℤ) ∧
          Yw H ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw (betaRealize U₀ hU₀) (k : ℤ)) ∧
        (∀ k : ℕ, k ≤ χ.ω.width → Xw (rotate H) ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Xw (betaRealize U₁ hU₁) (k : ℤ) ∧
          Yw (rotate H) ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw (betaRealize U₁ hU₁) (k : ℤ))) ∧
      ∃ (hU₀ : U₀.Connected) (hU₁ : U₁.Connected),
        cellProfile (betaRealize U₁ hU₁) = cellProfile (betaRealize U₀.rotation hU₀.rotation) := by
  have hωL : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hD := hχ.1.1
  have hFc := isConnectedSkew_of_isSourceMinimal hχ
  obtain ⟨hM, hw, hwp, hFspan, hHspan, sf, sfr, sh, shr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hWhole : cellSchur (χ.ω.compose χ.D) = cellSchur H := by
    obtain ⟨v, hv⟩ := hχ.2.1
    have ht : F = translate v (χ.ω.compose χ.D) := hv
    rw [ht, cellSchur_translate] at hs
    exact hs
  have hWc := hωL.nonemptyMark.2.1
  have hA : A.cols.map Fin.valEmbedding = colSet (profileBetaDiagram (cellProfile χ.ω.W).2) := by
    rw [show A.cols = I.cols.erase 0 from hI₀.2.2]; exact I.proper_column_labels
  have hB : B.cols.map Fin.valEmbedding =
      colSet (profileBetaDiagram (cellProfile (rotate χ.ω.W)).2) := by
    rw [show B.cols = I'.cols.erase 0 from hI₁.2.2]; exact I'.proper_column_labels
  have hRefS := tts_source_gauge_product_eq hWc rfl α hα hα' A B I I' a hI₀ b₀ hI₁ S₀ hS0
  obtain ⟨m₀, m₁, U₀, U₁, Rs₀, Rs₁, hmain⟩ :=
    live_cap_flags_of_pin_windows_words hωL hp hD hI hH hWhole hNH hN α hj hjM hcapF hcapT
      (by rw [hlivef]; exact tts_live_corner_ne_zero hw α)
      (by rw [hlivet]; exact tts_live_corner_ne_zero hw α)
      Qf Qt hQf hQt Vf Vt hVf hVt hclf hclt hWc rfl hα S₀ hS hS0 hF
  refine ⟨m₀, m₁, U₀, U₁, ?_⟩
  have hm := ordinary_one_tail_original_true_cap_pair hFc hH hs (hFspan.trans hN.symm) hNH hN hwp hM
    sf sfr sh shr A B
    (OneTailActualCap.ofCut H χ.ω.width hcapF) (OneTailActualCap.ofCut (rotate H) χ.ω.width hcapT)
  let src : ∀ τ : Bool, OneTailActualCap (if τ then rotate F else F) χ.ω.width :=
    fun τ => by cases τ; exact A; exact B
  have hTrace := trace_paired_live_caps (fun τ => (src τ).physicalBoard.inverse)
    (fun τ => (src τ).no_zero) (fun τ => (src τ).physicalBoard.inverse_mul_raw)
  have hRank := ordinary_one_tail_source_rank_of_literal_cols hWc hWc rfl A B hA hB
  change -Matrix.trace ((liveCapNormalized A.physicalBoard.inverse A.no_zero +
      liveCapNormalized B.physicalBoard.inverse B.no_zero) * rawBeforePole χ.ω.width) =
    ((A.cols.card + B.cols.card : ℕ) : PhysicalCoframeField) at hTrace
  rw [← hm, hRank] at hTrace
  obtain ⟨hm₁, hfl, hsh, q₀, hR₁, hL₀, hq, hgt⟩ := hmain hTrace
  refine ⟨hm₁, hfl, hsh, ?_⟩
  obtain ⟨hU₀, hU₁, -, -, hsp₀, hsp₁, -, -, hwd₀, hwd₁⟩ := hsh
  have hpole := two_tail_first_pole_product hχ hW hHH hI hH hs hph α A B
    (OneTailActualCap.ofCut H χ.ω.width hcapF) (OneTailActualCap.ofCut (rotate H) χ.ω.width hcapT)
  dsimp only at hpole
  have hgprod := hpole.symm.trans hRefS
  have hrefl := turned_refl_of_gprod
    (liveCapGaugeResidue α (OneTailActualCap.ofCut H χ.ω.width hcapF).lowerInverse
      (OneTailActualCap.ofCut H χ.ω.width hcapF).no_zero) _ Rs₁ q₀ S₀ hgprod hgt hq
  exact ⟨hU₀, hU₁, window_turned_shape_eq U₀ U₁ hU₀ hU₁
    ((betaRealize_span U₀ hU₀).symm.trans hsp₀) ((betaRealize_span U₁ hU₁).symm.trans hsp₁)
    Rs₁ _ hR₁ hL₀ hrefl⟩

end SkewRestorationBash
