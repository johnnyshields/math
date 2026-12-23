/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.LiveCapPinFull
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSector
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSourceBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailCalibration
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailReferenceProducts
import SkewRestorationBash.Exit.LiveCapPin

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/LiveCapPinFull.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSector`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# `lem:ordinary-live-cap` at a pin, with the trace derived (`lem:ordinary-live-cap`)

`live_cap_flags_of_pin_windows` with its trace premise supplied from the source caps, as in the
one-tail chain: `trace_paired_live_caps` for the source, `ordinary_one_tail_original_true_cap_pair`
(the mate's paired normalized sum equals the source's), and the source rank
`ordinary_one_tail_source_rank_of_literal_cols`.
-/

open scoped Matrix

namespace SkewRestorationBash

open Polynomial SkewAreaInduction SkewGluing
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (rowSet colSet)

theorem tt_live_cap_flags_of_pin {ω : MarkedInner} {D H : Diagram} {N : ℕ} {s t : ℤ}
    (hω : ω.IsLegalNonempty) (hHH : ω.case = .a) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅) (hD₂ : 2 ≤ D.card) (hph : ω.IsPhases s t) (hTT : TwoTailSector ω s t)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hNH : span H = N + 1) (hN : N + 1 = span D * ω.period.toNat + ω.width)
    (α : markedCapLowerField ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span D)
    (hcapF : HasPhysicalSquareCutBefore H (ω.width + 1))
    (hcapT : HasPhysicalSquareCutBefore (rotate H) (ω.width + 1))
    (A : OneTailActualCap (ω.compose D) ω.width)
    (B : OneTailActualCap (rotate (ω.compose D)) ω.width)
    (hlivef : oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
      (Fin.last ω.width) ≠ 0)
    (hlivet : oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j 0
      (Fin.last ω.width) ≠ 0)
    (Qf Qt : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) PhysicalCoframeField)
    (hQf : Qf.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j)
    (hQt : Qt.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j)
    (Vf Vt : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) (markedCapLowerField ω.width))
    (hVf : Vf ≠ 0) (hVt : Vt ≠ 0)
    (hclf : HasClearedLiveMatrix (markedCapRawEval ω.width) α Qf Vf)
    (hclt : HasClearedLiveMatrix (markedCapRawEval ω.width) α Qt Vt)
    (hα : noTailTopEval ω.width (X - C α) = noTailPanelMonic (cellProfile ω.W).2)
    (S₀ : PowerSeries (markedCapLowerField ω.width)) (hS : PowerSeries.constantCoeff S₀ = 1)
    (hS0 : ∀ i ≤ ω.width, algebraMap (markedCapLowerField ω.width) PhysicalCoframeField
      (PowerSeries.coeff i S₀) =
        (cellPhysicalCoframe ω.W * cellPhysicalCoframe (rotate ω.W)).coeff i)
    (hF : HasClearedLiveMatrix (markedCapRawEval ω.width) α (Qf + Qt)
      (-(coframeTensor ω.width 1 S₀ + coframeTensor ω.width 1 S₀))) :
    ∃ (m₀ m₁ : ℕ) (U₀ : BetaDiagram (m₀ + 1)) (U₁ : BetaDiagram (m₁ + 1)),
      m₁ = m₀ ∧
      (((OneTailActualCap.ofCut H ω.width hcapF).cols.map Fin.valEmbedding = colSet U₀ ∧
        ∃ s ∈ insert ω.width (rowSet U₀),
          s ∉ (OneTailActualCap.ofCut H ω.width hcapF).rows.map Fin.valEmbedding ∧
          (OneTailActualCap.ofCut H ω.width hcapF).rows.map Fin.valEmbedding =
            (insert ω.width (rowSet U₀)).erase s) ∧
      ((OneTailActualCap.ofCut (rotate H) ω.width hcapT).cols.map Fin.valEmbedding = colSet U₁ ∧
        ∃ s ∈ insert ω.width (rowSet U₁),
          s ∉ (OneTailActualCap.ofCut (rotate H) ω.width hcapT).rows.map Fin.valEmbedding ∧
          (OneTailActualCap.ofCut (rotate H) ω.width hcapT).rows.map Fin.valEmbedding =
            (insert ω.width (rowSet U₁)).erase s)) ∧
      ∃ (hU₀ : U₀.Connected) (hU₁ : U₁.Connected),
        IsConnectedSkew (betaRealize U₀ hU₀) ∧ IsConnectedSkew (betaRealize U₁ hU₁) ∧
        span (betaRealize U₀ hU₀) = ω.width ∧ span (betaRealize U₁ hU₁) = ω.width ∧
        cellSchur (betaRealize U₀ hU₀) = cellSchur ω.W ∧
        cellSchur (betaRealize U₁ hU₁) = cellSchur ω.W := by
  have hW := hω.nonemptyMark.2.1
  obtain ⟨m₀, m₁, U₀, U₁, Rs₀, Rs₁, hmain⟩ :=
    live_cap_flags_of_pin_windows hω hp hD hI hH hWhole hNH hN α hj hjM hcapF hcapT hlivef hlivet
      Qf Qt hQf hQt Vf Vt hVf hVt hclf hclt hW rfl hα S₀ hS hS0 hF
  refine ⟨m₀, m₁, U₀, U₁, ?_⟩
  suffices hh : _ from (fun ⟨hm, hfl, hsh, _⟩ => ⟨hm, hfl, hsh⟩) (hmain hh)
  have hFc : IsConnectedSkew (ω.compose D) := hω.1.isConnectedSkew_compose hD
  have hw : 0 < ω.width := by
    have := hω.width_pos
    have h : (0 : ℤ) < (ω.width : ℤ) := by change 0 < ω.widthZ; omega
    exact_mod_cast h
  have hwp : ω.width < ω.period.toNat := by
    have h := hω.width_lt_period
    have h2 := hω.1.period_toNat_cast
    have : (ω.width : ℤ) < (ω.period.toNat : ℤ) := by rw [h2]; exact h
    exact_mod_cast this
  obtain ⟨hspan, cf, cfr⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  obtain ⟨cH, cHr⟩ := ordinary_ribbon_mate_grid_cuts hFc hH hWhole hspan hwp cf cfr
  have hM : 2 ≤ span D := two_le_span_of_two_le_card hD hD₂
  have hNF : span (ω.compose D) = N + 1 := hspan.trans hN.symm
  let src : ∀ σ : Bool, OneTailActualCap (if σ then rotate (ω.compose D) else ω.compose D)
      ω.width := fun σ => by cases σ; exact A; exact B
  have hm := ordinary_one_tail_original_true_cap_pair hFc hH hWhole hNF hNH hN hwp hM cf cfr cH cHr
    A B (OneTailActualCap.ofCut H ω.width hcapF) (OneTailActualCap.ofCut (rotate H) ω.width hcapT)
  have hTrace := trace_paired_live_caps (fun τ => (src τ).physicalBoard.inverse)
    (fun τ => (src τ).no_zero) (fun τ => (src τ).physicalBoard.inverse_mul_raw)
  obtain ⟨-, -, -, -, -, -, hA, hB⟩ := two_tail_source_cap_flags hω hHH hp hD hph hTT.2.1 hNF A B
  have hRank := ordinary_one_tail_source_rank_of_literal_cols hW hW rfl A B hA hB
  change -Matrix.trace ((liveCapNormalized A.physicalBoard.inverse A.no_zero +
      liveCapNormalized B.physicalBoard.inverse B.no_zero) * rawBeforePole ω.width) =
    ((A.cols.card + B.cols.card : ℕ) : PhysicalCoframeField) at hTrace
  rw [← hm, hRank] at hTrace
  exact hTrace

end SkewRestorationBash
