/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.LiveCapOnePinChartWords
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSector
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSourceBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailCalibration
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailReferenceProducts
import SkewRestorationBash.Exit.TwoTailLiveCapSourceProduct
import SkewRestorationBash.Exit.TwoTailLiveCapPinChart
import SkewRestorationBash.Exit.LiveCapOfWindow

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/LiveCapOnePinChartWords.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSector`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# `lem:ordinary-live-cap` at a pin with one live head, with the window words exported

The count-1 counterpart of `tt_live_cap_flags_of_pin_chart`: the forward head is the one nonzero head,
the turned head has zero residue.  The trace and the paired cap product are derived from the chart
as in the count-2 theorem, and the shape-and-whole clause is exported.
-/

open scoped Matrix

namespace SkewRestorationBash

open Polynomial SkewAreaInduction SkewGluing
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (rowSet colSet)

theorem tt_live_cap_flags_of_one_pin_chart_words {F H : Diagram} {χ : Chart} {N : ℕ} {s₀ t : ℤ}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur F = cellSchur H) (hp : 2 ≤ χ.ω.period) (hph : χ.ω.IsPhases s₀ t) (hTT : TwoTailSector χ.ω s₀ t)
    (hshort : s₀ < χ.ω.widthZ)
    (hNH : span H = N + 1) (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width)
    (α : markedCapLowerField χ.ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hcapσ : ∀ σ : Bool, HasPhysicalSquareCutBefore (if σ then rotate H else H) (χ.ω.width + 1))
    (A : OneTailActualCap F χ.ω.width) (B : OneTailActualCap (rotate F) χ.ω.width)
    (I : OneTailClosedFlags χ.ω.W χ.ω.width) (I' : OneTailClosedFlags (rotate χ.ω.W) χ.ω.width)
    (a : Fin (χ.ω.width + 1)) (hI₀ : I.OmitsRow A.physicalBoard a)
    (b₀ : Fin (χ.ω.width + 1)) (hI₁ : I'.OmitsRow B.physicalBoard b₀)
    (hα' : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile (rotate χ.ω.W)).2)
    (hlivef : oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j 0
      (Fin.last χ.ω.width) ≠ 0)
    (Qf Qt : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) PhysicalCoframeField)
    (hQf : Qf.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j)
    (Vf : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) (markedCapLowerField χ.ω.width))
    (hVf : Vf ≠ 0)
    (hclf : HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α Qf Vf)
    (hZ : HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α Qt 0)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    (S₀ : PowerSeries (markedCapLowerField χ.ω.width)) (hS : PowerSeries.constantCoeff S₀ = 1)
    (hS0 : ∀ i ≤ χ.ω.width, algebraMap (markedCapLowerField χ.ω.width) PhysicalCoframeField
      (PowerSeries.coeff i S₀) =
        (cellPhysicalCoframe χ.ω.W * cellPhysicalCoframe (rotate χ.ω.W)).coeff i)
    (hF : HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α (Qf + Qt)
      (-coframeTensor χ.ω.width 1 S₀)) :
    ∃ (m : ℕ) (U : BetaDiagram (m + 1)) (hU : U.Connected),
      (∀ σ : Bool, ((OneTailActualCap.ofCut _ χ.ω.width (hcapσ σ)).cols.map Fin.valEmbedding =
          colSet (if σ then U.rotation else U)) ∧
        ∃ s ∈ insert χ.ω.width (rowSet (if σ then U.rotation else U)),
          s ∉ (OneTailActualCap.ofCut _ χ.ω.width (hcapσ σ)).rows.map Fin.valEmbedding ∧
          (OneTailActualCap.ofCut _ χ.ω.width (hcapσ σ)).rows.map Fin.valEmbedding =
            (insert χ.ω.width (rowSet (if σ then U.rotation else U))).erase s) ∧
      IsConnectedSkew (betaRealize U hU) ∧ span (betaRealize U hU) = χ.ω.width ∧
      cellSchur (betaRealize U hU) = cellSchur χ.ω.W ∧
      (∀ k : ℕ, k ≤ χ.ω.width →
        Xw H ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Xw (betaRealize U hU) (k : ℤ) ∧
        Yw H ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw (betaRealize U hU) (k : ℤ)) := by
  have hωL : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hD := hχ.1.1
  have hFc := isConnectedSkew_of_isSourceMinimal hχ
  obtain ⟨hM, hw, hwp, hFspan, hHspan, sf, sfr, sh, shr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hWhole : cellSchur (χ.ω.compose χ.D) = cellSchur H := by
    obtain ⟨v, hv⟩ := hχ.2.1
    have ht : F = translate v (χ.ω.compose χ.D) := hv
    have hs' := hs
    rw [ht, cellSchur_translate] at hs'
    exact hs'
  have hWc := hωL.nonemptyMark.2.1
  have hA : A.cols.map Fin.valEmbedding = colSet (profileBetaDiagram (cellProfile χ.ω.W).2) := by
    rw [show A.cols = I.cols.erase 0 from hI₀.2.2]; exact I.proper_column_labels
  have hB : B.cols.map Fin.valEmbedding =
      colSet (profileBetaDiagram (cellProfile (rotate χ.ω.W)).2) := by
    rw [show B.cols = I'.cols.erase 0 from hI₁.2.2]; exact I'.proper_column_labels
  have hRefS := tt_source_gauge_product_eq hWc rfl α hα hα' A B I I' a hI₀ b₀ hI₁ S₀ hS0
  obtain ⟨m, U, Rs, q, hUc, hspan, hq, hprod, hres, hR, hL, hwordsU⟩ :=
    window_head_c2 hωL hp hD hI hH hWhole hNH hN α hj hjM (hcapσ false) hlivef Qf hQf Vf hVf hclf
      hWc rfl hα S₀ hS0
  have hm := ordinary_one_tail_original_true_cap_pair hFc hH hs (hFspan.trans hN.symm) hNH hN hwp hM
    sf sfr sh shr A B
    (OneTailActualCap.ofCut _ χ.ω.width (hcapσ false))
    (OneTailActualCap.ofCut _ χ.ω.width (hcapσ true))
  let src : ∀ τ : Bool, OneTailActualCap (if τ then rotate F else F) χ.ω.width :=
    fun τ => by cases τ; exact A; exact B
  have hTrace := trace_paired_live_caps (fun τ => (src τ).physicalBoard.inverse)
    (fun τ => (src τ).no_zero) (fun τ => (src τ).physicalBoard.inverse_mul_raw)
  have hRank := ordinary_one_tail_source_rank_of_literal_cols hWc hWc rfl A B hA hB
  change -Matrix.trace ((liveCapNormalized A.physicalBoard.inverse A.no_zero +
      liveCapNormalized B.physicalBoard.inverse B.no_zero) * rawBeforePole χ.ω.width) =
    ((A.cols.card + B.cols.card : ℕ) : PhysicalCoframeField) at hTrace
  rw [← hm, hRank] at hTrace
  have hpole := two_tail_first_pole_product hχ hW hHH hI hH hs hph α A B
    (OneTailActualCap.ofCut _ χ.ω.width (hcapσ false))
    (OneTailActualCap.ofCut _ χ.ω.width (hcapσ true))
  dsimp only at hpole
  have hgprod := hpole.symm.trans hRefS
  have hwh := window_shape_and_whole U hUc hspan χ.ω.W hWc rfl Rs _ S₀
    (fun i => hR i.val (by omega)) (fun i => hL i.val (by omega)) hprod hS0
  have hmr : m = (cellProfile χ.ω.W).1 := by
    rw [← betaRealize_rank U hUc]
    exact cellProfile_fst_eq_of_cellSchur_eq (betaRealize_connected U hUc) hWc hwh.2.2
  have htrace : -Matrix.trace ((liveCapNormalized
      ((OneTailActualCap.ofCut _ χ.ω.width (hcapσ false)).lowerInverse.map
        (algebraMap (markedCapLowerField χ.ω.width) PhysicalCoframeField))
      (OneTailActualCap.ofCut _ χ.ω.width (hcapσ false)).no_zero +
      liveCapNormalized ((OneTailActualCap.ofCut _ χ.ω.width (hcapσ true)).lowerInverse.map
        (algebraMap (markedCapLowerField χ.ω.width) PhysicalCoframeField))
      (OneTailActualCap.ofCut _ χ.ω.width (hcapσ true)).no_zero) * rawBeforePole χ.ω.width) =
      ((m + m : ℕ) : PhysicalCoframeField) := by
    rw [hmr]; exact hTrace
  have hinv : ∀ σ, PowerSeries.constantCoeff
      (↑(liveCapGaugeResidue α (OneTailActualCap.ofCut _ χ.ω.width (hcapσ σ)).lowerInverse
        (OneTailActualCap.ofCut _ χ.ω.width (hcapσ σ)).no_zero)⁻¹ :
          PowerSeries (markedCapLowerField χ.ω.width)) = 1 := by
    intro σ
    have h := congrArg PowerSeries.constantCoeff (Units.inv_mul
      (liveCapGaugeResidue α (OneTailActualCap.ofCut _ χ.ω.width (hcapσ σ)).lowerInverse
        (OneTailActualCap.ofCut _ χ.ω.width (hcapσ σ)).no_zero))
    rw [map_mul, liveCapGaugeResidue_const (OneTailActualCap.ofCut _ χ.ω.width (hcapσ σ)) α,
      mul_one] at h
    simpa using h
  have hR0 : PowerSeries.constantCoeff Rs = 1 := by
    apply (algebraMap (markedCapLowerField χ.ω.width) PhysicalCoframeField).injective
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply, physicalCoframe_coeff_zero,
      map_one] using hR 0 (Nat.zero_le _)
  refine ⟨m, U, hUc, ?_, hwh.1, hwh.2.1, hwh.2.2, hwordsU⟩
  exact live_cap_flags_of_one_live hw
    (fun σ => if σ then U.rotation else U)
    (fun σ => by cases σ; exact hUc; exact hUc.rotation)
    (fun σ => by
      cases σ
      · exact hspan
      · exact (SkewCoframeRigidity.Coframe.span_rotation U).trans hspan)
    α (fun σ => (OneTailActualCap.ofCut _ χ.ω.width (hcapσ σ)).rows)
    (fun σ => (OneTailActualCap.ofCut _ χ.ω.width (hcapσ σ)).cols)
    (fun σ => (OneTailActualCap.ofCut _ χ.ω.width (hcapσ σ)).lowerInverse)
    (fun σ => (OneTailActualCap.ofCut _ χ.ω.width (hcapσ σ)).no_zero)
    (fun σ => (OneTailActualCap.ofCut _ χ.ω.width (hcapσ σ)).lower_inverse_laws.1)
    (fun σ => (OneTailActualCap.ofCut _ χ.ω.width (hcapσ σ)).lower_inverse_laws.2)
    (fun σ => if σ then q * (↑(liveCapGaugeResidue α
      (OneTailActualCap.ofCut _ χ.ω.width (hcapσ false)).lowerInverse
      (OneTailActualCap.ofCut _ χ.ω.width (hcapσ false)).no_zero)⁻¹ :
        PowerSeries (markedCapLowerField χ.ω.width)) else Rs) S₀ hS
    (fun σ i => by
      cases σ
      · exact hR i.val (by omega)
      · exact hL i.val (by omega))
    (hgprod.trans hprod.symm) (Qf + Qt) (fun σ => if σ then Qt else Qf) rfl htrace
    (fun σ => if σ then 0 else
      -coframeTensor χ.ω.width ((↑(liveCapGaugeResidue α
        (OneTailActualCap.ofCut _ χ.ω.width (hcapσ false)).lowerInverse
        (OneTailActualCap.ofCut _ χ.ω.width (hcapσ false)).no_zero)⁻¹ :
          PowerSeries (markedCapLowerField χ.ω.width)) * Rs) q)
    hF (fun σ => by cases σ; exact hres; simpa using hZ)
    (fun σ => by cases σ; exact Or.inr ⟨q, hq, rfl⟩; exact Or.inl rfl)
    (fun σ => by
      cases σ
      · change PowerSeries.constantCoeff (_ * Rs) = 1
        rw [map_mul, hinv false, hR0, one_mul]
      · change PowerSeries.constantCoeff (_ * (q * _)) = 1
        rw [map_mul, map_mul, hinv true, hinv false, hq, one_mul, one_mul])

end SkewRestorationBash
