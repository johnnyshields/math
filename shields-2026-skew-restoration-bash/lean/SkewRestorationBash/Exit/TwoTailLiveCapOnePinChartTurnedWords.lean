/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.LiveCapOnePinChartTurnedWords
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSector
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSourceBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailCalibration
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailReferenceProducts
import SkewRestorationBash.Exit.TwoTailLiveCapSourceProduct
import SkewRestorationBash.Exit.TwoTailLiveCapPinChart
import SkewRestorationBash.Exit.LiveCapOfWindow
import SkewRestorationBash.Exit.TwoTailLiveCapOnePinChart

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/LiveCapOnePinChartTurnedWords.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSector`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# `lem:ordinary-live-cap` at a pin whose one live head is the turned one

The mirror of `tt_live_cap_flags_of_one_pin_chart`: the turned head is the one nonzero head, the forward
head has zero residue.  The trace and the paired cap product are derived from the chart
as in the count-2 theorem, and the shape-and-whole clause is exported.
-/

open scoped Matrix

namespace SkewRestorationBash

open Polynomial SkewAreaInduction SkewGluing
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (rowSet colSet)

theorem tt_live_cap_flags_of_one_pin_chart_turned_words {F H : Diagram} {χ : Chart} {N : ℕ} {s₀ t : ℤ}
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
    window_head_c2_turned hωL hp hD hI hH hWhole hNH hN α hj hjM (hcapσ true) hlivet Qt hQt Vt hVt
      hclt hWc rfl hα S₀ hS0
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
  let hgt : PowerSeries (markedCapLowerField χ.ω.width) :=
    (↑(liveCapGaugeResidue α (OneTailActualCap.ofCut _ χ.ω.width (hcapσ true)).lowerInverse
      (OneTailActualCap.ofCut _ χ.ω.width (hcapσ true)).no_zero)⁻¹ :
        PowerSeries (markedCapLowerField χ.ω.width))
  refine ⟨m, U, hUc, ?_, hwh.1, hwh.2.1, hwh.2.2, hwordsU⟩
  exact live_cap_flags_of_one_live hw
    (fun σ => if σ then U else U.rotation)
    (fun σ => by cases σ; exact hUc.rotation; exact hUc)
    (fun σ => by
      cases σ
      · exact (SkewCoframeRigidity.Coframe.span_rotation U).trans hspan
      · exact hspan)
    α (fun σ => (OneTailActualCap.ofCut _ χ.ω.width (hcapσ σ)).rows)
    (fun σ => (OneTailActualCap.ofCut _ χ.ω.width (hcapσ σ)).cols)
    (fun σ => (OneTailActualCap.ofCut _ χ.ω.width (hcapσ σ)).lowerInverse)
    (fun σ => (OneTailActualCap.ofCut _ χ.ω.width (hcapσ σ)).no_zero)
    (fun σ => (OneTailActualCap.ofCut _ χ.ω.width (hcapσ σ)).lower_inverse_laws.1)
    (fun σ => (OneTailActualCap.ofCut _ χ.ω.width (hcapσ σ)).lower_inverse_laws.2)
    (fun σ => if σ then Rs else q * hgt) S₀ hS
    (fun σ i => by
      cases σ
      · exact (hL i.val (by omega) : _)
      · exact (hR i.val (by omega) : _))
    (hgprod.trans (hprod.symm.trans (congrArg (PowerSeries.trunc (χ.ω.width + 1)) (mul_comm _ _)))) (Qf + Qt) (fun σ => if σ then Qt else Qf)
    rfl htrace
    (fun σ => if σ then -coframeTensor χ.ω.width (hgt * Rs) q else 0)
    hF (fun σ => by cases σ; simpa using hZ; exact (hres : _))
    (fun σ => by
      cases σ
      · exact Or.inl rfl
      · exact Or.inr ⟨q, hq, rfl⟩)
    (fun σ => by
      have h1 : PowerSeries.constantCoeff hgt = 1 := hinv true
      cases σ
      · change PowerSeries.constantCoeff (_ * (q * hgt)) = 1
        rw [map_mul, map_mul, hinv false, h1, hq, one_mul, one_mul]
      · change PowerSeries.constantCoeff (hgt * Rs) = 1
        rw [map_mul, h1, hR0, one_mul])

end SkewRestorationBash
