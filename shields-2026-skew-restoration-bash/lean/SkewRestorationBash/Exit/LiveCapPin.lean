/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.LiveCapTwoWindows
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWindowC2
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWindowC2Turned

/-!
# `lem:ordinary-live-cap` at a pin with two live windows (`lem:ordinary-live-cap`)

The two nonzero heads of a pin are each a window head (`window_head_c2`, forward and turned), which
supplies the board, the series, the cleared residue and the product with the source series.
`live_cap_flags_of_two_windows` then derives the equal ranks and the cap flags.
-/

open scoped Matrix

namespace SkewRestorationBash

open Polynomial SkewAreaInduction SkewGluing
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (rowSet colSet)

theorem trunc_unit_of_normalized {L : Type*} [Field L] (n : ℕ) (Rs : PowerSeries L)
    (gu : (PowerSeries L)ˣ) (h : PowerSeries.trunc n ((↑gu⁻¹ : PowerSeries L) * Rs) =
      PowerSeries.trunc n 1) :
    PowerSeries.trunc n (gu : PowerSeries L) = PowerSeries.trunc n Rs := by
  have hh := congrArg (fun p : Polynomial L => PowerSeries.trunc n ((gu : PowerSeries L) *
    (p : PowerSeries L))) h
  simpa only [PowerSeries.trunc_mul_trunc, ← mul_assoc, Units.mul_inv, one_mul, mul_one] using
    hh.symm

theorem trunc_swap {L : Type*} [Field L] {n : ℕ} {Rs q a S : PowerSeries L}
    (h : PowerSeries.trunc n (Rs * (q * a)) = PowerSeries.trunc n S) :
    PowerSeries.trunc n ((a * Rs) * q) = PowerSeries.trunc n (1 * S) := by
  rw [one_mul, ← h, show a * Rs * q = Rs * (q * a) by ring]

theorem live_cap_flags_of_pin_windows {ω : MarkedInner} {D H Wd : Diagram} {N : ℕ}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hNH : span H = N + 1) (hN : N + 1 = span D * ω.period.toNat + ω.width)
    (α : markedCapLowerField ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span D)
    (hcapF : HasPhysicalSquareCutBefore H (ω.width + 1))
    (hcapT : HasPhysicalSquareCutBefore (rotate H) (ω.width + 1))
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
    (hWc : IsConnectedSkew Wd) (hWw : span Wd = ω.width)
    (hα : noTailTopEval ω.width (X - C α) = noTailPanelMonic (cellProfile Wd).2)
    (S₀ : PowerSeries (markedCapLowerField ω.width)) (hS : PowerSeries.constantCoeff S₀ = 1)
    (hS0 : ∀ i ≤ ω.width, algebraMap (markedCapLowerField ω.width) PhysicalCoframeField
      (PowerSeries.coeff i S₀) = (cellPhysicalCoframe Wd * cellPhysicalCoframe (rotate Wd)).coeff i)
    (hF : HasClearedLiveMatrix (markedCapRawEval ω.width) α (Qf + Qt)
      (-(coframeTensor ω.width 1 S₀ + coframeTensor ω.width 1 S₀))) :
    ∃ (m₀ m₁ : ℕ) (U₀ : BetaDiagram (m₀ + 1)) (U₁ : BetaDiagram (m₁ + 1))
      (Rs₀ Rs₁ : PowerSeries (markedCapLowerField ω.width)),
      -Matrix.trace ((liveCapNormalized
        ((OneTailActualCap.ofCut H ω.width hcapF).lowerInverse.map
          (algebraMap (markedCapLowerField ω.width) PhysicalCoframeField))
        (OneTailActualCap.ofCut H ω.width hcapF).no_zero +
        liveCapNormalized ((OneTailActualCap.ofCut (rotate H) ω.width hcapT).lowerInverse.map
          (algebraMap (markedCapLowerField ω.width) PhysicalCoframeField))
        (OneTailActualCap.ofCut (rotate H) ω.width hcapT).no_zero) * rawBeforePole ω.width) =
        (((cellProfile Wd).1 + (cellProfile Wd).1 : ℕ) : PhysicalCoframeField) →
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
      (∃ (hU₀ : U₀.Connected) (hU₁ : U₁.Connected),
        IsConnectedSkew (betaRealize U₀ hU₀) ∧ IsConnectedSkew (betaRealize U₁ hU₁) ∧
        span (betaRealize U₀ hU₀) = ω.width ∧ span (betaRealize U₁ hU₁) = ω.width ∧
        cellSchur (betaRealize U₀ hU₀) = cellSchur Wd ∧
        cellSchur (betaRealize U₁ hU₁) = cellSchur Wd) ∧
      ∃ q₀ : PowerSeries (markedCapLowerField ω.width),
        (∀ i : Fin (ω.width + 1), algebraMap (markedCapLowerField ω.width) PhysicalCoframeField
          (PowerSeries.coeff i.val Rs₁) = (physicalCoframe U₁).coeff i.val) ∧
        (∀ i : Fin (ω.width + 1), algebraMap (markedCapLowerField ω.width) PhysicalCoframeField
          (PowerSeries.coeff i.val (q₀ * (↑(liveCapGaugeResidue α
            (OneTailActualCap.ofCut H ω.width hcapF).lowerInverse
            (OneTailActualCap.ofCut H ω.width hcapF).no_zero)⁻¹ :
              PowerSeries (markedCapLowerField ω.width)))) =
            (physicalCoframe U₀.rotation).coeff i.val) ∧
        PowerSeries.trunc (ω.width + 1) q₀ = PowerSeries.trunc (ω.width + 1) S₀ ∧
        PowerSeries.trunc (ω.width + 1)
          (liveCapGaugeResidue α (OneTailActualCap.ofCut (rotate H) ω.width hcapT).lowerInverse
            (OneTailActualCap.ofCut (rotate H) ω.width hcapT).no_zero :
              PowerSeries (markedCapLowerField ω.width)) = PowerSeries.trunc (ω.width + 1) Rs₁ := by
  have hw : 0 < ω.width := by
    have := hω.width_pos
    have h : (0 : ℤ) < (ω.width : ℤ) := by change 0 < ω.widthZ; omega
    exact_mod_cast h
  obtain ⟨m₀, U₀, Rs₀, q₀, hU₀, hs₀, hq₀, hprod₀, hres₀, hR₀, hL₀, -⟩ :=
    window_head_c2 hω hp hD hI hH hWhole hNH hN α hj hjM hcapF hlivef Qf hQf Vf hVf hclf hWc hWw
      hα S₀ hS0
  obtain ⟨m₁, U₁, Rs₁, q₁, hU₁, hs₁, hq₁, hprod₁, hres₁, hR₁, hL₁, -⟩ :=
    window_head_c2_turned hω hp hD hI hH hWhole hNH hN α hj hjM hcapT hlivet Qt hQt Vt hVt hclt
      hWc hWw hα S₀ hS0
  refine ⟨m₀, m₁, U₀, U₁, Rs₀, Rs₁, fun htrace' => ?_⟩
  have hwh₀ := (window_shape_and_whole U₀ hU₀ hs₀ Wd hWc hWw Rs₀ _ S₀
    (fun i => hR₀ i.val (by omega)) (fun i => hL₀ i.val (by omega)) hprod₀ hS0).2.2
  have hwh₁ := (window_shape_and_whole U₁ hU₁ hs₁ Wd hWc hWw Rs₁ _ S₀
    (fun i => hR₁ i.val (by omega)) (fun i => hL₁ i.val (by omega)) hprod₁ hS0).2.2
  obtain ⟨hm₀, -⟩ := window_rank_eq U₀ U₁ hU₀ hU₁ Wd hWc hwh₀ hwh₁
  have htrace : -Matrix.trace ((liveCapNormalized
        ((OneTailActualCap.ofCut H ω.width hcapF).lowerInverse.map
          (algebraMap (markedCapLowerField ω.width) PhysicalCoframeField))
        (OneTailActualCap.ofCut H ω.width hcapF).no_zero +
        liveCapNormalized ((OneTailActualCap.ofCut (rotate H) ω.width hcapT).lowerInverse.map
          (algebraMap (markedCapLowerField ω.width) PhysicalCoframeField))
        (OneTailActualCap.ofCut (rotate H) ω.width hcapT).no_zero) * rawBeforePole ω.width) =
        ((m₀ + m₀ : ℕ) : PhysicalCoframeField) := by
    rw [hm₀]; exact htrace'
  have he := marked_cap_raw_eval_injective hw
  have hinvf : PowerSeries.constantCoeff
      (↑(liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcapF).lowerInverse
        (OneTailActualCap.ofCut H ω.width hcapF).no_zero)⁻¹ :
          PowerSeries (markedCapLowerField ω.width)) = 1 := by
    have h := congrArg PowerSeries.constantCoeff (Units.inv_mul
      (liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcapF).lowerInverse
        (OneTailActualCap.ofCut H ω.width hcapF).no_zero))
    rw [map_mul, liveCapGaugeResidue_const' α _ _, mul_one] at h
    simpa using h
  have hinvt : PowerSeries.constantCoeff
      (↑(liveCapGaugeResidue α (OneTailActualCap.ofCut (rotate H) ω.width hcapT).lowerInverse
        (OneTailActualCap.ofCut (rotate H) ω.width hcapT).no_zero)⁻¹ :
          PowerSeries (markedCapLowerField ω.width)) = 1 := by
    have h := congrArg PowerSeries.constantCoeff (Units.inv_mul
      (liveCapGaugeResidue α (OneTailActualCap.ofCut (rotate H) ω.width hcapT).lowerInverse
        (OneTailActualCap.ofCut (rotate H) ω.width hcapT).no_zero))
    rw [map_mul, liveCapGaugeResidue_const' α _ _, mul_one] at h
    simpa using h
  have hR0 : ∀ {m : ℕ} (U : BetaDiagram (m + 1)) (Rs : PowerSeries (markedCapLowerField ω.width)),
      (∀ i : ℕ, i ≤ ω.width → algebraMap (markedCapLowerField ω.width) PhysicalCoframeField
        (PowerSeries.coeff i Rs) = (physicalCoframe U).coeff i) →
      PowerSeries.constantCoeff Rs = 1 := by
    intro m U Rs hR
    apply (algebraMap (markedCapLowerField ω.width) PhysicalCoframeField).injective
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply, physicalCoframe_coeff_zero,
      map_one] using hR 0 (Nat.zero_le _)
  have hu₀ : PowerSeries.constantCoeff
      ((↑(liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcapF).lowerInverse
        (OneTailActualCap.ofCut H ω.width hcapF).no_zero)⁻¹ :
          PowerSeries (markedCapLowerField ω.width)) * Rs₀) = 1 := by
    rw [map_mul, hinvf, hR0 U₀ Rs₀ hR₀, one_mul]
  have hu₁ : PowerSeries.constantCoeff
      ((↑(liveCapGaugeResidue α (OneTailActualCap.ofCut (rotate H) ω.width hcapT).lowerInverse
        (OneTailActualCap.ofCut (rotate H) ω.width hcapT).no_zero)⁻¹ :
          PowerSeries (markedCapLowerField ω.width)) * Rs₁) = 1 := by
    rw [map_mul, hinvt, hR0 U₁ Rs₁ hR₁, one_mul]
  have hsum : coframeTensor ω.width ((↑(liveCapGaugeResidue α
        (OneTailActualCap.ofCut H ω.width hcapF).lowerInverse
        (OneTailActualCap.ofCut H ω.width hcapF).no_zero)⁻¹ :
          PowerSeries (markedCapLowerField ω.width)) * Rs₀) q₀ +
      coframeTensor ω.width ((↑(liveCapGaugeResidue α
        (OneTailActualCap.ofCut (rotate H) ω.width hcapT).lowerInverse
        (OneTailActualCap.ofCut (rotate H) ω.width hcapT).no_zero)⁻¹ :
          PowerSeries (markedCapLowerField ω.width)) * Rs₁) q₁ =
      2 • coframeTensor ω.width 1 S₀ := by
    have h := cleared_live_matrix_unique (markedCapRawEval ω.width) he α
      (cleared_live_matrix_add (markedCapRawEval ω.width) α hres₀ hres₁) hF
    rw [two_smul]
    apply neg_injective
    simpa only [neg_add] using h
  have hpair := trunc_factors_of_normalized_coframe_pair_eq_two ω.width hu₀ hu₁ hq₀ hq₁
    (map_one _) hS two_ne_zero hsum (trunc_swap hprod₀) (trunc_swap hprod₁)
  have hgf' := trunc_unit_of_normalized _ Rs₀ (liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcapF).lowerInverse
    (OneTailActualCap.ofCut H ω.width hcapF).no_zero) hpair.1.1
  have hgt' := trunc_unit_of_normalized _ Rs₁ (liveCapGaugeResidue α
    (OneTailActualCap.ofCut (rotate H) ω.width hcapT).lowerInverse
    (OneTailActualCap.ofCut (rotate H) ω.width hcapT).no_zero) hpair.2.1
  have hcap : PowerSeries.trunc (ω.width + 1)
      ((liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcapF).lowerInverse
        (OneTailActualCap.ofCut H ω.width hcapF).no_zero : PowerSeries (markedCapLowerField ω.width)) *
       (liveCapGaugeResidue α (OneTailActualCap.ofCut (rotate H) ω.width hcapT).lowerInverse
        (OneTailActualCap.ofCut (rotate H) ω.width hcapT).no_zero :
          PowerSeries (markedCapLowerField ω.width))) =
      PowerSeries.trunc (ω.width + 1) (Rs₀ * Rs₁) := by
    refine Eq.trans (by rw [← PowerSeries.trunc_trunc_mul, hgf', PowerSeries.trunc_trunc_mul])
      (by rw [← PowerSeries.trunc_mul_trunc, hgt', PowerSeries.trunc_mul_trunc] :
        PowerSeries.trunc (ω.width + 1) (Rs₀ * _) =
          PowerSeries.trunc (ω.width + 1) (Rs₀ * Rs₁))
  have hmain := live_cap_flags_of_two_windows hw U₀ U₁ hU₀ hU₁ hs₀ hs₁ Wd hWc hWw α
    (fun σ => (OneTailActualCap.ofCut _ ω.width
      (show HasPhysicalSquareCutBefore (if σ then rotate H else H) (ω.width + 1) by
        cases σ; exact hcapF; exact hcapT)).rows)
    (fun σ => (OneTailActualCap.ofCut _ ω.width
      (show HasPhysicalSquareCutBefore (if σ then rotate H else H) (ω.width + 1) by
        cases σ; exact hcapF; exact hcapT)).cols)
    (fun σ => (OneTailActualCap.ofCut _ ω.width
      (show HasPhysicalSquareCutBefore (if σ then rotate H else H) (ω.width + 1) by
        cases σ; exact hcapF; exact hcapT)).lowerInverse)
    (fun σ => (OneTailActualCap.ofCut _ ω.width
      (show HasPhysicalSquareCutBefore (if σ then rotate H else H) (ω.width + 1) by
        cases σ; exact hcapF; exact hcapT)).no_zero)
    (fun σ => (OneTailActualCap.ofCut _ ω.width
      (show HasPhysicalSquareCutBefore (if σ then rotate H else H) (ω.width + 1) by
        cases σ; exact hcapF; exact hcapT)).lower_inverse_laws.1)
    (fun σ => (OneTailActualCap.ofCut _ ω.width
      (show HasPhysicalSquareCutBefore (if σ then rotate H else H) (ω.width + 1) by
        cases σ; exact hcapF; exact hcapT)).lower_inverse_laws.2)
    Rs₀ q₀ Rs₁ q₁ S₀ hS
    (fun i => hR₀ i.val (by omega)) (fun i => hR₁ i.val (by omega))
    (fun i => hL₀ i.val (by omega)) (fun i => hL₁ i.val (by omega)) hq₀ hq₁ hS0 hprod₀ hprod₁
    hcap (Qf + Qt) (fun σ => if σ then Qt else Qf) rfl htrace hF hres₀ hres₁
  exact ⟨hmain.1, hmain.2, ⟨hU₀, hU₁, betaRealize_connected U₀ hU₀, betaRealize_connected U₁ hU₁,
    betaRealize_span_eq U₀ hU₀ hs₀, betaRealize_span_eq U₁ hU₁ hs₁, hwh₀, hwh₁⟩,
    q₀, fun i => hR₁ i.val (by omega), fun i => hL₀ i.val (by omega), hpair.1.2, hgt'⟩

end SkewRestorationBash
