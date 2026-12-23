/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.ConnectedPoleOfWindow
import SkewRestorationBash.Exit.LiveCapOneHead

/-!
# `lem:ordinary-live-cap` for a live forward window (`lem:ordinary-live-cap`)

The forward window theorem supplies the live head, its beta diagram `U`, the coframes and the
cleared residue.  The reflected coframe of `U` is the right series of the turned reading.  With the
other head of zero residue (one live source occurrence), `live_cap_flags_of_one_live` gives the cap
flags for the two readings `U` and `U.rotation`, with no diagram chosen in advance.
-/

open scoped Matrix

namespace SkewRestorationBash

open Polynomial SkewAreaInduction SkewGluing
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (span rowSet colSet)

/-- **`lem:ordinary-live-cap` for a live forward window.**  The two readings of the mate use the
actual caps of `H` and `rotate H`; the live head is the forward window and the other head has zero
residue.  `hgprod` is the paired cap product at the pole equal to the source product, and `htrace`
the signed cap trace.  The conclusion gives, for the beta diagram `U` of the window flags and its
rotation, the cap flags "columns proper, all but one full row" in both readings. -/
theorem live_cap_flags_of_window {ω : MarkedInner} {D H : Diagram} {N : ℕ}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hNH : SkewGluing.span H = N + 1) (hN : N + 1 = SkewGluing.span D * ω.period.toNat + ω.width)
    (α : markedCapLowerField ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < SkewGluing.span D)
    (hcapσ : ∀ σ : Bool, HasPhysicalSquareCutBefore (if σ then rotate H else H) (ω.width + 1))
    (hlive : oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
      (Fin.last ω.width) ≠ 0)
    (Q Z : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) PhysicalCoframeField)
    (hQ : Q.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j)
    (hZ : HasClearedLiveMatrix (markedCapRawEval ω.width) α Z 0)
    (S : PowerSeries (markedCapLowerField ω.width)) (hS : PowerSeries.constantCoeff S = 1)
    (hF' : HasClearedLiveMatrix (markedCapRawEval ω.width) α (Q + Z)
      (-coframeTensor ω.width 1 S))
    (hgprod : PowerSeries.trunc (ω.width + 1)
      ((liveCapGaugeResidue α (OneTailActualCap.ofCut _ ω.width (hcapσ false)).lowerInverse
          (OneTailActualCap.ofCut _ ω.width (hcapσ false)).no_zero :
            PowerSeries (markedCapLowerField ω.width)) *
        (liveCapGaugeResidue α (OneTailActualCap.ofCut _ ω.width (hcapσ true)).lowerInverse
          (OneTailActualCap.ofCut _ ω.width (hcapσ true)).no_zero :
            PowerSeries (markedCapLowerField ω.width))) = PowerSeries.trunc (ω.width + 1) S) :
    ∃ (m : ℕ) (U : BetaDiagram (m + 1)), U.Connected ∧
      (-Matrix.trace ((liveCapNormalized
        ((OneTailActualCap.ofCut _ ω.width (hcapσ false)).lowerInverse.map
          (algebraMap (markedCapLowerField ω.width) PhysicalCoframeField))
        (OneTailActualCap.ofCut _ ω.width (hcapσ false)).no_zero +
        liveCapNormalized ((OneTailActualCap.ofCut _ ω.width (hcapσ true)).lowerInverse.map
          (algebraMap (markedCapLowerField ω.width) PhysicalCoframeField))
        (OneTailActualCap.ofCut _ ω.width (hcapσ true)).no_zero) * rawBeforePole ω.width) =
        ((m + m : ℕ) : PhysicalCoframeField) →
      ∀ σ : Bool, ((OneTailActualCap.ofCut _ ω.width (hcapσ σ)).cols.map Fin.valEmbedding =
          colSet (if σ then U.rotation else U)) ∧
        ∃ s ∈ insert ω.width (rowSet (if σ then U.rotation else U)),
          s ∉ (OneTailActualCap.ofCut _ ω.width (hcapσ σ)).rows.map Fin.valEmbedding ∧
          (OneTailActualCap.ofCut _ ω.width (hcapσ σ)).rows.map Fin.valEmbedding =
            (insert ω.width (rowSet (if σ then U.rotation else U))).erase s) := by
  have hw : 0 < ω.width := by
    have := hω.width_pos
    have h : (0 : ℤ) < (ω.width : ℤ) := by change 0 < ω.widthZ; omega
    exact_mod_cast h
  obtain ⟨m, U, Rs, q, hR, hq, -, hprodR, hL, hres, hUc, s, r, c, V, top, bot, σ, -, -, -, hcb,
    hrt, -, hσt, hσb, hUr, hUc', -, -⟩ :=
    matching_occurrence_coframes_of_window_cleared hω hp hD hI hH hWhole hNH hN α hj hjM
      (hcapσ false) hlive Q Z (Q + Z) hQ rfl hZ S hS hF'
  have hnorm : U.col (Fin.last m) = 0 := by
    rw [hUc' (Fin.last m), Fin.rev_last, hσb, hcb]; rfl
  have hrow : U.row 0 = (ω.width : ℤ) := by
    rw [hUr 0, Fin.rev_zero, hσt, hrt]; rfl
  have hspan : span U = ω.width := by
    unfold SkewCoframeRigidity.Coframe.span SkewCofactorIndependence.BetaDiagram.largestLabel
    rw [hrow, hnorm]; simp
  refine ⟨m, U, hUc, fun htr σ' => ?_⟩
  set A : ∀ σ : Bool, OneTailActualCap (if σ then rotate H else H) ω.width :=
    fun σ => OneTailActualCap.ofCut _ ω.width (hcapσ σ) with hA
  set gf : (PowerSeries (markedCapLowerField ω.width)) :=
    (liveCapGaugeResidue α (A false).lowerInverse (A false).no_zero :
      PowerSeries (markedCapLowerField ω.width)) with hgf
  have hinv : ∀ σ, PowerSeries.constantCoeff
      (↑(liveCapGaugeResidue α (A σ).lowerInverse (A σ).no_zero)⁻¹ :
        PowerSeries (markedCapLowerField ω.width)) = 1 := by
    intro σ
    have h := congrArg PowerSeries.constantCoeff
      (Units.inv_mul (liveCapGaugeResidue α (A σ).lowerInverse (A σ).no_zero))
    rw [map_mul, liveCapGaugeResidue_const (A σ) α, mul_one] at h
    simpa using h
  have hR0 : PowerSeries.constantCoeff Rs = 1 := by
    apply (algebraMap (markedCapLowerField ω.width) PhysicalCoframeField).injective
    simpa only [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      physicalCoframe_coeff_zero, map_one] using hR 0
  have hcapD := live_cap_flags_of_one_live hw
    (fun σ => if σ then U.rotation else U)
    (fun σ => by cases σ; exact hUc; exact hUc.rotation)
    (fun σ => by
      cases σ
      · exact hspan
      · exact (SkewCoframeRigidity.Coframe.span_rotation U).trans hspan)
    α (fun σ => (A σ).rows) (fun σ => (A σ).cols) (fun σ => (A σ).lowerInverse)
    (fun σ => (A σ).no_zero) (fun σ => (A σ).lower_inverse_laws.1)
    (fun σ => (A σ).lower_inverse_laws.2)
    (fun σ => if σ then q * (↑(liveCapGaugeResidue α (A false).lowerInverse
      (A false).no_zero)⁻¹ : PowerSeries (markedCapLowerField ω.width)) else Rs) S hS
    (fun σ i => by
      cases σ
      · exact hR i
      · exact hL i)
    (hgprod.trans hprodR.symm) (Q + Z) (fun σ => if σ then Z else Q) rfl htr
    (fun σ => if σ then 0 else
      -coframeTensor ω.width ((↑(liveCapGaugeResidue α (A false).lowerInverse
        (A false).no_zero)⁻¹ : PowerSeries (markedCapLowerField ω.width)) * Rs) q)
    hF'
    (fun σ => by cases σ; exact hres; simpa using hZ)
    (fun σ => by cases σ; exact Or.inr ⟨q, hq, rfl⟩; exact Or.inl rfl)
    (fun σ => by
      cases σ
      · change PowerSeries.constantCoeff (_ * Rs) = 1
        rw [map_mul, hinv false, hR0, one_mul]
      · change PowerSeries.constantCoeff (_ * (q * _)) = 1
        rw [map_mul, map_mul, hinv true, hinv false, hq, one_mul, one_mul])
  exact hcapD σ'

/-- **`lem:ordinary-live-cap` for a live turned window.**  The two readings of the mate use the
actual caps of `H` and `rotate H`; the live head is the forward window and the other head has zero
residue.  `hgprod` is the paired cap product at the pole equal to the source product, and `htrace`
the signed cap trace.  The conclusion gives, for the beta diagram `U` of the window flags and its
rotation, the cap flags "columns proper, all but one full row" in both readings. -/
theorem live_cap_flags_of_window_turned {ω : MarkedInner} {D H : Diagram} {N : ℕ}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hNH : SkewGluing.span H = N + 1) (hN : N + 1 = SkewGluing.span D * ω.period.toNat + ω.width)
    (α : markedCapLowerField ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < SkewGluing.span D)
    (hcapσ : ∀ σ : Bool, HasPhysicalSquareCutBefore (if σ then rotate H else H) (ω.width + 1))
    (hlive : oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j 0
      (Fin.last ω.width) ≠ 0)
    (Q Z : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) PhysicalCoframeField)
    (hQ : Q.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j)
    (hZ : HasClearedLiveMatrix (markedCapRawEval ω.width) α Z 0)
    (S : PowerSeries (markedCapLowerField ω.width)) (hS : PowerSeries.constantCoeff S = 1)
    (hF' : HasClearedLiveMatrix (markedCapRawEval ω.width) α (Z + Q)
      (-coframeTensor ω.width 1 S))
    (hgprod : PowerSeries.trunc (ω.width + 1)
      ((liveCapGaugeResidue α (OneTailActualCap.ofCut _ ω.width (hcapσ false)).lowerInverse
          (OneTailActualCap.ofCut _ ω.width (hcapσ false)).no_zero :
            PowerSeries (markedCapLowerField ω.width)) *
        (liveCapGaugeResidue α (OneTailActualCap.ofCut _ ω.width (hcapσ true)).lowerInverse
          (OneTailActualCap.ofCut _ ω.width (hcapσ true)).no_zero :
            PowerSeries (markedCapLowerField ω.width))) = PowerSeries.trunc (ω.width + 1) S) :
    ∃ (m : ℕ) (U : BetaDiagram (m + 1)), U.Connected ∧
      (-Matrix.trace ((liveCapNormalized
        ((OneTailActualCap.ofCut _ ω.width (hcapσ false)).lowerInverse.map
          (algebraMap (markedCapLowerField ω.width) PhysicalCoframeField))
        (OneTailActualCap.ofCut _ ω.width (hcapσ false)).no_zero +
        liveCapNormalized ((OneTailActualCap.ofCut _ ω.width (hcapσ true)).lowerInverse.map
          (algebraMap (markedCapLowerField ω.width) PhysicalCoframeField))
        (OneTailActualCap.ofCut _ ω.width (hcapσ true)).no_zero) * rawBeforePole ω.width) =
        ((m + m : ℕ) : PhysicalCoframeField) →
      ∀ σ : Bool, ((OneTailActualCap.ofCut _ ω.width (hcapσ σ)).cols.map Fin.valEmbedding =
          colSet (if σ then U else U.rotation)) ∧
        ∃ s ∈ insert ω.width (rowSet (if σ then U else U.rotation)),
          s ∉ (OneTailActualCap.ofCut _ ω.width (hcapσ σ)).rows.map Fin.valEmbedding ∧
          (OneTailActualCap.ofCut _ ω.width (hcapσ σ)).rows.map Fin.valEmbedding =
            (insert ω.width (rowSet (if σ then U else U.rotation))).erase s) := by
  have hw : 0 < ω.width := by
    have := hω.width_pos
    have h : (0 : ℤ) < (ω.width : ℤ) := by change 0 < ω.widthZ; omega
    exact_mod_cast h
  obtain ⟨m, U, Rs, q, hR, hq, -, hprodR, hL, hres, hUc, s, r, c, V, top, bot, σ, -, -, -, hcb,
    hrt, -, hσt, hσb, hUr, hUc', -, -⟩ :=
    matching_occurrence_coframes_of_window_cleared_turned hω hp hD hI hH hWhole hNH hN α hj hjM
      (hcapσ true) hlive Q Z (Z + Q) hQ (add_comm _ _) hZ S hS hF'
  have hnorm : U.col (Fin.last m) = 0 := by
    rw [hUc' (Fin.last m), Fin.rev_last, hσb, hcb]; rfl
  have hrow : U.row 0 = (ω.width : ℤ) := by
    rw [hUr 0, Fin.rev_zero, hσt, hrt]; rfl
  have hspan : span U = ω.width := by
    unfold SkewCoframeRigidity.Coframe.span SkewCofactorIndependence.BetaDiagram.largestLabel
    rw [hrow, hnorm]; simp
  refine ⟨m, U, hUc, fun htr σ' => ?_⟩
  set A : ∀ σ : Bool, OneTailActualCap (if σ then rotate H else H) ω.width :=
    fun σ => OneTailActualCap.ofCut _ ω.width (hcapσ σ) with hA
  have hinv : ∀ σ, PowerSeries.constantCoeff
      (↑(liveCapGaugeResidue α (A σ).lowerInverse (A σ).no_zero)⁻¹ :
        PowerSeries (markedCapLowerField ω.width)) = 1 := by
    intro σ
    have h := congrArg PowerSeries.constantCoeff
      (Units.inv_mul (liveCapGaugeResidue α (A σ).lowerInverse (A σ).no_zero))
    rw [map_mul, liveCapGaugeResidue_const (A σ) α, mul_one] at h
    simpa using h
  have hR0 : PowerSeries.constantCoeff Rs = 1 := by
    apply (algebraMap (markedCapLowerField ω.width) PhysicalCoframeField).injective
    simpa only [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      physicalCoframe_coeff_zero, map_one] using hR 0
  have hcapD := live_cap_flags_of_one_live hw
    (fun σ => if σ then U else U.rotation)
    (fun σ => by cases σ; exact hUc.rotation; exact hUc)
    (fun σ => by
      cases σ
      · exact (SkewCoframeRigidity.Coframe.span_rotation U).trans hspan
      · exact hspan)
    α (fun σ => (A σ).rows) (fun σ => (A σ).cols) (fun σ => (A σ).lowerInverse)
    (fun σ => (A σ).no_zero) (fun σ => (A σ).lower_inverse_laws.1)
    (fun σ => (A σ).lower_inverse_laws.2)
    (fun σ => if σ then Rs else q * (↑(liveCapGaugeResidue α (A true).lowerInverse
      (A true).no_zero)⁻¹ : PowerSeries (markedCapLowerField ω.width))) S hS
    (fun σ i => by
      cases σ
      · exact hL i
      · exact hR i)
    ((hgprod.trans hprodR.symm).trans (by
      change _ = PowerSeries.trunc _ ((q * _) * Rs)
      rw [mul_comm]; rfl)) (Z + Q) (fun σ => if σ then Q else Z) rfl htr
    (fun σ => if σ then
      -coframeTensor ω.width ((↑(liveCapGaugeResidue α (A true).lowerInverse
        (A true).no_zero)⁻¹ : PowerSeries (markedCapLowerField ω.width)) * Rs) q else 0)
    hF'
    (fun σ => by cases σ; simpa using hZ; exact hres)
    (fun σ => by cases σ; exact Or.inl rfl; exact Or.inr ⟨q, hq, rfl⟩)
    (fun σ => by
      cases σ
      · change PowerSeries.constantCoeff (_ * (q * _)) = 1
        rw [map_mul, map_mul, hinv false, hinv true, hq, one_mul, one_mul]
      · change PowerSeries.constantCoeff (_ * Rs) = 1
        rw [map_mul, hinv true, hR0, one_mul])
  exact hcapD σ'


end SkewRestorationBash
