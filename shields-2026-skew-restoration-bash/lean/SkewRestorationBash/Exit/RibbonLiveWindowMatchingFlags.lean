/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonLiveWindowRegularFlags

/-!
# The coframes of a live window head, with the window flags

The comparison of the window head with the source tensor, in either reading, carrying the flags of
the window, the inverse of their block and the beta diagram relation of the same coframe.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction MarkedInner

local notation "Kphys" => PhysicalCoframeField

set_option maxHeartbeats 800000 in
-- The comparison runs through the exported window data.
/-- **Coframes of a window head**, for a read diagram with its grid cuts. -/
theorem matchingWindowCore {ω : MarkedInner} {M N : ℕ} {H : Diagram}
    (hw : 0 < ω.width) (hwp : ω.width < ω.period.toNat) (hH : IsConnectedSkew H)
    (hNH : span H = N + 1) (hN : N + 1 = M * ω.period.toNat + ω.width)
    (cH : OrdinaryRibbonGridCuts H M ω.period.toNat ω.width)
    (hcap : HasPhysicalSquareCutBefore H (ω.width + 1))
    (α : markedCapLowerField ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < M)
    (hlive : oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
      (Fin.last ω.width) ≠ 0)
    (Q Z F : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) PhysicalCoframeField)
    (hQ : Q.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j)
    (hpair : F = Q + Z) (hZ : HasClearedLiveMatrix (markedCapRawEval ω.width) α Z 0)
    (S : PowerSeries (markedCapLowerField ω.width)) (hS : PowerSeries.constantCoeff S = 1)
    (hF : HasClearedLiveMatrix (markedCapRawEval ω.width) α F (-coframeTensor ω.width 1 S)) :
    ∃ (m : ℕ) (U : SkewCofactorIndependence.BetaDiagram (m + 1))
      (Rs q : PowerSeries (markedCapLowerField ω.width)),
      (∀ i : Fin (ω.width + 1), algebraMap (markedCapLowerField ω.width) PhysicalCoframeField
        (PowerSeries.coeff i.val Rs) = (physicalCoframe U).coeff i.val) ∧
      PowerSeries.constantCoeff q = 1 ∧
      PowerSeries.trunc (ω.width + 1) (liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcap).lowerInverse (OneTailActualCap.ofCut H ω.width hcap).no_zero :
            PowerSeries (markedCapLowerField ω.width)) =
        PowerSeries.trunc (ω.width + 1) Rs ∧
      PowerSeries.trunc (ω.width + 1) (Rs * (q * (↑(liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcap).lowerInverse (OneTailActualCap.ofCut H ω.width hcap).no_zero)⁻¹ :
            PowerSeries (markedCapLowerField ω.width)))) =
        PowerSeries.trunc (ω.width + 1) S ∧
      U.Connected ∧
      ∃ (s : Finset (Fin (cellProfile H).1)) (r c : ↥s ↪ Fin (ω.width + 1))
        (V : Matrix ↥s ↥s SkewCoframeRigidity.Coframe.CohField) (top bot : ↥s)
        (σ : Fin (m + 1) ≃ ↥s),
        Fintype.card ↥s = m + 1 ∧
        (physicalRawMatrix (ω.width + 1)).submatrix r c * V = 1 ∧
        V * (physicalRawMatrix (ω.width + 1)).submatrix r c = 1 ∧
        c bot = 0 ∧ r top = Fin.last ω.width ∧
        V bot top = (noTailTopEval ω.width (X - C α))⁻¹ ∧
        σ (Fin.last m) = top ∧ σ 0 = bot ∧
        (∀ i, U.row i = ((r (σ (Fin.rev i))).val : ℤ)) ∧
        (∀ i, U.col i = ((c (σ (Fin.rev i))).val : ℤ)) ∧
        Q.map positiveRawEmbedding = normalizedInverse
          (liveGauge ω.width (noTailTopEval ω.width)
            (liveCapPolynomialGauge (livePhysicalLowerLetters ω.width)
              (OneTailActualCap.ofCut H ω.width hcap).lowerInverse
              (OneTailActualCap.ofCut H ω.width hcap).no_zero))
          (embeddedNegativeInverse r c V) ∧
        ∀ (hTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
          (hjb : j * ω.period.toNat + (ω.width + 1) ≤ N + 1),
          (∀ x, x ∈ Set.range r ↔
            strideWindow hjb x ∈ Set.range (wholeProperRows (cellProfile H).2 hTop)) ∧
          (∀ x, x ∈ Set.range c ↔
            strideWindow hjb x ∈ Set.range (wholeProperCols (cellProfile H).2 hTop)) ∧
          (∀ i, j * ω.period.toNat + (r i).val =
            (wholeProperRows (cellProfile H).2 hTop i.val).val) ∧
          (∀ i, j * ω.period.toNat + (c i).val =
            (wholeProperCols (cellProfile H).2 hTop i.val).val) := by
  have hQcl := cleared_live_matrix_of_sub (markedCapRawEval ω.width) α hF hZ hpair
  have hR : -coframeTensor ω.width 1 S ≠ 0 := by
    intro h0
    have h1 := congrFun (congrFun h0 0) (Fin.last ω.width)
    simp [coframeTensor, Matrix.vecMulVec_apply, coframeColumn, coframeRow, Fin.rev_last,
      hS] at h1
  obtain ⟨m, U, Qw, Rs, q, hQw, hcoef, hq0, hcl, s, r, c, V, top, bot, σ, hm, hAV, hVA, hbot,
      htop, hVc, hσt, hσb, hUcon, hUr, hUc, hband, hflags⟩ :=
    liveWindowClearedRegular'' hw hwp hH hNH hN cH hcap α hj hjM
      (corner_value_of_residue_ne_zero hw hwp hH hNH hN cH hcap α hj hjM hlive Q hQ _ hR hQcl)
  have hQQ : Qw = Q := Matrix.map_injective positiveRawEmbedding.injective (hQw.trans hQ.symm)
  rw [hQQ] at hcl hband
  have hten := cleared_live_matrix_unique (markedCapRawEval ω.width)
    (marked_cap_raw_eval_injective hw) α hcl hQcl
  have hten' : coframeTensor ω.width 1 S = coframeTensor ω.width
      ((↑(liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcap).lowerInverse
        (OneTailActualCap.ofCut H ω.width hcap).no_zero)⁻¹ :
          PowerSeries (markedCapLowerField ω.width)) * Rs) q := neg_injective hten.symm
  set G : (PowerSeries (markedCapLowerField ω.width))ˣ :=
    liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcap).lowerInverse
      (OneTailActualCap.ofCut H ω.width hcap).no_zero with hG
  have hG0 := liveCapGaugeResidue_const (OneTailActualCap.ofCut H ω.width hcap) α
  set Gi : PowerSeries (markedCapLowerField ω.width) :=
    (↑G⁻¹ : PowerSeries (markedCapLowerField ω.width)) with hGi
  set Gp : PowerSeries (markedCapLowerField ω.width) :=
    (G : PowerSeries (markedCapLowerField ω.width)) with hGp
  have hGG : Gp * Gi = 1 := Units.mul_inv G
  have hGi0 : PowerSeries.constantCoeff Gi = 1 := by
    have h := congrArg PowerSeries.constantCoeff (Units.inv_mul G)
    rw [map_mul, hG0, mul_one, map_one] at h
    exact h
  have hRs0 : PowerSeries.constantCoeff Rs = 1 := by
    apply (algebraMap (markedCapLowerField ω.width) PhysicalCoframeField).injective
    simpa only [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      physicalCoframe_coeff_zero, map_one] using hcoef 0
  have hu : PowerSeries.constantCoeff (Gi * Rs) = 1 := by
    rw [map_mul, hGi0, hRs0, one_mul]
  obtain ⟨h1, h2⟩ := trunc_factors_of_normalized_coframe_tensor_eq ω.width (map_one _) hS hu hq0
    hten'
  refine ⟨m, U, Rs, q, hcoef, hq0, ?_, ?_, hUcon, s, r, c, V, top, bot, σ, hm, hAV, hVA, hbot,
    htop, hVc, hσt, hσb, hUr, hUc, hband, hflags⟩
  · have hh : PowerSeries.trunc (ω.width + 1) (Gp * (Gi * Rs)) =
        PowerSeries.trunc (ω.width + 1) (Gp * 1) := by
      rw [← PowerSeries.trunc_mul_trunc Gp (Gi * Rs), ← h1, PowerSeries.trunc_mul_trunc]
    rw [← mul_assoc, hGG, one_mul, mul_one] at hh
    exact hh.symm
  · have e1 : Rs * (q * Gi) = (Gi * Rs) * q := by ring
    rw [e1, ← PowerSeries.trunc_trunc_mul (Gi * Rs) q, ← h1, PowerSeries.trunc_trunc_mul, one_mul]
    exact h2.symm

/-- **Coframes of a window head with the window flags**, forward reading. -/
theorem matching_occurrence_coframes_of_window' {ω : MarkedInner} {D H : Diagram} {N : ℕ}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hNH : span H = N + 1) (hN : N + 1 = span D * ω.period.toNat + ω.width)
    (α : markedCapLowerField ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span D)
    (hcap : HasPhysicalSquareCutBefore H (ω.width + 1))
    (hlive : oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
      (Fin.last ω.width) ≠ 0)
    (Q Z F : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) PhysicalCoframeField)
    (hQ : Q.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j)
    (hpair : F = Q + Z) (hZ : HasClearedLiveMatrix (markedCapRawEval ω.width) α Z 0)
    (S : PowerSeries (markedCapLowerField ω.width)) (hS : PowerSeries.constantCoeff S = 1)
    (hF' : HasClearedLiveMatrix (markedCapRawEval ω.width) α F (-coframeTensor ω.width 1 S)) :
    ∃ (m : ℕ) (U : SkewCofactorIndependence.BetaDiagram (m + 1))
      (Rs q : PowerSeries (markedCapLowerField ω.width)),
      (∀ i : Fin (ω.width + 1), algebraMap (markedCapLowerField ω.width) PhysicalCoframeField
        (PowerSeries.coeff i.val Rs) = (physicalCoframe U).coeff i.val) ∧
      PowerSeries.constantCoeff q = 1 ∧
      PowerSeries.trunc (ω.width + 1) (liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcap).lowerInverse (OneTailActualCap.ofCut H ω.width hcap).no_zero :
            PowerSeries (markedCapLowerField ω.width)) =
        PowerSeries.trunc (ω.width + 1) Rs ∧
      PowerSeries.trunc (ω.width + 1) (Rs * (q * (↑(liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcap).lowerInverse (OneTailActualCap.ofCut H ω.width hcap).no_zero)⁻¹ :
            PowerSeries (markedCapLowerField ω.width)))) =
        PowerSeries.trunc (ω.width + 1) S ∧
      U.Connected ∧
      ∃ (s : Finset (Fin (cellProfile H).1)) (r c : ↥s ↪ Fin (ω.width + 1))
        (V : Matrix ↥s ↥s SkewCoframeRigidity.Coframe.CohField) (top bot : ↥s)
        (σ : Fin (m + 1) ≃ ↥s),
        Fintype.card ↥s = m + 1 ∧
        (physicalRawMatrix (ω.width + 1)).submatrix r c * V = 1 ∧
        V * (physicalRawMatrix (ω.width + 1)).submatrix r c = 1 ∧
        c bot = 0 ∧ r top = Fin.last ω.width ∧
        V bot top = (noTailTopEval ω.width (X - C α))⁻¹ ∧
        σ (Fin.last m) = top ∧ σ 0 = bot ∧
        (∀ i, U.row i = ((r (σ (Fin.rev i))).val : ℤ)) ∧
        (∀ i, U.col i = ((c (σ (Fin.rev i))).val : ℤ)) ∧
        Q.map positiveRawEmbedding = normalizedInverse
          (liveGauge ω.width (noTailTopEval ω.width)
            (liveCapPolynomialGauge (livePhysicalLowerLetters ω.width)
              (OneTailActualCap.ofCut H ω.width hcap).lowerInverse
              (OneTailActualCap.ofCut H ω.width hcap).no_zero))
          (embeddedNegativeInverse r c V) ∧
        ∀ (hTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
          (hjb : j * ω.period.toNat + (ω.width + 1) ≤ N + 1),
          (∀ x, x ∈ Set.range r ↔
            strideWindow hjb x ∈ Set.range (wholeProperRows (cellProfile H).2 hTop)) ∧
          (∀ x, x ∈ Set.range c ↔
            strideWindow hjb x ∈ Set.range (wholeProperCols (cellProfile H).2 hTop)) ∧
          (∀ i, j * ω.period.toNat + (r i).val =
            (wholeProperRows (cellProfile H).2 hTop i.val).val) ∧
          (∀ i, j * ω.period.toNat + (c i).val =
            (wholeProperCols (cellProfile H).2 hTop i.val).val) := by
  have hF := hω.1.isConnectedSkew_compose hD
  obtain ⟨hspan, cf, cfr⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  have hw : 0 < ω.width := by
    have := hω.width_pos
    have h : (0 : ℤ) < (ω.width : ℤ) := by change 0 < ω.widthZ; omega
    exact_mod_cast h
  have hwp : ω.width < ω.period.toNat := by
    have h := hω.width_lt_period
    have h2 := hω.1.period_toNat_cast
    have : (ω.width : ℤ) < (ω.period.toNat : ℤ) := by rw [h2]; exact h
    exact_mod_cast this
  obtain ⟨cH, -⟩ := ordinary_ribbon_mate_grid_cuts hF hH hWhole hspan hwp cf cfr
  exact matchingWindowCore hw hwp hH hNH hN cH hcap α hj hjM hlive Q Z F hQ hpair hZ S hS hF'

/-- The turned reading: the read of the rotated mate. -/
theorem matching_occurrence_coframes_of_window_turned {ω : MarkedInner} {D H : Diagram}
    {N : ℕ}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hNH : span H = N + 1) (hN : N + 1 = span D * ω.period.toNat + ω.width)
    (α : markedCapLowerField ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span D)
    (hcap : HasPhysicalSquareCutBefore (rotate H) (ω.width + 1))
    (hlive : oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j 0
      (Fin.last ω.width) ≠ 0)
    (Q Z F : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) PhysicalCoframeField)
    (hQ : Q.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j)
    (hpair : F = Q + Z) (hZ : HasClearedLiveMatrix (markedCapRawEval ω.width) α Z 0)
    (S : PowerSeries (markedCapLowerField ω.width)) (hS : PowerSeries.constantCoeff S = 1)
    (hF' : HasClearedLiveMatrix (markedCapRawEval ω.width) α F (-coframeTensor ω.width 1 S)) :
    ∃ (m : ℕ) (U : SkewCofactorIndependence.BetaDiagram (m + 1))
      (Rs q : PowerSeries (markedCapLowerField ω.width)),
      (∀ i : Fin (ω.width + 1), algebraMap (markedCapLowerField ω.width) PhysicalCoframeField
        (PowerSeries.coeff i.val Rs) = (physicalCoframe U).coeff i.val) ∧
      PowerSeries.constantCoeff q = 1 ∧
      PowerSeries.trunc (ω.width + 1) (liveCapGaugeResidue α (OneTailActualCap.ofCut (rotate H) ω.width hcap).lowerInverse (OneTailActualCap.ofCut (rotate H) ω.width hcap).no_zero :
            PowerSeries (markedCapLowerField ω.width)) =
        PowerSeries.trunc (ω.width + 1) Rs ∧
      PowerSeries.trunc (ω.width + 1) (Rs * (q * (↑(liveCapGaugeResidue α (OneTailActualCap.ofCut (rotate H) ω.width hcap).lowerInverse (OneTailActualCap.ofCut (rotate H) ω.width hcap).no_zero)⁻¹ :
            PowerSeries (markedCapLowerField ω.width)))) =
        PowerSeries.trunc (ω.width + 1) S ∧
      U.Connected ∧
      ∃ (s : Finset (Fin (cellProfile (rotate H)).1)) (r c : ↥s ↪ Fin (ω.width + 1))
        (V : Matrix ↥s ↥s SkewCoframeRigidity.Coframe.CohField) (top bot : ↥s)
        (σ : Fin (m + 1) ≃ ↥s),
        Fintype.card ↥s = m + 1 ∧
        (physicalRawMatrix (ω.width + 1)).submatrix r c * V = 1 ∧
        V * (physicalRawMatrix (ω.width + 1)).submatrix r c = 1 ∧
        c bot = 0 ∧ r top = Fin.last ω.width ∧
        V bot top = (noTailTopEval ω.width (X - C α))⁻¹ ∧
        σ (Fin.last m) = top ∧ σ 0 = bot ∧
        (∀ i, U.row i = ((r (σ (Fin.rev i))).val : ℤ)) ∧
        (∀ i, U.col i = ((c (σ (Fin.rev i))).val : ℤ)) ∧
        Q.map positiveRawEmbedding = normalizedInverse
          (liveGauge ω.width (noTailTopEval ω.width)
            (liveCapPolynomialGauge (livePhysicalLowerLetters ω.width)
              (OneTailActualCap.ofCut (rotate H) ω.width hcap).lowerInverse
              (OneTailActualCap.ofCut (rotate H) ω.width hcap).no_zero))
          (embeddedNegativeInverse r c V) ∧
        ∀ (hTop : (cellProfile (rotate H)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
          (hjb : j * ω.period.toNat + (ω.width + 1) ≤ N + 1),
          (∀ x, x ∈ Set.range r ↔
            strideWindow hjb x ∈ Set.range (wholeProperRows (cellProfile (rotate H)).2 hTop)) ∧
          (∀ x, x ∈ Set.range c ↔
            strideWindow hjb x ∈ Set.range (wholeProperCols (cellProfile (rotate H)).2 hTop)) ∧
          (∀ i, j * ω.period.toNat + (r i).val =
            (wholeProperRows (cellProfile (rotate H)).2 hTop i.val).val) ∧
          (∀ i, j * ω.period.toNat + (c i).val =
            (wholeProperCols (cellProfile (rotate H)).2 hTop i.val).val) := by
  have hF := hω.1.isConnectedSkew_compose hD
  obtain ⟨hspan, cf, cfr⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  have hw : 0 < ω.width := by
    have := hω.width_pos
    have h : (0 : ℤ) < (ω.width : ℤ) := by change 0 < ω.widthZ; omega
    exact_mod_cast h
  have hwp : ω.width < ω.period.toNat := by
    have h := hω.width_lt_period
    have h2 := hω.1.period_toNat_cast
    have : (ω.width : ℤ) < (ω.period.toNat : ℤ) := by rw [h2]; exact h
    exact_mod_cast this
  obtain ⟨-, cHr⟩ := ordinary_ribbon_mate_grid_cuts hF hH hWhole hspan hwp cf cfr
  exact matchingWindowCore (H := rotate H) hw hwp (isConnectedSkew_rotate hH)
    (span_rotate.trans hNH) hN cHr hcap α hj hjM hlive Q Z F hQ hpair hZ S hS hF'

end SkewRestorationBash
