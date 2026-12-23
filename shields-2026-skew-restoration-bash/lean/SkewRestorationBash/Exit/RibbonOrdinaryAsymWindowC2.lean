/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonLiveWindowResidueReflected
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWindowWords
import SkewRestorationBash.Exit.RibbonOrdinaryAsymHeadMonic
import SkewRestorationBash.Exit.RibbonOrdinaryAsymHeadProduct
import SkewRestorationBash.Exit.RibbonOrdinaryAsymHeadGlue

/-!
# A live head at a pin with two live heads

The head of one reading at a pin where both readings are live has a window export from its own
nonzero cleared residue.  Its monic equals that of the mark by the two corner values, hence its
whole and its cap product through degree `w` are those of the mark, and `Rs * (q * gres⁻¹)` is the
source series.
-/

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction

-- TODO-COPIED from `liveCapGaugeResidue_const` (RibbonLiveWindowMatching.lean).
theorem liveCapPolynomialGauge_const' {w : ℕ} {D : Diagram} (A : OneTailActualCap D w) :
    PowerSeries.constantCoeff (liveCapPolynomialGauge (livePhysicalLowerLetters w)
      A.lowerInverse A.no_zero : PowerSeries (markedCapLowerField w)[X]) = 1 := by
  let gh := liveCapPolynomialGauge (livePhysicalLowerLetters w) A.lowerInverse A.no_zero
  have h := congrArg PowerSeries.constantCoeff gh.val_inv
  rw [map_mul] at h
  have h2 : PowerSeries.constantCoeff gh.inv = 1 := by
    change PowerSeries.constantCoeff (PowerSeries.invOfUnit _ 1) = 1
    simp [PowerSeries.constantCoeff_invOfUnit]
  rw [h2, mul_one] at h
  simpa using h

/-- A head with nonzero residue at a pin: its realization has the words of the window and the
monic of the mark, and `Rs * (q * gres⁻¹)` is the source series. -/
theorem window_head_c2 {ω : MarkedInner} {D H Wd : Diagram} {N : ℕ}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hNH : span H = N + 1) (hN : N + 1 = span D * ω.period.toNat + ω.width)
    (α : markedCapLowerField ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span D)
    (hcap : HasPhysicalSquareCutBefore H (ω.width + 1))
    (hlive : oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
      (Fin.last ω.width) ≠ 0)
    (Q : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) PhysicalCoframeField)
    (hQ : Q.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j)
    (R : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) (markedCapLowerField ω.width))
    (hR : R ≠ 0)
    (hcl : HasClearedLiveMatrix (markedCapRawEval ω.width) α Q R)
    (hWc : IsConnectedSkew Wd) (hWw : span Wd = ω.width)
    (hα : noTailTopEval ω.width (X - C α) = noTailPanelMonic (cellProfile Wd).2)
    (S₀ : PowerSeries (markedCapLowerField ω.width))
    (hS0 : ∀ i ≤ ω.width, algebraMap (markedCapLowerField ω.width) PhysicalCoframeField
      (PowerSeries.coeff i S₀) = (cellPhysicalCoframe Wd * cellPhysicalCoframe (rotate Wd)).coeff i) :
    ∃ (m : ℕ) (U : SkewCofactorIndependence.BetaDiagram (m + 1))
      (Rs q : PowerSeries (markedCapLowerField ω.width)) (hUc : U.Connected),
      SkewCoframeRigidity.Coframe.span U = ω.width ∧
      PowerSeries.constantCoeff q = 1 ∧
      PowerSeries.trunc (ω.width + 1) (Rs * (q * (↑(liveCapGaugeResidue α
        (OneTailActualCap.ofCut H ω.width hcap).lowerInverse
        (OneTailActualCap.ofCut H ω.width hcap).no_zero)⁻¹ :
          PowerSeries (markedCapLowerField ω.width)))) = PowerSeries.trunc (ω.width + 1) S₀ ∧
      HasClearedLiveMatrix (markedCapRawEval ω.width) α Q
        (-coframeTensor ω.width ((↑(liveCapGaugeResidue α
          (OneTailActualCap.ofCut H ω.width hcap).lowerInverse
          (OneTailActualCap.ofCut H ω.width hcap).no_zero)⁻¹ :
            PowerSeries (markedCapLowerField ω.width)) * Rs) q) ∧
      (∀ i : ℕ, i ≤ ω.width → algebraMap (markedCapLowerField ω.width) PhysicalCoframeField
        (PowerSeries.coeff i Rs) = (physicalCoframe U).coeff i) ∧
      (∀ i : ℕ, i ≤ ω.width → algebraMap (markedCapLowerField ω.width) PhysicalCoframeField
        (PowerSeries.coeff i (q * (↑(liveCapGaugeResidue α
          (OneTailActualCap.ofCut H ω.width hcap).lowerInverse
          (OneTailActualCap.ofCut H ω.width hcap).no_zero)⁻¹ :
            PowerSeries (markedCapLowerField ω.width)))) = (physicalCoframe U.rotation).coeff i) ∧
      (∀ k : ℕ, k ≤ ω.width →
        Xw H ((j * ω.period.toNat + k : ℕ) : ℤ) = Xw (betaRealize U hUc) k ∧
        Yw H ((j * ω.period.toNat + k : ℕ) : ℤ) = Yw (betaRealize U hUc) k) := by
  obtain ⟨m, U, Qw, Rs, q, hQw, hRs, hq0, hcl', hLr, s, r, c, V0, top, bot, σ, hcard, hAV, hVA,
    hcbot, hrtop, hVc, hσt, hσb, hUc, hUr, hUc', hbandQ, hflags⟩ :=
    liveWindowClearedMatrixOneTailOfResidueReflected hω hp hD hI hH hWhole hNH hN α hj hjM hcap
      hlive Q hQ R hR hcl
  have hQQ : Qw = Q := Matrix.map_injective positiveRawEmbedding.injective (hQw.trans hQ.symm)
  subst hQQ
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
  have hp0 : 0 < ω.period.toNat := by omega
  have hjb : j * ω.period.toNat + (ω.width + 1) ≤ N + 1 := by
    have := Nat.mul_le_mul_right ω.period.toNat (show j + 1 ≤ span D by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hspanH : ((span H : ℕ) : ℤ) = ((N + 1 : ℕ) : ℤ) := by rw [hNH]
  have hTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (SkewRibbonPeriod.span_eq_xi_zero hH).symm.trans hspanH
  obtain ⟨hrows, hcols, -, -⟩ := hflags hTop hjb
  have hlast : U.col (Fin.last m) = 0 := by
    rw [hUc']
    have : (Fin.rev (Fin.last m) : Fin (m + 1)) = 0 := by simp
    rw [this, hσb, hcbot]; rfl
  have hspanU : SkewCoframeRigidity.Coframe.span U = ω.width := by
    unfold SkewCoframeRigidity.Coframe.span SkewCofactorIndependence.BetaDiagram.largestLabel
    rw [hUr, hlast]
    have : (Fin.rev (0 : Fin (m + 1)) : Fin (m + 1)) = Fin.last m := by simp
    rw [this, hσt, hrtop]
    simp
  have hwords := window_words_eq_realized H hH hTop (t := j * ω.period.toNat)
    (Nat.mul_pos hj hp0) hjb U hUc σ r c bot hσb hcbot (hσt ▸ hrtop) hUr hUc' hrows hcols
  -- the corner of the band
  have hcorner : (oneTailOriginalRead H hH hNH false).Q
      (strideWindow hjb 0) (strideWindow hjb (Fin.last ω.width)) =
      -(noTailPanelMonic (cellProfile Wd).2)⁻¹ := by
    have hb : oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j =
        (oneTailOriginalRead H hH hNH false).Q.submatrix (strideWindow hjb)
          (strideWindow hjb) := dite_eq_left hjb
    have h1 := congrFun (congrFun hbandQ 0) (Fin.last ω.width)
    rw [normalized_live_corner _ _ (liveCapPolynomialGauge_const' _)] at h1
    have h2 := embed_apply_flags r c V0 bot top
    rw [hcbot, hrtop] at h2
    rw [hb] at hQ
    have h3 := congrFun (congrFun hQ 0) (Fin.last ω.width)
    simp only [Matrix.map_apply, Matrix.submatrix_apply] at h3
    have : positiveRawEmbedding (Qw 0 (Fin.last ω.width)) =
        (oneTailOriginalRead H hH hNH false).Q (strideWindow hjb 0)
          (strideWindow hjb (Fin.last ω.width)) := h3
    rw [← this]
    simp only [Matrix.map_apply] at h1
    rw [h1, h2, hVc, ← hα]
  have hV := betaRealize_connected U hUc
  have hspanV := betaRealize_span_eq U hUc hspanU
  have hd : (oneTailOriginalRead H hH hNH false).diagram = H := by simp [oneTailOriginalRead]
  have hmonic := monic_eq_of_corner (oneTailOriginalRead H hH hNH false) (by rw [hd]; exact hH)
    (Nat.mul_pos hj hp0) hjb (by rw [hd]; exact cH.1 j hj hjM.le)
    (by rw [hd]; exact cH.2 j hjM) hV hspanV
    (by rw [hd]; exact hwords) hcorner
  have hprod := product_eq_of_monic (betaRealize U hUc) Wd hV hWc (hspanV.trans hWw.symm) hspanV
    hmonic Rs (q * (↑(liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcap).lowerInverse
      (OneTailActualCap.ofCut H ω.width hcap).no_zero)⁻¹ : PowerSeries (markedCapLowerField ω.width)))
    S₀ (fun i hi => by rw [betaRealize_coframe]; exact hRs ⟨i, by omega⟩)
    (fun i hi => by rw [betaRealize_rotate_coframe]; exact hLr ⟨i, by omega⟩) hS0
  exact ⟨m, U, Rs, q, hUc, hspanU, hq0, by rw [mul_comm q] at hprod ⊢; exact hprod, hcl',
    fun i hi => hRs ⟨i, by omega⟩, fun i hi => hLr ⟨i, by omega⟩, hwords⟩

end SkewRestorationBash
