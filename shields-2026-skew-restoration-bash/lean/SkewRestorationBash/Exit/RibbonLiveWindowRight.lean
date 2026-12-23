/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonLiveWindowRegular4
import SkewRestorationBash.Exit.RibbonLiveWindowMatching
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWindowWords
import SkewRestorationBash.Exit.RibbonOrdinaryAsymBetaRealize

/-!
# The first factor of a window residue

If a window head has cleared residue the coframe tensor of two series, divided by its cap gauge,
then the first series agrees through degree `w` with the coframe of the realized head of the
window flags, and the realized head carries the closed words of the window.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction MarkedInner

local notation "Kphys" => PhysicalCoframeField

set_option maxHeartbeats 800000 in
-- The comparison runs through the exported window data.
/-- **The first factor of a window residue**, for a read diagram with its grid cuts. -/
theorem windowRightRealizedCore {ω : MarkedInner} {M N : ℕ} {H : Diagram}
    (hw : 0 < ω.width) (hwp : ω.width < ω.period.toNat) (hH : IsConnectedSkew H)
    (hNH : span H = N + 1) (hN : N + 1 = M * ω.period.toNat + ω.width)
    (cH : OrdinaryRibbonGridCuts H M ω.period.toNat ω.width)
    (hcap : HasPhysicalSquareCutBefore H (ω.width + 1))
    (α : markedCapLowerField ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < M)
    (hlive : oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
      (Fin.last ω.width) ≠ 0)
    (Q : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) PhysicalCoframeField)
    (hQ : Q.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j)
    (right left : PowerSeries (markedCapLowerField ω.width))
    (hright : PowerSeries.constantCoeff right = 1)
    (hleft : PowerSeries.constantCoeff (left * (liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcap).lowerInverse (OneTailActualCap.ofCut H ω.width hcap).no_zero : PowerSeries (markedCapLowerField ω.width))) = 1)
    (hcl : HasClearedLiveMatrix (markedCapRawEval ω.width) α Q
      (-coframeTensor ω.width ((↑(liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcap).lowerInverse (OneTailActualCap.ofCut H ω.width hcap).no_zero)⁻¹ : PowerSeries (markedCapLowerField ω.width)) * right)
        (left * (liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcap).lowerInverse (OneTailActualCap.ofCut H ω.width hcap).no_zero : PowerSeries (markedCapLowerField ω.width))))) :
    ∃ (V : Diagram) (Rs q : PowerSeries (markedCapLowerField ω.width)),
      IsConnectedSkew V ∧ span V = ω.width ∧
      (∀ i : Fin (ω.width + 1), algebraMap (markedCapLowerField ω.width) PhysicalCoframeField
        (PowerSeries.coeff i.val Rs) = (cellPhysicalCoframe V).coeff i.val) ∧
      PowerSeries.constantCoeff q = 1 ∧
      PowerSeries.trunc (ω.width + 1) right = PowerSeries.trunc (ω.width + 1) Rs ∧
      (∀ k : ℕ, k ≤ ω.width →
        Xw H ((j * ω.period.toNat + k : ℕ) : ℤ) = Xw V k ∧
        Yw H ((j * ω.period.toNat + k : ℕ) : ℤ) = Yw V k) := by
  have hG0 := liveCapGaugeResidue_const (OneTailActualCap.ofCut H ω.width hcap) α
  set G : (PowerSeries (markedCapLowerField ω.width))ˣ :=
    liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcap).lowerInverse
      (OneTailActualCap.ofCut H ω.width hcap).no_zero with hG
  set Gi : PowerSeries (markedCapLowerField ω.width) :=
    (↑G⁻¹ : PowerSeries (markedCapLowerField ω.width)) with hGi
  set Gp : PowerSeries (markedCapLowerField ω.width) :=
    (G : PowerSeries (markedCapLowerField ω.width)) with hGp
  have hGG : Gp * Gi = 1 := Units.mul_inv G
  have hGi0 : PowerSeries.constantCoeff Gi = 1 := by
    have h := congrArg PowerSeries.constantCoeff (Units.inv_mul G)
    rw [map_mul, hG0, mul_one, map_one] at h
    exact h
  have hu : PowerSeries.constantCoeff (Gi * right) = 1 := by rw [map_mul, hGi0, hright, one_mul]
  have hRne : -coframeTensor ω.width (Gi * right) (left * Gp) ≠ 0 := by
    intro h0
    have h1 := congrFun (congrFun h0 0) (Fin.last ω.width)
    simp [coframeTensor, Matrix.vecMulVec_apply, coframeColumn, coframeRow, Fin.rev_last,
      hu, hleft] at h1
  have hcv := corner_value_of_residue_ne_zero hw hwp hH hNH hN cH hcap α hj hjM hlive Q hQ _ hRne hcl
  obtain ⟨m, U, Qw, Rs, q, hQw, hcoef, hq0, hcl2, s, r, c, V, top, bot, σ, hm, hAV, hVA, hbot,
      htop, hVc, hσt, hσb, hUcon, hUr, hUc, hband, hflags, -⟩ :=
    liveWindowClearedRegular4 hw hwp hH hNH hN cH hcap α hj hjM hcv
  have hQQ : Qw = Q := Matrix.map_injective positiveRawEmbedding.injective (hQw.trans hQ.symm)
  rw [hQQ] at hcl2
  have hten := cleared_live_matrix_unique (markedCapRawEval ω.width)
    (marked_cap_raw_eval_injective hw) α hcl2 hcl
  have hten' : coframeTensor ω.width (Gi * Rs) q = coframeTensor ω.width (Gi * right)
      (left * Gp) := neg_injective hten
  have hRs0 : PowerSeries.constantCoeff Rs = 1 := by
    apply (algebraMap (markedCapLowerField ω.width) PhysicalCoframeField).injective
    simpa only [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      physicalCoframe_coeff_zero, map_one] using hcoef 0
  have hu' : PowerSeries.constantCoeff (Gi * Rs) = 1 := by rw [map_mul, hGi0, hRs0, one_mul]
  obtain ⟨h1, -⟩ := trunc_factors_of_normalized_coframe_tensor_eq ω.width hu' hq0 hu hleft hten'
  have htr : PowerSeries.trunc (ω.width + 1) right = PowerSeries.trunc (ω.width + 1) Rs := by
    have hh : PowerSeries.trunc (ω.width + 1) (Gp * (Gi * right)) =
        PowerSeries.trunc (ω.width + 1) (Gp * (Gi * Rs)) := by
      rw [← PowerSeries.trunc_mul_trunc Gp (Gi * right), ← h1, PowerSeries.trunc_mul_trunc]
    rw [← mul_assoc, hGG, one_mul, ← mul_assoc, hGG, one_mul] at hh
    exact hh
  have hp0 : 0 < ω.period.toNat := by omega
  have hTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (SkewRibbonPeriod.span_eq_xi_zero hH).symm.trans (by exact_mod_cast hNH)
  have hjb : j * ω.period.toNat + (ω.width + 1) ≤ N + 1 := by
    have := Nat.mul_le_mul_right ω.period.toNat (Nat.succ_le_of_lt hjM)
    rw [Nat.succ_mul] at this; omega
  obtain ⟨hrows, hcols, -, -⟩ := hflags hTop hjb
  have hspanU : SkewCoframeRigidity.Coframe.span U = ω.width := by
    unfold SkewCoframeRigidity.Coframe.span SkewCofactorIndependence.BetaDiagram.largestLabel
    have hlast : U.col (Fin.last m) = 0 := by
      rw [hUc]
      have : (Fin.rev (Fin.last m) : Fin (m + 1)) = 0 := by simp
      rw [this, hσb, hbot]; rfl
    rw [hUr, hlast]
    have : (Fin.rev (0 : Fin (m + 1)) : Fin (m + 1)) = Fin.last m := by simp
    rw [this, hσt, htop]
    simp
  refine ⟨betaRealize U hUcon, Rs, q, betaRealize_connected U hUcon,
    betaRealize_span_eq U hUcon hspanU, ?_, hq0, htr, ?_⟩
  · intro i
    rw [betaRealize_coframe]
    exact hcoef i
  · exact window_words_eq_realized H hH hTop (t := j * ω.period.toNat) (Nat.mul_pos hj hp0)
      hjb U hUcon σ r c bot hσb hbot (hσt ▸ htop) hUr hUc hrows hcols

/-- **The first factor of a window residue**, forward reading of the mate or the source. -/
theorem window_right_realized {ω : MarkedInner} {D H : Diagram} {N : ℕ}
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
    (right left : PowerSeries (markedCapLowerField ω.width))
    (hright : PowerSeries.constantCoeff right = 1)
    (hleft : PowerSeries.constantCoeff (left * (liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcap).lowerInverse (OneTailActualCap.ofCut H ω.width hcap).no_zero : PowerSeries (markedCapLowerField ω.width))) = 1)
    (hcl : HasClearedLiveMatrix (markedCapRawEval ω.width) α Q
      (-coframeTensor ω.width ((↑(liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcap).lowerInverse (OneTailActualCap.ofCut H ω.width hcap).no_zero)⁻¹ : PowerSeries (markedCapLowerField ω.width)) * right)
        (left * (liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcap).lowerInverse (OneTailActualCap.ofCut H ω.width hcap).no_zero : PowerSeries (markedCapLowerField ω.width))))) :
    ∃ (V : Diagram) (Rs q : PowerSeries (markedCapLowerField ω.width)),
      IsConnectedSkew V ∧ span V = ω.width ∧
      (∀ i : Fin (ω.width + 1), algebraMap (markedCapLowerField ω.width) PhysicalCoframeField
        (PowerSeries.coeff i.val Rs) = (cellPhysicalCoframe V).coeff i.val) ∧
      PowerSeries.constantCoeff q = 1 ∧
      PowerSeries.trunc (ω.width + 1) right = PowerSeries.trunc (ω.width + 1) Rs ∧
      (∀ k : ℕ, k ≤ ω.width →
        Xw H ((j * ω.period.toNat + k : ℕ) : ℤ) = Xw V k ∧
        Yw H ((j * ω.period.toNat + k : ℕ) : ℤ) = Yw V k) := by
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
  exact windowRightRealizedCore hw hwp hH hNH hN cH hcap α hj hjM hlive Q hQ right left hright hleft hcl

/-- The turned reading. -/
theorem window_right_realized_turned {ω : MarkedInner} {D H : Diagram} {N : ℕ}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hNH : span H = N + 1) (hN : N + 1 = span D * ω.period.toNat + ω.width)
    (α : markedCapLowerField ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span D)
    (hcap : HasPhysicalSquareCutBefore (rotate H) (ω.width + 1))
    (hlive : oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j 0
      (Fin.last ω.width) ≠ 0)
    (Q : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) PhysicalCoframeField)
    (hQ : Q.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH true) ω.period.toNat ω.width j)
    (right left : PowerSeries (markedCapLowerField ω.width))
    (hright : PowerSeries.constantCoeff right = 1)
    (hleft : PowerSeries.constantCoeff (left * (liveCapGaugeResidue α (OneTailActualCap.ofCut (rotate H) ω.width hcap).lowerInverse (OneTailActualCap.ofCut (rotate H) ω.width hcap).no_zero : PowerSeries (markedCapLowerField ω.width))) = 1)
    (hcl : HasClearedLiveMatrix (markedCapRawEval ω.width) α Q
      (-coframeTensor ω.width ((↑(liveCapGaugeResidue α (OneTailActualCap.ofCut (rotate H) ω.width hcap).lowerInverse (OneTailActualCap.ofCut (rotate H) ω.width hcap).no_zero)⁻¹ : PowerSeries (markedCapLowerField ω.width)) * right)
        (left * (liveCapGaugeResidue α (OneTailActualCap.ofCut (rotate H) ω.width hcap).lowerInverse (OneTailActualCap.ofCut (rotate H) ω.width hcap).no_zero : PowerSeries (markedCapLowerField ω.width))))) :
    ∃ (V : Diagram) (Rs q : PowerSeries (markedCapLowerField ω.width)),
      IsConnectedSkew V ∧ span V = ω.width ∧
      (∀ i : Fin (ω.width + 1), algebraMap (markedCapLowerField ω.width) PhysicalCoframeField
        (PowerSeries.coeff i.val Rs) = (cellPhysicalCoframe V).coeff i.val) ∧
      PowerSeries.constantCoeff q = 1 ∧
      PowerSeries.trunc (ω.width + 1) right = PowerSeries.trunc (ω.width + 1) Rs ∧
      (∀ k : ℕ, k ≤ ω.width →
        Xw (rotate H) ((j * ω.period.toNat + k : ℕ) : ℤ) = Xw V k ∧
        Yw (rotate H) ((j * ω.period.toNat + k : ℕ) : ℤ) = Yw V k) := by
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
  exact windowRightRealizedCore (H := rotate H) hw hwp (isConnectedSkew_rotate hH)
    (span_rotate.trans hNH) hN cHr hcap α hj hjM hlive Q hQ right left hright hleft hcl

end SkewRestorationBash
