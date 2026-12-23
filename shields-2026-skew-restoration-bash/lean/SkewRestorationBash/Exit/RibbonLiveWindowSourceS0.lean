/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonLiveWindowSourceTensor
import SkewRestorationBash.Exit.RibbonLiveWindowResidueReflected
import SkewRestorationBash.Exit.RibbonLiveWindowRotationWords

/-!
# The product of the two source series at a live pin

At a live pin of the source, the product of the first series of the window residue and the series
`left` of the source tensor agrees through degree `w` with the product of the coframe of the mark
and the coframe of its half-turn.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction MarkedInner

local notation "Kphys" => PhysicalCoframeField

set_option maxHeartbeats 800000 in
-- The comparison runs through the exported window data.
/-- **The product of the two source series at an occupied pin**, for a read diagram with its
grid cuts. -/
theorem sourceS0Core {ω : MarkedInner} {M N : ℕ} {H W : Diagram}
    (hw : 0 < ω.width) (hwp : ω.width < ω.period.toNat) (hH : IsConnectedSkew H)
    (hNH : span H = N + 1) (hN : N + 1 = M * ω.period.toNat + ω.width)
    (cH : OrdinaryRibbonGridCuts H M ω.period.toNat ω.width)
    (hcap : HasPhysicalSquareCutBefore H (ω.width + 1))
    (α : markedCapLowerField ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < M)
    (Q : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) PhysicalCoframeField)
    (hQ : Q.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j)
    (hcorner : oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
      (Fin.last ω.width) = -(noTailTopEval ω.width (X - C α))⁻¹)
    (right left : PowerSeries (markedCapLowerField ω.width))
    (hleft : PowerSeries.constantCoeff (left *
      (liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcap).lowerInverse
        (OneTailActualCap.ofCut H ω.width hcap).no_zero : PowerSeries (markedCapLowerField ω.width)))
      = 1)
    (hcl : HasClearedLiveMatrix (markedCapRawEval ω.width) α Q
      (-coframeTensor ω.width ((↑(liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcap).lowerInverse
        (OneTailActualCap.ofCut H ω.width hcap).no_zero)⁻¹ : PowerSeries (markedCapLowerField ω.width))
          * right)
        (left * (liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcap).lowerInverse
          (OneTailActualCap.ofCut H ω.width hcap).no_zero : PowerSeries (markedCapLowerField ω.width)))))
    (hWc : IsConnectedSkew W) (hWw : span W = ω.width)
    (hwords : ∀ k : ℕ, k ≤ ω.width →
      Xw H ((j * ω.period.toNat + k : ℕ) : ℤ) = Xw W (k : ℤ) ∧
      Yw H ((j * ω.period.toNat + k : ℕ) : ℤ) = Yw W (k : ℤ))
    :
    ∀ i : ℕ, i ≤ ω.width → algebraMap (markedCapLowerField ω.width) PhysicalCoframeField
      (PowerSeries.coeff i (right * left)) =
      (cellPhysicalCoframe W * cellPhysicalCoframe (rotate W)).coeff i := by
  have hinj : Function.Injective (noTailTopEval ω.width) :=
    positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw)
  have hχ : noTailTopEval ω.width (X - C α) ≠ 0 := fun h0 =>
    Polynomial.X_sub_C_ne_zero α (hinj (by rw [h0, map_zero]))
  have hlive : oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
      (Fin.last ω.width) ≠ 0 := by
    rw [hcorner]; exact neg_ne_zero.mpr (inv_ne_zero hχ)
  have hG0 := liveCapGaugeResidue_const (OneTailActualCap.ofCut H ω.width hcap) α
  set G : (PowerSeries (markedCapLowerField ω.width))ˣ :=
    liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcap).lowerInverse
      (OneTailActualCap.ofCut H ω.width hcap).no_zero with hG
  have hGi0 : PowerSeries.constantCoeff (↑G⁻¹ : PowerSeries (markedCapLowerField ω.width)) = 1 := by
    have h := congrArg PowerSeries.constantCoeff (Units.inv_mul G)
    rw [map_mul, hG0, mul_one, map_one] at h
    exact h
  have hcorner' := cleared_corner_neg_one hw hcl (by rw [hQ]; exact hcorner)
  have hright : PowerSeries.constantCoeff right = 1 := by
    have h := hcorner'
    simp only [Matrix.neg_apply, coframeTensor, Matrix.vecMulVec_apply, coframeColumn, coframeRow,
      Fin.rev_last, Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hGi0,
      one_mul] at h
    have h2 : PowerSeries.constantCoeff right * PowerSeries.constantCoeff
        (left * (G : PowerSeries (markedCapLowerField ω.width))) = 1 := by
      rw [map_mul]; linear_combination -h
    rw [map_mul] at h2 hleft
    rw [hleft, mul_one] at h2
    exact h2
  have hu : PowerSeries.constantCoeff ((↑G⁻¹ : PowerSeries (markedCapLowerField ω.width)) * right) = 1 := by
    rw [map_mul, hGi0, hright, one_mul]
  have hRne : -coframeTensor ω.width ((↑G⁻¹ : PowerSeries (markedCapLowerField ω.width)) * right)
      (left * (G : PowerSeries (markedCapLowerField ω.width))) ≠ 0 := by
    intro h0
    have h1 := congrFun (congrFun h0 0) (Fin.last ω.width)
    simp [coframeTensor, Matrix.vecMulVec_apply, coframeColumn, coframeRow, Fin.rev_last,
      hu, hleft] at h1
  obtain ⟨m, U, Qw, Rs, q, hQw, hcoef, hq0, hcl2, hrefl, s, r, c, V, top, bot, σ, hm, hAV, hVA,
      hbot, htop, hVc, hσt, hσb, hUcon, hUr, hUc, hband, hflags⟩ :=
    windowReflectedOfResidueCore hw hwp hH hNH hN cH hcap α hj hjM hlive Q hQ _ hRne hcl
  have hQQ : Qw = Q := Matrix.map_injective positiveRawEmbedding.injective (hQw.trans hQ.symm)
  rw [hQQ] at hcl2
  have hten := cleared_live_matrix_unique (markedCapRawEval ω.width)
    (marked_cap_raw_eval_injective hw) α hcl2 hcl
  set Gi : PowerSeries (markedCapLowerField ω.width) :=
    (↑G⁻¹ : PowerSeries (markedCapLowerField ω.width)) with hGi
  set Gp : PowerSeries (markedCapLowerField ω.width) :=
    (G : PowerSeries (markedCapLowerField ω.width)) with hGp
  have hGG : Gp * Gi = 1 := Units.mul_inv G
  have hten' : coframeTensor ω.width (Gi * Rs) q = coframeTensor ω.width (Gi * right)
      (left * Gp) := neg_injective hten
  have hRs0 : PowerSeries.constantCoeff Rs = 1 := by
    apply (algebraMap (markedCapLowerField ω.width) PhysicalCoframeField).injective
    simpa only [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      physicalCoframe_coeff_zero, map_one] using hcoef 0
  have hu' : PowerSeries.constantCoeff (Gi * Rs) = 1 := by rw [map_mul, hGi0, hRs0, one_mul]
  obtain ⟨h1, h2⟩ := trunc_factors_of_normalized_coframe_tensor_eq ω.width hu' hq0 hu hleft hten'
  have htr : PowerSeries.trunc (ω.width + 1) right = PowerSeries.trunc (ω.width + 1) Rs := by
    have hh : PowerSeries.trunc (ω.width + 1) (Gp * (Gi * right)) =
        PowerSeries.trunc (ω.width + 1) (Gp * (Gi * Rs)) := by
      rw [← PowerSeries.trunc_mul_trunc Gp (Gi * right), ← h1, PowerSeries.trunc_mul_trunc]
    rw [← mul_assoc, hGG, one_mul, ← mul_assoc, hGG, one_mul] at hh
    exact hh
  have htl : PowerSeries.trunc (ω.width + 1) left = PowerSeries.trunc (ω.width + 1) (q * Gi) := by
    have hh : PowerSeries.trunc (ω.width + 1) (Gi * (left * Gp)) =
        PowerSeries.trunc (ω.width + 1) (Gi * q) := by
      rw [← PowerSeries.trunc_mul_trunc Gi (left * Gp), ← h2, PowerSeries.trunc_mul_trunc]
    have e1 : Gi * (left * Gp) = left := by
      calc Gi * (left * Gp) = left * (Gp * Gi) := by ring
        _ = left := by rw [hGG, mul_one]
    rw [e1, mul_comm Gi q] at hh
    exact hh
  -- the realized head of the window has the words of the mark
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
  have hwordsV := window_words_eq_realized H hH hTop (t := j * ω.period.toNat)
    (Nat.mul_pos hj hp0) hjb U hUcon σ r c bot hσb hbot (hσt ▸ htop) hUr hUc hrows hcols
  have hwordsVW : ∀ k : ℕ, k ≤ ω.width →
      Xw (betaRealize U hUcon) (k : ℤ) = Xw W (k : ℤ) ∧
      Yw (betaRealize U hUcon) (k : ℤ) = Yw W (k : ℤ) := fun k hk => by
    obtain ⟨h1, h2⟩ := hwordsV k hk
    obtain ⟨h3, h4⟩ := hwords k hk
    exact ⟨h1.symm.trans h3, h2.symm.trans h4⟩
  have hRW := physicalCoframe_eq_of_words U hUcon W hWc hspanU hWw hwordsVW
  have hLW := physicalCoframe_rotation_eq_of_words U hUcon W hWc hspanU hWw hwordsVW
  have hRcoef : ∀ a : ℕ, a ≤ ω.width → algebraMap (markedCapLowerField ω.width)
      PhysicalCoframeField (PowerSeries.coeff a right) = (cellPhysicalCoframe W).coeff a := by
    intro a ha
    have h := congrArg (fun p : Polynomial (markedCapLowerField ω.width) => p.coeff a) htr
    simp only [PowerSeries.coeff_trunc, if_pos (Nat.lt_succ_of_le ha)] at h
    rw [h, ← hRW]
    exact hcoef ⟨a, Nat.lt_succ_of_le ha⟩
  have hLcoef : ∀ b : ℕ, b ≤ ω.width → algebraMap (markedCapLowerField ω.width)
      PhysicalCoframeField (PowerSeries.coeff b left) =
      (cellPhysicalCoframe (rotate W)).coeff b := by
    intro b hb
    have h := congrArg (fun p : Polynomial (markedCapLowerField ω.width) => p.coeff b) htl
    simp only [PowerSeries.coeff_trunc, if_pos (Nat.lt_succ_of_le hb)] at h
    rw [h, ← hLW]
    exact hrefl ⟨b, Nat.lt_succ_of_le hb⟩
  intro i hi
  rw [PowerSeries.coeff_mul, map_sum, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [map_mul, hRcoef x.1 (by omega), hLcoef x.2 (by omega)]


/-- **The product of the two source series**, forward reading. -/
theorem source_S0_of_single_tensor {ω : MarkedInner} {D W : Diagram} {N j : ℕ}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅)
    (hNF : span (ω.compose D) = N + 1) (hN : N + 1 = span D * ω.period.toNat + ω.width)
    {α : markedCapLowerField ω.width}
    {g : Bool → (PowerSeries (markedCapLowerField ω.width))ˣ}
    {hJ : j * ω.period.toNat + (ω.width + 1) ≤ N + 1}
    (S : OneTailSingleTensor α g
      (oneTailOriginalRead (ω.compose D) (hω.1.isConnectedSkew_compose hD) hNF)
      ω.period.toNat j hJ false)
    (hj : 0 < j) (hjM : j < span D)
    (hcap : HasPhysicalSquareCutBefore (ω.compose D) (ω.width + 1))
    (hg : g false = liveCapGaugeResidue α (OneTailActualCap.ofCut (ω.compose D) ω.width hcap).lowerInverse
      (OneTailActualCap.ofCut (ω.compose D) ω.width hcap).no_zero)
    (hWc : IsConnectedSkew W) (hWw : span W = ω.width)
    (hwords : ∀ k : ℕ, k ≤ ω.width →
      Xw (ω.compose D) ((j * ω.period.toNat + k : ℕ) : ℤ) = Xw W (k : ℤ) ∧
      Yw (ω.compose D) ((j * ω.period.toNat + k : ℕ) : ℤ) = Yw W (k : ℤ)) :
    ∀ i : ℕ, i ≤ ω.width → algebraMap (markedCapLowerField ω.width) PhysicalCoframeField
      (PowerSeries.coeff i (S.right * S.left)) =
      (cellPhysicalCoframe W * cellPhysicalCoframe (rotate W)).coeff i := by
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
  have hl := S.live
  have hi := S.input_one
  rw [hg] at hl hi
  exact sourceS0Core (H := ω.compose D) (W := W) hw hwp hF (hNF) hN cf hcap α hj hjM (S.head false)
    (S.maps_to_original false) S.corners.1 S.right S.left hi hl hWc hWw hwords

/-- The product of the two source series, turned reading. -/
theorem source_S0_of_single_tensor_turned {ω : MarkedInner} {D W : Diagram} {N j : ℕ}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅)
    (hNF : span (ω.compose D) = N + 1) (hN : N + 1 = span D * ω.period.toNat + ω.width)
    {α : markedCapLowerField ω.width}
    {g : Bool → (PowerSeries (markedCapLowerField ω.width))ˣ}
    {hJ : j * ω.period.toNat + (ω.width + 1) ≤ N + 1}
    (S : OneTailSingleTensor α g
      (oneTailOriginalRead (ω.compose D) (hω.1.isConnectedSkew_compose hD) hNF)
      ω.period.toNat j hJ true)
    (hj : 0 < j) (hjM : j < span D)
    (hcap : HasPhysicalSquareCutBefore (rotate (ω.compose D)) (ω.width + 1))
    (hg : g true = liveCapGaugeResidue α (OneTailActualCap.ofCut (rotate (ω.compose D)) ω.width hcap).lowerInverse
      (OneTailActualCap.ofCut (rotate (ω.compose D)) ω.width hcap).no_zero)
    (hWc : IsConnectedSkew W) (hWw : span W = ω.width)
    (hwords : ∀ k : ℕ, k ≤ ω.width →
      Xw (rotate (ω.compose D)) ((j * ω.period.toNat + k : ℕ) : ℤ) = Xw W (k : ℤ) ∧
      Yw (rotate (ω.compose D)) ((j * ω.period.toNat + k : ℕ) : ℤ) = Yw W (k : ℤ)) :
    ∀ i : ℕ, i ≤ ω.width → algebraMap (markedCapLowerField ω.width) PhysicalCoframeField
      (PowerSeries.coeff i (S.right * S.left)) =
      (cellPhysicalCoframe W * cellPhysicalCoframe (rotate W)).coeff i := by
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
  have hl := S.live
  have hi := S.input_one
  rw [hg] at hl hi
  exact sourceS0Core (H := rotate (ω.compose D)) (W := W) hw hwp (isConnectedSkew_rotate hF) (span_rotate.trans hNF) hN cfr hcap α hj hjM (S.head true)
    (S.maps_to_original true) S.corners.1 S.right S.left hi hl hWc hWw hwords

end SkewRestorationBash
