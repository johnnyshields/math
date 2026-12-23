/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.OrdinaryNoTailsNativePole
import SkewRestorationClock.OrdinaryBalancedProjection

/-!
# The original cap gauge and the intrinsic paired panel coframes

The whole creation solve agrees with the physical cut cap on the inclusive
width. Vacancy of its true input at that width makes both multiplier factors
lower-field objects. Equality of the two actual monics identifies their
connected Schur functions and then their inclusive intrinsic coframe products.
-/

open scoped Matrix BigOperators

namespace SkewRestorationClock

open SkewGluing SkewAreaInduction SkewRibbonPeriod.Response Polynomial
open SkewCoframeRigidity.Coframe (CohField properMatrixOf topVecOf coframeOf coframeVecOf colPos)
open SkewRibbonRecognition.Comparison (dh cornerIdx kappa_ne_zero schur_not_dvd_kappa)

/-- The original lower physical coefficient field maps to the derivative field
with the raw unit still fixed. -/
noncomputable def noTailLowerEmbedding (w : ℕ) : markedCapLowerField w →+* CohField :=
  positiveRawEmbedding.comp (algebraMap (markedCapLowerField w) PhysicalCoframeField)

private theorem no_tail_forward_eq_physical {r : ℕ} (P : Profile r) :
    profileForwardCoframe P = physicalCoframe (profileBetaDiagram P) := by
  let B := profileBetaDiagram P
  let R := wholeProperRowFlags P
  let C₀ := wholeProperColFlags P
  have ha : properMatrixOf physicalCoframeLetters B = srcMat R C₀ := by
    apply Matrix.ext
    intro i j
    change SkewCoframeRigidity.Coframe.letterOf physicalCoframeLetters
      (P.xi i.succ - P.zeta j.castSucc) = _
    exact letterOf_physical _
  have hb : topVecOf physicalCoframeLetters B = srcB R := by
    funext i
    change SkewCoframeRigidity.Coframe.letterOf physicalCoframeLetters
      (P.xi i.succ - P.zeta (Fin.last r)) = _
    rw [P.zeta_last, sub_zero]
    exact letterOf_physical _
  have hc (i : Fin r) : colPos B i = (C₀ i).toNat := by
    change (P.zeta i.castSucc - P.zeta (Fin.last r)).toNat = _
    rw [P.zeta_last, sub_zero]
    rfl
  change srcR R C₀ = coframeOf physicalCoframeLetters B
  rw [srcR, sub_eq_add_neg, ← Finset.sum_neg_distrib, coframeOf]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hneg : coframeVecOf physicalCoframeLetters B i = -(srcU R C₀ i) := by
    simp only [coframeVecOf, srcU, Pi.neg_apply, ha, hb]
  rw [hc, hneg, map_neg]
  exact (neg_mul (Polynomial.C (srcU R C₀ i)) (X ^ (C₀ i).toNat)).symm

/-- The intrinsic opposite coframe is that of the actual half-turn. -/
theorem no_tail_intrinsic_coframe_pair (U : Diagram) (hU : IsConnectedSkew U) :
    profileForwardCoframe (cellProfile U).2 = cellPhysicalCoframe U ∧
      profileReflectedCoframe (cellProfile U).2 = cellPhysicalCoframe (rotate U) := by
  have hr := congrArg (fun P : AnyProfile => profileForwardCoframe P.2) (cellProfile_rotate hU)
  exact ⟨no_tail_forward_eq_physical _, hr.symm.trans (no_tail_forward_eq_physical _)⟩

/-- A matching intrinsic monic identifies the Schur function of the two
connected panels, not the shapes of their flag lists. -/
theorem ordinary_no_tail_same_monic_schur {U V : Diagram}
    (hU : IsConnectedSkew U) (hV : IsConnectedSkew V)
    (he : noTailPanelMonic (cellProfile U).2 = noTailPanelMonic (cellProfile V).2) :
    cellSchur U = cellSchur V := by
  let P := (cellProfile U).2
  let Q := (cellProfile V).2
  let e := completeIntoCohField
  have hinj := ordinary_native_complete_eval_injective
  have hc : P.schur * dh (cornerIdx Q) Q.schur = Q.schur * dh (cornerIdx P) P.schur := by
    apply hinj
    simp only [map_mul]
    exact (div_eq_div_iff ((map_ne_zero_iff e hinj).mpr (kappa_ne_zero P))
      ((map_ne_zero_iff e hinj).mpr (kappa_ne_zero Q))).mp he
  have hdiv : P.schur ∣ Q.schur * dh (cornerIdx P) P.schur :=
    ⟨_, hc.symm⟩
  have hUV : P.schur ∣ Q.schur :=
    ((barekatIrreducibility _ P).prime.dvd_or_dvd hdiv).resolve_right (schur_not_dvd_kappa P)
  apply SkewRibbonRecognition.cellSchur_eq_of_associated' hU.1 hV.1
  rw [cellSchur_of_isConnectedSkew hU, cellSchur_of_isConnectedSkew hV]
  exact (barekatIrreducibility _ P).associated_of_dvd (barekatIrreducibility _ Q) hUV

/-- The same actual monic fixes the intrinsic product through the inclusive
width of the two connected panels; the endpoint coefficient uses the fixed
unit and is not inferred from positive columns alone. -/
theorem ordinary_no_tail_same_monic_inclusive {U V : Diagram} {w : ℕ}
    (hU : IsConnectedSkew U) (hV : IsConnectedSkew V) (hw : 0 < w)
    (hUw : span U = w) (hVw : span V = w)
    (he : noTailPanelMonic (cellProfile U).2 = noTailPanelMonic (cellProfile V).2) :
    ∀ k ≤ w, (cellPhysicalCoframe U * cellPhysicalCoframe (rotate U)).coeff k =
      (cellPhysicalCoframe V * cellPhysicalCoframe (rotate V)).coeff k := by
  have hs := ordinary_no_tail_same_monic_schur hU hV he
  rw [cellSchur_of_isConnectedSkew hU, cellSchur_of_isConnectedSkew hV] at hs
  have h1 : (w : ℤ) = (cellProfile U).2.xi 0 := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hU, hUw]
  have h2 : (w : ℤ) = (cellProfile V).2.xi 0 := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hV, hVw]
  have hu := no_tail_intrinsic_coframe_pair U hU
  have hv := no_tail_intrinsic_coframe_pair V hV
  simpa only [hu.1, hu.2, hv.1, hv.2] using
    profile_whole_product_inclusive (cellProfile U).2 (cellProfile V).2 hw h1 h2 hs

section Gauge

variable {n w : ℕ}

/-- The original whole's first column agrees with its actual inclusive cut
cap. The comparison keeps the coefficient at `w`. -/
theorem ordinary_no_tail_gauge_coeff_cut (D : NoTailRead n) (hw : w < n + 1)
    (hcut : HasPhysicalSquareCutBefore D.diagram (w + 1)) (k : ℕ) (hk : k ≤ w) :
    wholeCreationCoefficients (cellProfile D.diagram).2 D.top k =
      positiveRawEmbedding ((directedMarkedCap D.diagram w).coeff k) := by
  have h := whole_creation_coefficients_eq (cellProfile D.diagram).2 D.top
    (⟨k, hk.trans_lt hw⟩ : Fin (n + 1))
  have he := physical_coframe_coeff_eq_before_cut
    (profileBetaDiagram_connected (cellProfile D.diagram).2) hcut (show k < w + 1 by omega)
  change (physicalCoframe (profileBetaDiagram (cellProfile D.diagram).2)).coeff k =
    (directedMarkedCap D.diagram w).coeff k at he
  simpa only [no_tail_forward_eq_physical, Polynomial.coeff_map, he] using h

/-- The lower cap coefficient sequence, including its actual constant and
all inclusive coefficients. -/
noncomputable def noTailLowerGauge (D : Diagram) (w : ℕ) (α : markedCapLowerField w) :
    ℕ → markedCapLowerField w := fun k => (directedMarkedCapCenter D w α).coeff k

/-- At a vacant terminal cap seat the original multiplier is exactly a
lower-field unit on the full marked panel. Unit equality retains its inverse
as well as its forward factor. -/
theorem ordinary_no_tail_gauge_lower (D : NoTailRead n) (hw : w < n + 1)
    (hcut : HasPhysicalSquareCutBefore D.diagram (w + 1)) (hv : NoTailVacant D.diagram w)
    (α : markedCapLowerField w) :
    ∃ h₀ : noTailLowerGauge D.diagram w α 0 = 1,
      let P := (cellProfile D.diagram).2
      let g := wholeCreationCoefficients P D.top
      let hg : g 0 = 1 := embedded_creation_coefficient_zero (wholeProperRows P D.top)
        (wholeProperCols P D.top) (wholeProperInverse P) (whole_proper_cols_ne_zero P D.top)
      toeplitzGaugeUnit (w + 1) hg = Units.map
        (noTailLowerEmbedding w).mapMatrix.toMonoidHom (toeplitzGaugeUnit (w + 1) h₀) := by
  let P := (cellProfile D.diagram).2
  let g := wholeCreationCoefficients P D.top
  let c := noTailLowerGauge D.diagram w α
  have hg : g 0 = 1 := embedded_creation_coefficient_zero (wholeProperRows P D.top)
    (wholeProperCols P D.top) (wholeProperInverse P) (whole_proper_cols_ne_zero P D.top)
  have hc : directedMarkedCap D.diagram w = (directedMarkedCapCenter D.diagram w α).map
      (algebraMap (markedCapLowerField w) PhysicalCoframeField) := by
    have he := directed_marked_cap_affine D.diagram w α
    rw [ordinary_no_tail_vacant_cap_slope hv] at he
    have hconst : (markedCapRawEval w).comp Polynomial.C =
        algebraMap (markedCapLowerField w) PhysicalCoframeField := by
      ext x
      exact Polynomial.aeval_C (physicalCoframeLetters w) x
    simpa only [ordinaryRawCoframe, sub_zero, Polynomial.map_zero, mul_zero, add_zero,
      Polynomial.map_map, hconst] using he.symm
  have he (k : ℕ) (hk : k ≤ w) : g k = noTailLowerEmbedding w (c k) := by
    have h := ordinary_no_tail_gauge_coeff_cut D hw hcut k hk
    rw [hc, Polynomial.coeff_map] at h
    exact h
  have h₀ : c 0 = 1 := by
    apply (noTailLowerEmbedding w).injective
    rw [← he 0 (Nat.zero_le _), hg, map_one]
  refine ⟨h₀, ?_⟩
  apply Units.ext
  change Shields.toeplitzLower g (w + 1) =
    (noTailLowerEmbedding w).mapMatrix (Shields.toeplitzLower c (w + 1))
  apply Matrix.ext
  intro i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Shields.toeplitzLower_apply,
    Shields.toeplitzLower_apply]
  by_cases hij : j.val ≤ i.val
  · rw [ite_eq_left hij, ite_eq_left hij]
    exact he _ ((Nat.sub_le _ _).trans (Nat.lt_succ_iff.mp i.isLt))
  · rw [ite_eq_right hij, ite_eq_right hij, map_zero]

end Gauge

end SkewRestorationClock
