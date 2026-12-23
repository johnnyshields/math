-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/MixedUpperEndpointProof.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/MixedUpperEndpointProof.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/MixedUpperEndpointProof.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.MixedUpperEndpointOff
import SkewRibbonRecognition.Comparison.SplReturnedLow
import SkewRibbonRecognition.Comparison.SplHPG2

/-!
# The mixed upper endpoint from the principal star

Formalizes `ph:mixed-upper-sign`. The reverse Jacobi identity gives the
whole contraction at the mixed upper; the principal star supplies the
half-turn used to read the returned low cofactor.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing MvPolynomial Matrix

/-- On coequal profiles of the same span, Jacobi's identity recovers the whole
contraction from the raised current, including the width-zero Euler term. -/
theorem globalScalar_eq_of_raisedTrace_eq {n n' : ℕ} (P : Profile n) (P' : Profile n')
    (hS : P.xi 0 = P'.xi 0) (he : P.schur = P'.schur) (w : ℕ)
    (hT : raisedTrace P (P.xi 0 - w) = raisedTrace P' (P.xi 0 - w)) :
    globalScalar P (P.xi 0 - w) = globalScalar P' (P.xi 0 - w) := by
  obtain rfl : n = n' := by
    have := congrArg MvPolynomial.totalDegree he
    rw [totalDegree_schur, totalDegree_schur] at this
    omega
  have hc := cornerIdx_eq hS
  set Q := P.xi 0 - w with hQ
  have hthird : trace (adjugate (jtMatrix P 0) * (jtMatrix P Q).map (dh (cornerIdx P))) =
      trace (adjugate (jtMatrix P' 0) * (jtMatrix P' Q).map (dh (cornerIdx P'))) := by
    rcases Nat.eq_zero_or_pos w with rfl | hwp
    · have e1 : jtMatrix P Q = jtMatrix P (P.xi 0) := by rw [hQ]; simp
      have e2 : jtMatrix P' Q = jtMatrix P' (P'.xi 0) := by rw [hQ, hS]; simp
      rw [e1, e2, unit_cofactor_sum P, unit_cofactor_sum P', he, hc]
    · have e1 := jtMatrix_map_dh_raised P ⟨w, hwp⟩ Q hQ
      have e2 := jtMatrix_map_dh_raised P' ⟨w, hwp⟩ Q (by rw [hQ, hS]; rfl)
      rw [e1, e2, ← derivation_det_eq_trace, ← derivation_det_eq_trace, det_jtMatrix_zero,
        det_jtMatrix_zero, he]
  rw [jacobi_current_profile P Q, jacobi_current_profile P' Q, hthird, he, hc, hT]

/-- The reverse Jacobi implication on an actual landing, without a condition on the upper. -/
theorem globalScalar_eq_of_currentEq (L : LandingData) (hcur : CurrentEq L) :
    diagramGlobalScalar L.E L.Q = diagramGlobalScalar L.U L.Q := by
  have hE := L.legal.isConnectedSkew_compose L.connV
  have hU := L.legal.isConnectedSkew_compose L.connV'
  have hs := cellSchur_compose_eq L.legal L.connV L.connV' L.schur_eq
  rw [cellSchur_of_isConnectedSkew hE, cellSchur_of_isConnectedSkew hU] at hs
  have hspan : span L.E = span L.U := span_eq_of_cellSchur_eq hE hU
    (cellSchur_compose_eq L.legal L.connV L.connV' L.schur_eq)
  have hx : (span L.E : ℤ) = (cellProfile L.E).2.xi 0 := span_eq_xi_zero hE
  have hx' : (span L.U : ℤ) = (cellProfile L.U).2.xi 0 := span_eq_xi_zero hU
  have hS : (cellProfile L.E).2.xi 0 = (cellProfile L.U).2.xi 0 := by rw [← hx, ← hx', hspan]
  have hQ : L.Q = (cellProfile L.E).2.xi 0 - L.w := by
    change (span L.E : ℤ) - L.w = (cellProfile L.E).2.xi 0 - L.w
    rw [hx]
  unfold CurrentEq diagramRaisedTrace at hcur
  unfold diagramGlobalScalar
  rw [hQ] at hcur ⊢
  exact globalScalar_eq_of_raisedTrace_eq _ _ hS hs L.w hcur

end SkewRibbonRecognition.Comparison

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Endpoints

/-- At a mixed upper the compound comparison gives the current directly.  Read Jacobi's
identity in the reverse direction before applying the principal star in the finer field. -/
theorem mixedUpperEndpointOff_of_principalStar (hPS : PrincipalStar) : MixedUpperEndpointOff := by
  intro n F H χ ψ L hb hmf hW hca hph hδ hmix
  have hcur := currentEq_of_branch hb hmf
  have hwv : L.w < L.μ.width := by unfold LandingData.δ at hδ; omega
  have hHT : HalfTurnPair L := by
    rcases hPS L hW hca hwv (globalScalar_eq_of_currentEq L hcur) with ⟨u, hu⟩ | h
    · exact False.elim (L.ne u hu)
    · exact h
  obtain ⟨-, ⟨u, hE⟩, -, hw⟩ := hb.2.2.2.2.1
  let O : OriginalMark L := ⟨χ.ω.translate u, MarkedInner.isLegal_translate u hb.1.properF.2.2.2,
    by rw [MarkedInner.translate_E, hE], by rw [MarkedInner.width_translate, hw]⟩
  have hm : O.ω.case.IsMixed := by
    change (χ.ω.translate u).case.IsMixed; rw [MarkedInner.translate_case]; exact hmix
  apply false_of_mixed_upper L hW hph hδ O hm
  rcases Nat.eq_zero_or_pos L.w with hw0 | hw0
  · exact keyAdj_returned_zero hca hW hph hw0
  · have I := rowValueInputsMin_of_landing_halfTurn' hb hcur hca hW hph hwv hHT
    have hz := rowValueZero_of_inputs hca hW hph (I.toInputs hca hW hph hwv) hw0 hwv
    exact keyAdj_eq_of_rowValueZero hca hW hph hz (by exact_mod_cast hw0) (by exact_mod_cast hwv)

end SkewRibbonRecognition
