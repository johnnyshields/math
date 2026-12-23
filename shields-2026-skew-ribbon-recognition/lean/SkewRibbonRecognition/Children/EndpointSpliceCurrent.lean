/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Children.MixedUpperEndpointProof
import SkewRibbonRecognition.Completion.PrincipalStar

/-!
# Endpoint splices from the whole current

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`.

The scalar and the two cap-splice conclusions of `ph:endpoint-splice` at a finite landing.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison Endpoints SkewCoframeRigidity.Coframe

private theorem endpoint_halfTurn_of_current {L : LandingData} (hcur : CurrentEq L)
    (hW : L.μ.W.Nonempty) (hca : L.μ.case = .a) (hwv : L.w < L.μ.width) : HalfTurnPair L := by
  rcases principalStar_proved L hW hca hwv (globalScalar_eq_of_currentEq L hcur) with
    ⟨u, hu⟩ | h
  · exact (L.ne u hu).elim
  · exact h

/-- `ph:endpoint-splice` with the whole current of the actual landing, without an off-fiber premise. -/
theorem endpointSplice_statement_of_current {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    {L : LandingData} (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L) :
    EndpointSpliceStatement L n := by
  intro hy
  have hca := endpoint_case_a L hy
  have hW := endpoint_nonempty L hy
  have hHT := endpoint_halfTurn_of_current hcur hW hca hy.w_lt
  have hI := (rowValueInputsMin_of_landing_halfTurn' hb hcur hca hW hy.contacts hy.w_lt hHT).toInputs
    hca hW hy.contacts hy.w_lt
  have hparts := endpointParts_of_inputs (n := n) (F := F) (H := H) (χ := χ) (ψ := ψ)
    hy hcur (fun _ => hI) (landingHNonzero_of_halfTurn hHT _)
  have hspan := span_eq_xi_zero L.legal.1.1
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hper := L.legal.period_pos
  have hN := (period_span L.legal).2
  have hwv := hy.w_lt
  have hd : ((L.δ.toNat : ℕ) : ℤ) = L.δ := Int.toNat_of_nonneg (by omega)
  have hdv : L.δ.toNat ≤ L.μ.width := by omega
  have hskew := skewZero_of_parts _ _ _ (span L.μ.E) L.μ.width L.δ.toNat hdv
    (by omega) (fun j hj => coframeOf_coeff_eq_zero (cellProfile L.μ.E).2 j (by omega))
    hparts.S hparts.L1 hparts.Lv hparts.L2
  have htail := tail_of_skew_zero _ _ _ _ _ hskew
  have hCG : (leftCoframe fracLetters (cellProfile L.μ.W).2).coeff L.δ.toNat =
      (rightCoframe fracLetters (cellProfile L.μ.W).2).coeff L.δ.toNat := by
    rcases Nat.eq_zero_or_pos L.w with h0 | h0
    · rw [show L.δ.toNat = L.μ.width by omega]
      exact hCG_of_w_zero L.legal hca hy.contacts hW
    · refine hCG_of_cofactor_eq L.legal hca hy.contacts hW (by omega) ?_
      have he := markCofactor_eq_of_rowValueZero hca hW hy.contacts
        (rowValueZero_of_inputs hca hW hy.contacts hI h0 hwv)
        (by exact_mod_cast h0) (by exact_mod_cast hwv)
      rw [show (L.μ.width : ℤ) - (L.δ.toNat : ℤ) = L.w by omega, hd]
      exact he
  have hs := endpoint_scalar_exact L.legal hca hy.contacts hW hdv hCG htail
  rw [← show ((span L.μ.E : ℤ) + L.δ).toNat = span L.μ.E + L.δ.toNat by omega] at hs
  exact endpointSplice_statement L n hb.2.2.2.2.2 hs hy

end SkewRibbonRecognition
