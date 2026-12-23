-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/MixedUpperEndpointOff.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/MixedUpperEndpointOff.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/MixedUpperEndpointOff.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.RecognitionCurLO
import SkewRibbonRecognition.Children.TerminalSignedOff
import SkewRibbonRecognition.Children.SplRecognitionMatchedStar

/-!
# The mixed upper endpoint off the main fiber

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-upper-sign`.  `MixedUpperEndpoint`
is asked at every branch context; every use in the final assembly has `¬ MainFiber H χ` in hand, so
`MixedUpperEndpointOff` carries that premise.

* `MixedUpperEndpointOff`, `mixedUpperEndpointOff_of_all`.
* `endpointSpliceScalarOff_of_star_off`, `terminalEndpointOff_of_off`,
  `terminalSignedOff_of_inputs_off`: the guarded endpoint layers from it.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied SkewRibbonRecognition.Comparison SkewRibbonPeriod Endpoints

/-- `MixedUpperEndpoint` off the main fiber. -/
def MixedUpperEndpointOff : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
    BranchCtx n F H χ ψ L → ¬ MainFiber H χ → L.μ.W.Nonempty → L.μ.case = .a →
    L.μ.IsPhases (L.μ.width : ℤ) 0 → 0 < L.δ → χ.ω.case.IsMixed → False

theorem mixedUpperEndpointOff_of_all (h : MixedUpperEndpoint) : MixedUpperEndpointOff :=
  fun n F H χ ψ L hb _ => h n F H χ ψ L hb

theorem endpointSpliceScalarOff_of_star_off (hPS : PrincipalStar) (hM : MixedUpperEndpointOff) :
    EndpointSpliceScalarOff := by
  have hup : ∀ {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData},
      BranchCtx n F H χ ψ L → ¬ MainFiber H χ → EndpointHyp L →
        χ.ω.W = ∅ ∨ (χ.ω.W.Nonempty ∧ ¬ χ.ω.case.IsMixed) :=
    fun {n F H χ ψ L} hb hmf hy => upper_ordinary_of_unmixed fun hmix =>
      hM n F H χ ψ L hb hmf (endpoint_nonempty L hy) (endpoint_case_a L hy) hy.contacts
        (by have : L.δ = (L.μ.width : ℤ) - L.w := rfl; have := hy.w_lt; omega) hmix
  have hcur : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
      ¬ MainFiber H χ → EndpointHyp L → CurrentEq L :=
    fun n F H χ ψ L hb hmf hy =>
      currentEq_of_globalScalar_eq L (globalScalar_of_branch hb hmf (hup hb hmf hy))
  have hht : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
      ¬ MainFiber H χ → EndpointHyp L → HalfTurnPair L :=
    fun n F H χ ψ L hb hmf hy => halfTurnPair_of_branch_star hPS hb hy hmf (hup hb hmf hy)
  exact endpointSpliceScalarOff_of_chain
    (fun n F H χ ψ L hb hmf hy hw =>
      (rowValueInputsMin_of_landing_halfTurn' hb (hcur n F H χ ψ L hb hmf hy)
        (endpoint_case_a L hy) (endpoint_nonempty L hy) hy.contacts hy.w_lt
        (hht n F H χ ψ L hb hmf hy)).toInputs
        (endpoint_case_a L hy) (endpoint_nonempty L hy) hy.contacts hy.w_lt)
    hcur
    (fun n F H χ ψ L hb hmf hy => landingHNonzero_of_halfTurn (hht n F H χ ψ L hb hmf hy) _)

theorem terminalEndpointOff_of_off
    (hS : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
      BranchCtx n F H χ ψ L → ¬ MainFiber H χ → EndpointSpliceStatement L n)
    (hM : MixedUpperEndpointOff) : TerminalEndpointOff := by
  intro n F H χ ψ L hc hmf hW hca hph hδ
  by_cases hmix : χ.ω.case.IsMixed
  · exact absurd (hM n F H χ ψ L hc hmf hW hca hph hδ hmix) id
  obtain ⟨-, ⟨t, hE⟩, -, hw⟩ := hc.2.2.2.2.1
  have hv : 0 < L.μ.width := by
    have := (show L.μ.IsLegalNonempty from ⟨L.legal, hW⟩).width_pos
    have : L.μ.widthZ = (L.μ.width : ℤ) := rfl
    omega
  have hy : EndpointHyp L := ⟨by unfold finerKind; rw [if_neg (by omega), hca], hph,
    ⟨⟨χ.ω.translate t, MarkedInner.isLegal_translate t hc.1.properF.2.2.2,
      by rw [MarkedInner.translate_E, hE], by rw [MarkedInner.width_translate, hw]⟩,
      by change ¬ (χ.ω.translate t).case.IsMixed; rw [MarkedInner.translate_case]; exact hmix⟩,
    by have : L.δ = (L.μ.width : ℤ) - L.w := rfl; omega⟩
  rcases endpoint_splice_proved L n hy (hS n F H χ ψ L hc hmf) hc.1.joint with h | h
  · exact Or.inl h
  · exact Or.inr h

theorem terminalSignedOff_of_inputs_off (hS : EndpointSpliceScalarOff)
    (hM : MixedUpperEndpointOff) : TerminalSignedOff :=
  terminalSignedOff_of
    (terminalEndpointOff_of_off (endpointSpliceStatementOff_of_scalar hS) hM)

end SkewRibbonRecognition
