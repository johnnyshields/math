-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/RecognitionCurJ.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/RecognitionCurJ.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/RecognitionCurJ.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.OrdinaryGTargetProof
import SkewRibbonRecognition.Children.EmptyPSideProof

/-!
# `thm:recognition` with the ordinary first response from three named statements

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `thm:recognition`: `recognition_combined_curI`
with `OrdinaryFirstResponse` replaced by `OrdinaryActiveWeight`, `OrdinaryClockFree` and
`OrdinaryTerminalPair` (the denominator target `OrdinaryGTarget` is proved from the weight).

* `recognition_combined_curJ`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewRibbonPeriod

/-- **The ordinary active pairs** at landings with the current equality and the pure `PG` shape. -/
def OrdinaryActivePairsCur : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    CurrentEq L → (∀ s t : ℤ, L.μ.IsPhases s t → ∀ σ, OrdinaryShape L s.toNat t.toNat σ) →
    L.μ.W.Nonempty → L.μ.case = .a → landingAct L →
    ∃ (s t : ℤ) (jk : Fin (cellProfile L.μ.E).1) (jk' : Fin (cellProfile L.μ.rotate.E).1) (i : ℤ),
      L.μ.IsPhases s t ∧ OrdinaryPair L.μ s t L.δ jk jk' i ∧
        (TerminalPair L.μ s t jk i → 0 < L.δ)

theorem ordinaryActivePairsCur_of (h : OrdinaryFirstResponseCur) : OrdinaryActivePairsCur := by
  intro n F H χ ψ L hc hcur hsh hW hca hact
  obtain ⟨s, t, jk, jk', i, hph, hp, hT⟩ := h n F H χ ψ L hc hcur hsh hW hca hact
  exact ⟨s, t, jk, jk', i, hph, ordinaryPair_of_rat hp, hT⟩

theorem ordinaryActiveExit_caseA_Cur' (hP : OrdinaryActivePairsCur) (hT : TerminalSigned)
    (hO : OrdinaryAmplifiedCur) (hSh : LandingShapesCur) {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    {L : LandingData} (hc : BranchCtx n F H χ ψ L) (hcurE : CurrentEq L)
    (hW : L.μ.W.Nonempty) (hca : L.μ.case = .a) (hact : landingAct L) :
    Reflection L ∨ ImprovingChart L := by
  obtain ⟨s, t, jk, jk', i, hph, hpair, hδ⟩ :=
    hP n F H χ ψ L hc hcurE (fun s t hp σ => hSh.ordinaryShape n F H χ ψ L hc hcurE hW hca s t hp σ)
      hW hca hact
  obtain ⟨hl', hW', hca', s', t', hph'⟩ := rotate_caseA L.legal hW hca
  obtain ⟨hjk', hi0, hine, hiN, hine', hiN', ⟨σ, -, hG, hPe⟩, hiε, hjε, -, -, hw⟩ := id hpair
  rcases ordinary_active_dichotomy L.legal hW hca hph hl' hW' hca' hph'
      (MarkedInner.period_rotate L.μ) jk jk' hjk' hi0 hine hiN hine' hiN' hG hPe hiε hjε hw with
    hter | hter | hpriv
  · exact hT n F H χ ψ L s t jk jk' i hc hW hca hph hpair (Or.inl hter) (hδ (Or.inl hter))
  · exact hT n F H χ ψ L s t jk jk' i hc hW hca hph hpair (Or.inr hter) (hδ (Or.inr hter))
  · exact hO n F H χ ψ L s t jk jk' i hW hca hph hc hcurE
      (hSh.ordinaryShape n F H χ ψ L hc hcurE hW hca s t hph)
      (ordinary_twoCopy_coframes L.legal hW hca hph) hpair hpriv

theorem ordinaryActiveExitCur_of_pairs'' (hP : OrdinaryActivePairsCur) (hT : TerminalSigned)
    (hO : OrdinaryAmplifiedCur) (hEP : EmptyActivePairsCur) (hE : EmptyAmplifiedCur)
    (hZ : OrdinaryZeroResponseCur landingAct) (hSh : LandingShapesCur) (hS : SelfInner) :
    OrdinaryActiveExitCur landingAct := by
  intro n F H χ ψ L hc hcurE hmix hact
  by_cases hW : L.μ.W = ∅
  · exact Or.inr (emptyActiveExit_Cur' hEP hE hSh hc hcurE hW hact)
  have hWn : L.μ.W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hW
  have hA : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
      CurrentEq L → L.μ.W.Nonempty → L.μ.case = .a → landingAct L →
        Reflection L ∨ ImprovingChart L :=
    fun _ _ _ _ _ _ hc hcurE hW hca hact =>
      ordinaryActiveExit_caseA_Cur' hP hT hO hSh hc hcurE hW hca hact
  cases hcase : L.μ.case with
  | a => exact Or.inr (ordinaryActiveExit_caseA_Cur' hP hT hO hSh hc hcurE hWn hcase hact)
  | b =>
    exact Or.inl (ordinaryCaseB (mainFiber_caseACurB landingAct hZ hA hS) n F H χ ψ L hc hWn hcase)
  | c => exact absurd (by rw [hcase]; exact Or.inl rfl) hmix
  | d => exact absurd (by rw [hcase]; exact Or.inr rfl) hmix

/-- **`thm:recognition`**: the ordinary first response from three named statements, the empty first
response proved. -/
theorem recognition_combined_curJ (hΨ : OrdinaryMarkCofactorEq)
    (hAW : OrdinaryActiveWeight) (hCF : OrdinaryClockFree) (hTP : OrdinaryTerminalPair)
    (hH : LandingHNonzeroInputK) (hS : EndpointSpliceScalar)
    (hM : MixedUpperEndpoint) (hPS : PrincipalStar)
    (hMFA : MixedFirstResponseA) (hMCA : MixedPrivateChildrenA) : Recognition :=
  recognition_of_inputs_lineCurB periodRigidity lineFinerGcd
    (lineFinerDeck_of_coarse (lineFinerCoarse_of_companion lineRowCompanion_proved)) landingAct
    (ordinaryZeroResponseCur_of_readersLt
      (ordinaryZeroReadersCoreLtCur_of (landingShapesCur_of_HK hH)))
    (emptyZeroResponseCur_of_core (emptyZeroReadersCoreCur_of (landingShapesCur_of_HK hH)))
    (ordinaryActiveExitCur_of_pairs''
      (ordinaryActivePairsCur_of (ordinaryFirstResponseCur_of_three hΨ hAW hCF hTP))
      (terminalSigned_of_inputs hS hM) (ordinaryAmplifiedCur_of (ordinaryTwoCopyPairCur_of hΨ))
      (emptyActivePairsCur_of emptyPSide_proved)
      (emptyAmplifiedCur_of empty_twoCopy_pair_cur)
      (ordinaryZeroResponseCur_of_readersLt
        (ordinaryZeroReadersCoreLtCur_of (landingShapesCur_of_HK hH)))
      (landingShapesCur_of_HK hH) (selfInner_of_two hPS selfInnerReader_proved))
    (selfInner_of_two hPS selfInnerReader_proved)
    (mixedEmptyUpper_of_core (mixedEmptyCore_of_reader mixedEmptyReader_proved))
    (mixedZeroResponseCur_of_core (mixedZeroReadersCoreCur_of (landingShapesCur_of_HK hH)))
    (mixedActiveExit_of_firstResponseA hMFA hMCA)

end SkewRibbonRecognition
