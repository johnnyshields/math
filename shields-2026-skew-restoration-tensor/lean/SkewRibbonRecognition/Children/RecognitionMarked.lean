-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/RecognitionMarked.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/RecognitionMarked.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/RecognitionMarked.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.RecognitionFinalResiduals
import SkewRibbonRecognition.Children.TwoCopyPairMarked
import SkewRibbonRecognition.Children.TerminalSignedMarked
import SkewRibbonRecognition.Children.AmplifiedExitMarked
import SkewRibbonRecognition.Children.OrdinaryOppositeShape
import SkewRibbonRecognition.Children.MixedUpperEndpointProof
import SkewRibbonRecognition.Children.OrdinaryTerminalPositive
import SkewRibbonRecognition.Children.OrdinaryWrappedTargets
import SkewRibbonRecognition.Children.MixedNegativeGate
import SkewRibbonRecognition.Children.MixedRowWeight
import SkewRibbonRecognition.Children.MixedPositiveCofaces
import SkewRibbonRecognition.Children.MixedPointCoface
import SkewRibbonRecognition.Children.MixedActiveClock
import SkewRibbonRecognition.Completion.PrincipalStar

/-!
# Marked recognition

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `thm:recognition`. The marked
ordinary pair carries the ratio `ρ = A_{s,0}(W) / A_{v,t}(W)` through the terminal
comparison and the two-copy equation. The opposite column reader gives the
ordinary and empty first-matrix shapes. The principal star supplies the coarse
half-turn at the mixed upper endpoint. Every active mixed entry lies on the
weight line, the active clock derivative vanishes, and the mixed point coface
follows from the height-one cut.

* `ordinaryActiveExit_caseA_CurOM`, `ordinaryActiveExitCur_of_pairsOM`, `recognition_final_marked`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewRibbonPeriod Endpoints

theorem ordinaryActiveExit_caseA_CurOM (hP : OrdinaryFirstResponseMarked)
    (hT : TerminalSignedOffMarked) (hO : OrdinaryAmplifiedMarked) (hSh : LandingShapesCur) {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    {L : LandingData} (hc : BranchCtx n F H χ ψ L) (hcurE : CurrentEq L)
    (hW : L.μ.W.Nonempty) (hca : L.μ.case = .a) (hact : landingAct L) :
    MainFiber H χ ∨ Reflection L ∨ ImprovingChart L := by
  by_cases hmf : MainFiber H χ
  · exact Or.inl hmf
  refine Or.inr ?_
  obtain ⟨s, t, jk, jk', i, hph, hpair, hδ⟩ :=
    hP n F H χ ψ L hc hcurE (fun s t hp σ => hSh.ordinaryShape n F H χ ψ L hc hcurE hW hca s t hp σ)
      hW hca hact
  obtain ⟨hl', hW', hca', s', t', hph'⟩ := rotate_caseA L.legal hW hca
  have hpair' := hpair
  unfold OrdinaryPairMarked OrdinaryPairMarkedQ at hpair'
  obtain ⟨hjk', hi0, hine, hiN, hine', hiN', ⟨σ, hG, hPe⟩, hiε, hjε, hvi, hvj, hw⟩ := hpair'
  obtain ⟨hm1, hm2, hm1v, hm2v⟩ := markCofactor_data L.legal hca hph hW
  rcases ordinary_active_dichotomy_marked L.legal hW hca hph hl' hW' hca' hph'
      (MarkedInner.period_rotate L.μ) jk jk' hjk' hi0 hine hiN hine' hiN' hm1 hm2 hm1v hm2v hG hPe
      hvj hvi hiε hjε hw with
    hter | hter | hpriv
  · exact hT n F H χ ψ L s t jk jk' i hc hmf hW hca hph hpair (Or.inl hter) (hδ (Or.inl hter))
  · exact hT n F H χ ψ L s t jk jk' i hc hmf hW hca hph hpair (Or.inr hter) (hδ (Or.inr hter))
  · exact hO n F H χ ψ L s t jk jk' i hW hca hph hc hcurE
      (hSh.ordinaryShape n F H χ ψ L hc hcurE hW hca s t hph)
      (ordinary_twoCopy_coframes L.legal hW hca hph) hpair hpriv

theorem ordinaryActiveExitCur_of_pairsOM (hP : OrdinaryFirstResponseMarked)
    (hT : TerminalSignedOffMarked) (hO : OrdinaryAmplifiedMarked) (hEP : EmptyActivePairsCur) (hE : EmptyAmplifiedCur)
    (hZ : OrdinaryZeroResponseCur landingAct) (hSh : LandingShapesCur) (hS : SelfInner) :
    OrdinaryActiveExitCur landingAct := by
  intro n F H χ ψ L hc hcurE hmix hact
  by_cases hW : L.μ.W = ∅
  · exact Or.inr (emptyActiveExit_Cur' hEP hE hSh hc hcurE hW hact)
  have hWn : L.μ.W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hW
  have hA : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
      CurrentEq L → L.μ.W.Nonempty → L.μ.case = .a → landingAct L →
        MainFiber H χ ∨ Reflection L ∨ ImprovingChart L :=
    fun _ _ _ _ _ _ hc hcurE hW hca hact =>
      ordinaryActiveExit_caseA_CurOM hP hT hO hSh hc hcurE hW hca hact
  cases hcase : L.μ.case with
  | a => exact ordinaryActiveExit_caseA_CurOM hP hT hO hSh hc hcurE hWn hcase hact
  | b =>
    exact Or.inl (ordinaryCaseB (mainFiber_caseACurBO landingAct hZ hA hS) n F H χ ψ L hc hWn hcase)
  | c => exact absurd (by rw [hcase]; exact Or.inl rfl) hmix
  | d => exact absurd (by rw [hcase]; exact Or.inr rfl) hmix

set_option maxHeartbeats 1600000 in
/-- Ribbon-outer recognition under the joint lower hypothesis. -/
theorem recognition_final_marked : Recognition :=
  let hPS : PrincipalStar := principalStar_proved
  let hI : MixedClockAtActiveOff := mixedClockAtActiveOff_proved
  let shapes := landingShapesCur_of_I landingBranchIInput_of_opposite_columns
  let hM := mixedUpperEndpointOff_of_principalStar hPS
  recognition_of_inputs_lineCurB periodRigidity lineFinerGcd
    (lineFinerDeck_of_coarse (lineFinerCoarse_of_companion lineRowCompanion_proved)) landingAct
    (ordinaryZeroResponseCur_of_readersLt (ordinaryZeroReadersCoreLtCur_of shapes))
    (emptyZeroResponseCur_of_core (emptyZeroReadersCoreCur_of shapes))
    (ordinaryActiveExitCur_of_pairsOM
      (ordinaryFirstResponseMarked_of_three ordinaryActiveBound ordinaryClockFree_proved
        (ordinaryTerminalPairMarked_of_pos ordinaryTerminalPairMarkedPos_proved))
      (terminalSignedOffMarked_of
        (terminalEndpointOff_of_off
          (endpointSpliceStatementOff_of_scalar (endpointSpliceScalarOff_of_star_off hPS hM)) hM))
      (ordinaryAmplifiedMarked_of ordinaryTwoCopyPairMarked_of)
      (emptyActivePairsCur_of emptyPSide_proved)
      (emptyAmplifiedCur_of empty_twoCopy_pair_cur)
      (ordinaryZeroResponseCur_of_readersLt (ordinaryZeroReadersCoreLtCur_of shapes))
      shapes (selfInner_of_two hPS selfInnerReader_proved))
    (selfInner_of_two hPS selfInnerReader_proved)
    (mixedEmptyUpper_of_core (mixedEmptyCore_of_reader mixedEmptyReader_proved))
    (mixedZeroResponseCur_of_core (mixedZeroReadersCoreCur_of shapes))
    (mixedActiveExit_of_firstResponseAO
      (mixedFirstResponseAOff_of_residuals privateAtActiveNegOff (mixedCF0InputOff_of_active_clock hI))
      (mixedPrivateChildrenAOff_of_halfTurn (mixedPrivateChildrenHTOff_of_residuals mixedRowsOnLineOff
        (fun σ a b hb hmf hc hHT hph hσ _ _ _ _ hne => hI hb hmf hc hHT hph σ hσ a b hne)
        mixedPointCofaceIdentityOff)))

end SkewRibbonRecognition
