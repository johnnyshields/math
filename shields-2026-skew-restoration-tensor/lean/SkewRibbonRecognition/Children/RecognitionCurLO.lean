-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/RecognitionCurLO.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/RecognitionCurLO.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/RecognitionCurLO.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.TerminalSignedOff
import SkewRibbonRecognition.Children.SplRecognitionMatchedStar

/-!
# `thm:recognition` with the endpoint inputs guarded by the failure of the prescribed fiber

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `thm:recognition`, `rt:principal-star`.
`TerminalSigned` and the endpoint scalar identity are asserted by the earlier assembly at every
branch context, including one with `MainFiber H χ`.  The exits that consume them conclude
`MainFiber H χ ∨ Reflection L ∨ ImprovingChart L`, so each exit case-splits on `MainFiber H χ`
and uses the guarded copies `TerminalSignedOff` and `EndpointSpliceScalarOff` only off the main
fiber.

* `endpointSpliceScalarOff_of_star`: the guarded scalar identity from `PrincipalStar` and
  `MixedUpperEndpoint`; the endpoint landing is a half-turn pair.
* `ordinaryActiveExit_caseA_CurO`, `mainFiber_caseACurBO`, `ordinaryActiveExitCur_of_pairsO`.
* `recognition_combined_curJO`, `recognition_combined_curLO`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied SkewRibbonRecognition.Comparison SkewRibbonPeriod Endpoints

/-- **The guarded endpoint scalar identity** from the principal star: off the main fiber an
endpoint landing is a half-turn pair (`halfTurnPair_of_branch_star`), where the row-value inputs
and `LandingHNonzero` are proved. -/
theorem endpointSpliceScalarOff_of_star (hPS : PrincipalStar) (hM : MixedUpperEndpoint) :
    EndpointSpliceScalarOff := by
  have hup : ∀ {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData},
      BranchCtx n F H χ ψ L → EndpointHyp L →
        χ.ω.W = ∅ ∨ (χ.ω.W.Nonempty ∧ ¬ χ.ω.case.IsMixed) :=
    fun hb hy => upper_ordinary_of_unmixed (upper_unmixed_of_endpoint hM hb hy)
  have hcur : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
      ¬ MainFiber H χ → EndpointHyp L → CurrentEq L :=
    fun n F H χ ψ L hb hmf hy =>
      currentEq_of_globalScalar_eq L (globalScalar_of_branch hb hmf (hup hb hy))
  have hht : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
      ¬ MainFiber H χ → EndpointHyp L → HalfTurnPair L :=
    fun n F H χ ψ L hb hmf hy => halfTurnPair_of_branch_star hPS hb hy hmf (hup hb hy)
  exact endpointSpliceScalarOff_of_chain
    (fun n F H χ ψ L hb hmf hy hw =>
      (rowValueInputsMin_of_landing_halfTurn' hb (hcur n F H χ ψ L hb hmf hy)
        (endpoint_case_a L hy) (endpoint_nonempty L hy) hy.contacts hy.w_lt
        (hht n F H χ ψ L hb hmf hy)).toInputs
        (endpoint_case_a L hy) (endpoint_nonempty L hy) hy.contacts hy.w_lt)
    hcur
    (fun n F H χ ψ L hb hmf hy => landingHNonzero_of_halfTurn (hht n F H χ ψ L hb hmf hy) _)

/-- **The ordinary active exit at a positive case-(a) finer**, with the guarded terminal
comparison. -/
theorem ordinaryActiveExit_caseA_CurO (hP : OrdinaryActivePairsCur) (hT : TerminalSignedOff)
    (hO : OrdinaryAmplifiedCur) (hSh : LandingShapesCur) {n : ℕ} {F H : Diagram} {χ ψ : Chart}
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
  obtain ⟨hjk', hi0, hine, hiN, hine', hiN', ⟨σ, -, hG, hPe⟩, hiε, hjε, -, -, hw⟩ := id hpair
  rcases ordinary_active_dichotomy L.legal hW hca hph hl' hW' hca' hph'
      (MarkedInner.period_rotate L.μ) jk jk' hjk' hi0 hine hiN hine' hiN' hG hPe hiε hjε hw with
    hter | hter | hpriv
  · exact hT n F H χ ψ L s t jk jk' i hc hmf hW hca hph hpair (Or.inl hter) (hδ (Or.inl hter))
  · exact hT n F H χ ψ L s t jk jk' i hc hmf hW hca hph hpair (Or.inr hter) (hδ (Or.inr hter))
  · exact hO n F H χ ψ L s t jk jk' i hW hca hph hc hcurE
      (hSh.ordinaryShape n F H χ ψ L hc hcurE hW hca s t hph)
      (ordinary_twoCopy_coframes L.legal hW hca hph) hpair hpriv

theorem mainFiber_caseACurBO (act : LandingData → Prop) (hZ : OrdinaryZeroResponseCur act)
    (hA : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
      CurrentEq L → L.μ.W.Nonempty → L.μ.case = .a → act L →
        MainFiber H χ ∨ Reflection L ∨ ImprovingChart L)
    (hS : SelfInner) (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData)
    (hc : BranchCtx n F H χ ψ L) (hW : L.μ.W.Nonempty) (hca : L.μ.case = .a) : MainFiber H χ := by
  have hl : L.μ.IsLegalNonempty := ⟨L.legal, hW⟩
  obtain ⟨s, t, hph⟩ := hl.exists_phases
  by_cases hmf : MainFiber H χ
  · exact hmf
  rcases hZ n F H χ ψ L s t hc (currentEq_of_branch hc hmf) hW hca hph with hact | hsh
  · rcases hA n F H χ ψ L hc (currentEq_of_branch hc hmf) hW hca hact with hm | h | h
    · exact hm
    · exact hS n F H χ ψ L hc h
    · exact absurd h (not_improvingChart L)
  obtain ⟨hpos, hlt⟩ := shiftNat_pos_lt L hl
  set g := Nat.gcd (shiftNat L) L.μ.period.toNat with hg
  rcases Nat.lt_or_ge g 2 with hg1 | hg2
  · have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hpos
    have hcop : Nat.Coprime (shiftNat L) L.μ.period.toNat := by unfold Nat.Coprime; omega
    exact hS n F H χ ψ L hc (primitiveReflection L s t L.legal hW hca hph hsh hcop)
  obtain ⟨hB', hC'⟩ := nativeCycles L s t L.legal hW hca hph hsh hg2
  have hgr : g ∣ L.μ.period.toNat := Nat.gcd_dvd_right _ _
  have hglt : g < L.μ.period.toNat :=
    lt_of_le_of_lt (Nat.le_of_dvd hpos (Nat.gcd_dvd_left _ _)) hlt
  obtain ⟨χ', h1, h2, h3, -⟩ := ordinary_fold L.legal hW hca hph hg2 hgr hglt hB' hC'
  have hrc : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg L.legal.period_pos.le
  refine absurd ⟨χ', h1, h2, ?_, ?_⟩ (not_improvingChart L)
  · rw [h3, ← hrc]; exact_mod_cast hgr
  · rw [h3, ← hrc]; exact_mod_cast hglt

theorem ordinaryActiveExitCur_of_pairsO (hP : OrdinaryActivePairsCur) (hT : TerminalSignedOff)
    (hO : OrdinaryAmplifiedCur) (hEP : EmptyActivePairsCur) (hE : EmptyAmplifiedCur)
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
      ordinaryActiveExit_caseA_CurO hP hT hO hSh hc hcurE hW hca hact
  cases hcase : L.μ.case with
  | a => exact ordinaryActiveExit_caseA_CurO hP hT hO hSh hc hcurE hWn hcase hact
  | b =>
    exact Or.inl (ordinaryCaseB (mainFiber_caseACurBO landingAct hZ hA hS) n F H χ ψ L hc hWn hcase)
  | c => exact absurd (by rw [hcase]; exact Or.inl rfl) hmix
  | d => exact absurd (by rw [hcase]; exact Or.inr rfl) hmix

/-- `recognition_combined_curJ` with `EndpointSpliceScalar` replaced by its guarded form. -/
theorem recognition_combined_curJO (hΨ : OrdinaryMarkCofactorEq)
    (hAW : OrdinaryActiveWeight) (hCF : OrdinaryClockFree) (hTP : OrdinaryTerminalPair)
    (hH : LandingHNonzeroInputK) (hS : EndpointSpliceScalarOff)
    (hM : MixedUpperEndpoint) (hPS : PrincipalStar)
    (hMFA : MixedFirstResponseA) (hMCA : MixedPrivateChildrenA) : Recognition :=
  recognition_of_inputs_lineCurB periodRigidity lineFinerGcd
    (lineFinerDeck_of_coarse (lineFinerCoarse_of_companion lineRowCompanion_proved)) landingAct
    (ordinaryZeroResponseCur_of_readersLt
      (ordinaryZeroReadersCoreLtCur_of (landingShapesCur_of_HK hH)))
    (emptyZeroResponseCur_of_core (emptyZeroReadersCoreCur_of (landingShapesCur_of_HK hH)))
    (ordinaryActiveExitCur_of_pairsO
      (ordinaryActivePairsCur_of (ordinaryFirstResponseCur_of_three hΨ hAW hCF hTP))
      (terminalSignedOff_of_inputs hS hM) (ordinaryAmplifiedCur_of (ordinaryTwoCopyPairCur_of hΨ))
      (emptyActivePairsCur_of emptyPSide_proved)
      (emptyAmplifiedCur_of empty_twoCopy_pair_cur)
      (ordinaryZeroResponseCur_of_readersLt
        (ordinaryZeroReadersCoreLtCur_of (landingShapesCur_of_HK hH)))
      (landingShapesCur_of_HK hH) (selfInner_of_two hPS selfInnerReader_proved))
    (selfInner_of_two hPS selfInnerReader_proved)
    (mixedEmptyUpper_of_core (mixedEmptyCore_of_reader mixedEmptyReader_proved))
    (mixedZeroResponseCur_of_core (mixedZeroReadersCoreCur_of (landingShapesCur_of_HK hH)))
    (mixedActiveExit_of_firstResponseA hMFA hMCA)

/-- **The headline with the endpoint inputs guarded by the failure of the prescribed fiber.**  The
endpoint scalar identity is derived from `PrincipalStar` and `MixedUpperEndpoint`; neither
`EndpointOffMain` nor the unguarded residuals are assumed. -/
theorem recognition_combined_curLO (hΨ : OrdinaryMarkCofactorEq)
    (hAW : OrdinaryActiveWeight) (hTP : OrdinaryTerminalPair)
    (hH : LandingHNonzeroInputK) (hM : MixedUpperEndpoint) (hPS : PrincipalStar)
    (hMFA : MixedFirstResponseA) (hMCA : MixedPrivateChildrenA) : Recognition :=
  recognition_combined_curJO hΨ hAW ordinaryClockFree_proved hTP hH
    (endpointSpliceScalarOff_of_star hPS hM) hM hPS hMFA hMCA

/-- `recognition_combined_curLO` with `MixedPrivateChildrenA` from the matched upper pair. -/
theorem recognition_combined_curLMO (hΨ : OrdinaryMarkCofactorEq)
    (hAW : OrdinaryActiveWeight) (hTP : OrdinaryTerminalPair)
    (hH : LandingHNonzeroInputK) (hM : MixedUpperEndpoint) (hPS : PrincipalStar)
    (hMFA : MixedFirstResponseA) (hHT : MixedPrivateChildrenHT) (hMU : MatchedBranch) :
    Recognition :=
  recognition_combined_curLO hΨ hAW hTP hH hM hPS hMFA (mixedPrivateChildrenA_of_matched hHT hMU)

end SkewRibbonRecognition
