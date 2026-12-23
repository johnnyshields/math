-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/RecognitionCurHO.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/RecognitionCurHO.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/RecognitionCurHO.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.AmplifiedExitCur
import SkewRibbonRecognition.Completion.RecognitionCurFinal
import SkewRibbonRecognition.Completion.BranchesCur

/-!
# The recognition theorem with the amplified comparison taken at landings with the current equality

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`,
`ge:ordinary-amplified`: `recognition_combined_curB` is `recognition_combined_curA` with
`OrdinaryAmplified` and `EmptyAmplified` replaced by `OrdinaryAmplifiedCur` and
`EmptyAmplifiedCur`, which carry `CurrentEq L` and the finite-block shape.  The active exit
`OrdinaryActiveExitCur` takes `CurrentEq L` as a premise; it is used at the two sites of the branch
theorem where the failure of the prescribed fiber has already produced the current equality.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied SkewRibbonRecognition.Comparison SkewRibbonPeriod

/-- The ordinary active exit at a landing with the current equality. -/
def OrdinaryActiveExitCur (act : LandingData → Prop) : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    CurrentEq L → ¬ L.μ.case.IsMixed → act L → MainFiber H χ ∨ Reflection L ∨ ImprovingChart L

/-- **The active exit at a positive case-(a) finer**, with the current equality. -/
theorem ordinaryActiveExit_caseA_Cur (hP : OrdinaryActivePairs) (hT : TerminalSigned)
    (hO : OrdinaryAmplifiedCur) (hSh : LandingShapesCur) {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    {L : LandingData} (hc : BranchCtx n F H χ ψ L) (hcurE : CurrentEq L)
    (hW : L.μ.W.Nonempty) (hca : L.μ.case = .a) (hact : landingAct L) :
    Reflection L ∨ ImprovingChart L := by
  obtain ⟨s, t, jk, jk', i, hph, hpair, hδ⟩ := hP n F H χ ψ L hc hW hca hact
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

/-- **The active exit at an empty finer**, with the current equality. -/
theorem emptyActiveExit_Cur (hP : EmptyActivePairs) (hE : EmptyAmplifiedCur)
    (hSh : LandingShapesCur) {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    (hc : BranchCtx n F H χ ψ L) (hcurE : CurrentEq L) (hW : L.μ.W = ∅)
    (hact : landingAct L) : Reflection L ∨ ImprovingChart L := by
  obtain ⟨jk, jk', i, hjk', hi0, hj0, hine, hine', hσ, hw⟩ := hP n F H χ ψ L hc hW hact
  obtain ⟨hi, hj⟩ := active_private_empty (Int.natCast_nonneg L.w) hi0 hj0 hw
  exact hE n F H χ ψ L jk jk' i hc hcurE (hSh.emptyShape n F H χ ψ L hc hcurE hW) hW hjk' hine
    hine' hσ hi0 hj0 hi hj hw

theorem mainFiber_caseACurB (act : LandingData → Prop) (hZ : OrdinaryZeroResponseCur act)
    (hA : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
      CurrentEq L → L.μ.W.Nonempty → L.μ.case = .a → act L → Reflection L ∨ ImprovingChart L)
    (hS : SelfInner) (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData)
    (hc : BranchCtx n F H χ ψ L) (hW : L.μ.W.Nonempty) (hca : L.μ.case = .a) : MainFiber H χ := by
  have hl : L.μ.IsLegalNonempty := ⟨L.legal, hW⟩
  obtain ⟨s, t, hph⟩ := hl.exists_phases
  by_cases hmf : MainFiber H χ
  · exact hmf
  rcases hZ n F H χ ψ L s t hc (currentEq_of_branch hc hmf) hW hca hph with hact | hsh
  · rcases hA n F H χ ψ L hc (currentEq_of_branch hc hmf) hW hca hact with h | h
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


/-- **`OrdinaryActiveExitCur landingAct`** from the active pairs, `ge:terminal-signed` and the
amplified comparison at landings with the current equality. -/
theorem ordinaryActiveExitCur_of_pairs (hP : OrdinaryActivePairs) (hT : TerminalSigned)
    (hO : OrdinaryAmplifiedCur) (hEP : EmptyActivePairs) (hE : EmptyAmplifiedCur)
    (hZ : OrdinaryZeroResponseCur landingAct) (hSh : LandingShapesCur) (hS : SelfInner) :
    OrdinaryActiveExitCur landingAct := by
  intro n F H χ ψ L hc hcurE hmix hact
  by_cases hW : L.μ.W = ∅
  · exact Or.inr (emptyActiveExit_Cur hEP hE hSh hc hcurE hW hact)
  have hWn : L.μ.W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hW
  have hA : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
      CurrentEq L → L.μ.W.Nonempty → L.μ.case = .a → landingAct L →
        Reflection L ∨ ImprovingChart L :=
    fun _ _ _ _ _ _ hc hcurE hW hca hact =>
      ordinaryActiveExit_caseA_Cur hP hT hO hSh hc hcurE hW hca hact
  cases hcase : L.μ.case with
  | a => exact Or.inr (ordinaryActiveExit_caseA_Cur hP hT hO hSh hc hcurE hWn hcase hact)
  | b =>
    exact Or.inl (ordinaryCaseB (mainFiber_caseACurB landingAct hZ hA hS) n F H χ ψ L hc hWn hcase)
  | c => exact absurd (by rw [hcase]; exact Or.inl rfl) hmix
  | d => exact absurd (by rw [hcase]; exact Or.inr rfl) hmix

theorem ordinaryEmptyBranchCurB (act : LandingData → Prop) (hZ : OrdinaryZeroResponseCur act)
    (hZE : EmptyZeroResponseCur act) (hA : OrdinaryActiveExitCur act) (hNC : NativeCycles)
    (hPR : PrimitiveReflection) (hB : OrdinaryCaseB) (hS : SelfInner) : OrdinaryEmptyBranch := by
  have exit : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
      MainFiber H χ ∨ Reflection L ∨ ImprovingChart L → MainFiber H χ := by
    intro n F H χ ψ L hc h
    rcases h with h | h | h
    · exact h
    · exact hS n F H χ ψ L hc h
    · exact absurd h (not_improvingChart L)
  -- the positive case (a)
  have caseA : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
      L.μ.W.Nonempty → L.μ.case = .a → MainFiber H χ := by
    intro n F H χ ψ L hc hW hca
    have hl : L.μ.IsLegalNonempty := ⟨L.legal, hW⟩
    obtain ⟨s, t, hph⟩ := hl.exists_phases
    by_cases hmf : MainFiber H χ
    · exact hmf
    rcases hZ n F H χ ψ L s t hc (currentEq_of_branch hc hmf) hW hca hph with hact | hsh
    · exact exit n F H χ ψ L hc (hA n F H χ ψ L hc (currentEq_of_branch hc hmf) (by simp [hca, AttachCase.IsMixed]) hact)
    · obtain ⟨hpos, hlt⟩ := shiftNat_pos_lt L hl
      set g := Nat.gcd (shiftNat L) L.μ.period.toNat with hg
      have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hpos
      rcases Nat.lt_or_ge g 2 with hg1 | hg2
      · have hcop : Nat.Coprime (shiftNat L) L.μ.period.toNat := by
          unfold Nat.Coprime; omega
        exact hS n F H χ ψ L hc (hPR L s t L.legal hW hca hph hsh hcop)
      · obtain ⟨hB', hC'⟩ := hNC L s t L.legal hW hca hph hsh hg2
        have hgr : g ∣ L.μ.period.toNat := Nat.gcd_dvd_right _ _
        have hglt : g < L.μ.period.toNat :=
          lt_of_le_of_lt (Nat.le_of_dvd hpos (Nat.gcd_dvd_left _ _)) hlt
        obtain ⟨χ', h1, h2, h3, -⟩ := ordinary_fold L.legal hW hca hph hg2 hgr hglt hB' hC'
        refine absurd ⟨χ', h1, h2, ?_, ?_⟩ (not_improvingChart L)
        · have hrc : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period :=
            Int.toNat_of_nonneg L.legal.period_pos.le
          rw [h3, ← hrc]; exact_mod_cast hgr
        · have hrc : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period :=
            Int.toNat_of_nonneg L.legal.period_pos.le
          rw [h3, ← hrc]; exact_mod_cast hglt
  intro n F H χ ψ h hp hrw L hline hon hcard hmix
  have hc : BranchCtx n F H χ ψ L := ⟨h, hp, hrw, hline, hon, hcard⟩
  by_cases hW : L.μ.W = ∅
  · by_cases hmf : MainFiber H χ
    · exact hmf
    rcases hZE n F H χ ψ L hc (currentEq_of_branch hc hmf) hW with hact | ⟨w', hd⟩
    · exact exit n F H χ ψ L hc (hA n F H χ ψ L hc (currentEq_of_branch hc hmf) hmix hact)
    have hem := MarkedInner.IsLegalEmpty.isEmptyMark ⟨L.legal, hW⟩
    rcases Nat.lt_or_ge (Nat.gcd L.μ.period.toNat w') 2 with hg1 | hg2
    · have hg : Nat.gcd L.μ.period.toNat w' = 1 := by
        have := Nat.gcd_pos_of_pos_right L.μ.period.toNat hd.w_pos; omega
      obtain ⟨t, ht⟩ := hd.rotate_eq_translate hg
      exact hS n F H χ ψ L hc (rotate_equivTranslate_of_diagram L.legal (Or.inl hem.2.2) ht)
    · obtain ⟨K, A, u, hK, hA', hspK, -, hJ, hA2, hK2, -, -⟩ := hd.exists_chart hg2
      have hKl : (emptyMarkH K).IsLegal := emptyMarkH_isLegal hK
      have hper : (emptyMarkH K).period = (Nat.gcd L.μ.period.toNat w' : ℤ) := by
        rw [OrdinaryFold.emptyMarkH_period hK, hspK]
      have hrc : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period :=
        Int.toNat_of_nonneg L.legal.period_pos.le
      refine absurd ⟨⟨A, emptyMarkH K⟩, ⟨hA', hA2, hK2, hKl⟩, ⟨u, hJ⟩, ?_, ?_⟩
        (not_improvingChart L)
      · change (emptyMarkH K).period ∣ _
        rw [hper, ← hrc]; exact_mod_cast Nat.gcd_dvd_left _ _
      · change (emptyMarkH K).period < _
        rw [hper, ← hrc]; exact_mod_cast hd.gcd_lt
  · have hWn : L.μ.W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hW
    cases hcase : L.μ.case with
    | a => exact caseA n F H χ ψ L hc hWn hcase
    | b => exact hB caseA n F H χ ψ L hc hWn hcase
    | c => exact absurd (by rw [hcase]; exact Or.inl rfl) hmix
    | d => exact absurd (by rw [hcase]; exact Or.inr rfl) hmix

theorem recognition_of_inputsCurB (hp : PeriodRigidity) (hW : RtWide) (hB : RtBoundary)
    (hL : RtLineFiner) (act : LandingData → Prop)
    (hZ : OrdinaryZeroResponseCur act) (hZE : EmptyZeroResponseCur act) (hA : OrdinaryActiveExitCur act)
    (hNC : NativeCycles) (hPR : PrimitiveReflection) (hOB : OrdinaryCaseB) (hS : SelfInner)
    (hME : MixedEmptyUpper) (hMC : MixedCaseC) (hMZ : MixedZeroResponseCur act)
    (hMA : MixedActiveExit act) : Recognition :=
  recognition_of_branches hp literalBranch dominoProbeLarge dominoProbeSmall
    (nonliteral_of_landing ribbonInheritance (landingReduction_of_preprocessing hW hB hL)
      (ordinaryEmptyBranchCurB act hZ hZE hA hNC hPR hOB hS) (mixedBranchCur act hME hMC hMZ hMA))

/-- `recognition_of_inputs_rotated` with the current equality in the zero responses. -/
theorem recognition_of_inputs_rotatedCurB (hp : PeriodRigidity) (hW : RtWide) (hB : RtBoundary)
    (hL : RtLineFiner) (act : LandingData → Prop)
    (hZ : OrdinaryZeroResponseCur act) (hZE : EmptyZeroResponseCur act)
    (hA : OrdinaryActiveExitCur act) (hNC : NativeCycles) (hPR : PrimitiveReflection)
    (hOB : OrdinaryCaseB) (hS : SelfInner) (hME : MixedEmptyUpper)
    (hMZ : MixedZeroResponseCur act) (hMA : MixedActiveExit act) : Recognition :=
  recognition_of_inputsCurB hp hW hB hL act hZ hZE hA hNC hPR hOB hS hME mixedCaseC hMZ hMA

/-- `recognition_of_inputs_native` with the current equality in the zero responses. -/
theorem recognition_of_inputs_nativeCurB (hp : PeriodRigidity) (hW : RtWide) (hB : RtBoundary)
    (hL : RtLineFiner) (act : LandingData → Prop)
    (hZ : OrdinaryZeroResponseCur act) (hZE : EmptyZeroResponseCur act)
    (hA : OrdinaryActiveExitCur act) (hOB : OrdinaryCaseB) (hS : SelfInner) (hME : MixedEmptyUpper)
    (hMZ : MixedZeroResponseCur act) (hMA : MixedActiveExit act) : Recognition :=
  recognition_of_inputs_rotatedCurB hp hW hB hL act hZ hZE hA nativeCycles primitiveReflection hOB
    hS hME hMZ hMA

/-- `recognition_of_inputs_best` with the current equality in the zero responses. -/
theorem recognition_of_inputs_bestCurB (hp : PeriodRigidity) (hW : RtWide)
    (hB : RtBoundaryOrdinary) (hL : RtLineFiner) (act : LandingData → Prop)
    (hZ : OrdinaryZeroResponseCur act) (hZE : EmptyZeroResponseCur act)
    (hA : OrdinaryActiveExitCur act) (hS : SelfInner) (hME : MixedEmptyUpper)
    (hMZ : MixedZeroResponseCur act) (hMA : MixedActiveExit act) : Recognition :=
  recognition_of_inputs_nativeCurB hp hW (rtBoundary_of_ordinary hB) hL act hZ hZE hA ordinaryCaseB
    hS hME hMZ hMA

/-- `recognition_of_inputs_wide` with the current equality in the zero responses. -/
theorem recognition_of_inputs_wideCurB (hp : PeriodRigidity) (hL : RtLineFiner)
    (act : LandingData → Prop) (hZ : OrdinaryZeroResponseCur act)
    (hZE : EmptyZeroResponseCur act) (hA : OrdinaryActiveExitCur act) (hS : SelfInner)
    (hME : MixedEmptyUpper) (hMZ : MixedZeroResponseCur act) (hMA : MixedActiveExit act) :
    Recognition :=
  recognition_of_inputs_bestCurB hp rtWide rtBoundaryOrdinary hL act hZ hZE hA hS hME hMZ hMA

/-- `recognition_of_inputs_line` with the current equality in the zero responses. -/
theorem recognition_of_inputs_lineCurB (hp : PeriodRigidity) (hLG : LineFinerGcd)
    (hLD : LineFinerDeck) (act : LandingData → Prop) (hZ : OrdinaryZeroResponseCur act)
    (hZE : EmptyZeroResponseCur act) (hA : OrdinaryActiveExitCur act) (hS : SelfInner)
    (hME : MixedEmptyUpper) (hMZ : MixedZeroResponseCur act) (hMA : MixedActiveExit act) :
    Recognition :=
  recognition_of_inputs_wideCurB hp (rtLineFiner_of_branches hLG hLD) act hZ hZE hA hS hME hMZ hMA

/-- **`thm:recognition`**, with the amplified comparison taken at landings with the current
equality. -/
theorem recognition_combined_curB (hH : LandingHNonzeroInput)
    (hOF : OrdinaryFirstResponse) (hS : EndpointSpliceScalar) (hM : MixedUpperEndpoint)
    (hO : OrdinaryAmplifiedCur) (hEF : EmptyFirstResponse) (hEA : EmptyAmplifiedCur)
    (hPS : PrincipalStar) (hSR : SelfInnerReader)
    (hMFA : MixedFirstResponseA) (hMCA : MixedPrivateChildrenA) : Recognition :=
  recognition_of_inputs_lineCurB periodRigidity lineFinerGcd
    (lineFinerDeck_of_coarse (lineFinerCoarse_of_companion lineRowCompanion_proved)) landingAct
    (ordinaryZeroResponseCur_of_readersLt (ordinaryZeroReadersCoreLtCur_of (landingShapesCur_of_H hH)))
    (emptyZeroResponseCur_of_core (emptyZeroReadersCoreCur_of (landingShapesCur_of_H hH)))
    (ordinaryActiveExitCur_of_pairs (ordinaryActivePairs_of_firstResponse hOF)
      (terminalSigned_of_inputs hS hM) hO (emptyActivePairs_of_firstResponse hEF) hEA
      (ordinaryZeroResponseCur_of_readersLt
        (ordinaryZeroReadersCoreLtCur_of (landingShapesCur_of_H hH))) (landingShapesCur_of_H hH)
      (selfInner_of_two hPS hSR))
    (selfInner_of_two hPS hSR) (mixedEmptyUpper_of_core (mixedEmptyCore_of_reader mixedEmptyReader_proved))
    (mixedZeroResponseCur_of_core (mixedZeroReadersCoreCur_of (landingShapesCur_of_H hH)))
    (mixedActiveExit_of_firstResponseA hMFA hMCA)

/-- **`thm:recognition`** from the two-copy `G`-equations at landings with the current equality. -/
theorem recognition_combined_curC (hH : LandingHNonzeroInput)
    (hOF : OrdinaryFirstResponse) (hS : EndpointSpliceScalar) (hM : MixedUpperEndpoint)
    (hT2 : OrdinaryTwoCopyPairCur) (hEF : EmptyFirstResponse) (hE2 : EmptyTwoCopyPairCur)
    (hPS : PrincipalStar) (hSR : SelfInnerReader)
    (hMFA : MixedFirstResponseA) (hMCA : MixedPrivateChildrenA) : Recognition :=
  recognition_combined_curB hH hOF hS hM (ordinaryAmplifiedCur_of hT2) hEF
    (emptyAmplifiedCur_of hE2) hPS hSR hMFA hMCA

end SkewRibbonRecognition
