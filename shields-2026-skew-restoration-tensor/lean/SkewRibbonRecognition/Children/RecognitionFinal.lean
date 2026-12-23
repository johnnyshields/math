-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/RecognitionFinal.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/RecognitionFinal.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/RecognitionFinal.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.RecognitionCurLO
import SkewRibbonRecognition.Children.SplMatchedNormalized
import SkewRibbonRecognition.Children.MatchedUpperOfBranch

/-!
# The final headline

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `thm:recognition`.  Combines the guarded
endpoint layers of `Children/RecognitionCurLO.lean` with the normalized matched pair of
`Children/SplMatchedNormalized.lean`.  The matched upper pair is no longer a hypothesis: it is
`matchedUpper_of_branch` at a branch context off the main fiber, and the mixed inputs
(`MixedFirstResponseA`, `MixedPrivateChildrenHT`, the private children) carry the premise
`¬ MainFiber H χ`.  The exit `MixedActiveExit` already concludes `MainFiber H χ ∨ ImprovingChart L`.

* `MixedFirstResponseAOff`, `MixedPrivateChildrenHTOff`, `MixedPrivateChildrenAOff`.
* `mixedPrivateChildrenAOff_of_halfTurn`, `mixedActiveExit_of_firstResponseAO`.
* `recognition_final`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewRibbonPeriod Endpoints

/-- `MixedFirstResponseA` off the main fiber. -/
def MixedFirstResponseAOff : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L → ¬ MainFiber H χ →
    L.μ.case = .d → 0 < L.w → landingAct L →
    ∃ s t j k : ℤ, L.μ.IsPhases s t ∧ j + k = L.μ.period + s + t + L.δ ∧
      ActiveGGAt L s t j k ∧
      ((0 < L.δ ∧ MixedCF0 L.μ s t j k) ∨ (L.δ < 0 ∧ PrivateMixed L.μ L.δ j k))

/-- `MixedPrivateChildrenHT` off the main fiber. -/
def MixedPrivateChildrenHTOff : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) (s t j k : ℤ),
    BranchCtx n F H χ ψ L → ¬ MainFiber H χ → L.μ.case = .d → 0 < L.w → landingAct L → L.μ.IsPhases s t →
    j + k = L.μ.period + s + t + L.δ → ActiveGGAt L s t j k → PrivateMixed L.μ L.δ j k →
    HalfTurnPair L →
    ∃ (h k' b : ℕ) (S T : Diagram),
      L.μ.width < h ∧ h < L.μ.period.toNat ∧ L.μ.period.toNat + L.μ.width - h ≤ b ∧
      b < L.μ.period.toNat ∧ L.μ.width < k' ∧ k' ≤ h ∧
      IsConnectedSkew S ∧ IsConnectedSkew T ∧
      span S = L.μ.period.toNat + h ∧ span T = L.μ.period.toNat + h ∧
      (∀ x ≤ L.μ.period.toNat + h, closedX S x = closedX (L.μ.compose row2) x) ∧
      (∀ x ≤ L.μ.period.toNat + h, closedY S x =
        closedY (L.μ.compose row2) x - if x = L.μ.period.toNat + k' then 1 else 0) ∧
      (∀ x ≤ L.μ.period.toNat + h, closedX T x =
        closedX (L.μ.compose row2) (x + (L.μ.period.toNat + L.μ.width - h))) ∧
      (∀ x ≤ L.μ.period.toNat + h, closedY T x =
        closedY (L.μ.compose row2) (x + (L.μ.period.toNat + L.μ.width - h)) +
          if x + (L.μ.period.toNat + L.μ.width - h) = b then 1 else 0) ∧
      cellSchur S = cellSchur T ∧ S.card < n

/-- `MixedPrivateChildrenA` off the main fiber. -/
def MixedPrivateChildrenAOff : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) (s t j k : ℤ),
    BranchCtx n F H χ ψ L → ¬ MainFiber H χ → L.μ.case = .d → 0 < L.w → landingAct L → L.μ.IsPhases s t →
    j + k = L.μ.period + s + t + L.δ → ActiveGGAt L s t j k → PrivateMixed L.μ L.δ j k →
    ∃ (h k' b : ℕ) (S T : Diagram),
      L.μ.width < h ∧ h < L.μ.period.toNat ∧ L.μ.period.toNat + L.μ.width - h ≤ b ∧
      b < L.μ.period.toNat ∧ L.μ.width < k' ∧ k' ≤ h ∧
      IsConnectedSkew S ∧ IsConnectedSkew T ∧
      span S = L.μ.period.toNat + h ∧ span T = L.μ.period.toNat + h ∧
      (∀ x ≤ L.μ.period.toNat + h, closedX S x = closedX (L.μ.compose row2) x) ∧
      (∀ x ≤ L.μ.period.toNat + h, closedY S x =
        closedY (L.μ.compose row2) x - if x = L.μ.period.toNat + k' then 1 else 0) ∧
      (∀ x ≤ L.μ.period.toNat + h, closedX T x =
        closedX (L.μ.compose row2) (x + (L.μ.period.toNat + L.μ.width - h))) ∧
      (∀ x ≤ L.μ.period.toNat + h, closedY T x =
        closedY (L.μ.compose row2) (x + (L.μ.period.toNat + L.μ.width - h)) +
          if x + (L.μ.period.toNat + L.μ.width - h) = b then 1 else 0) ∧
      cellSchur S = cellSchur T ∧ S.card < n

/-- **The private children off the main fiber**, from the half-turn statement: the matched
upper pair is `matchedUpper_of_branch`. -/
theorem mixedPrivateChildrenAOff_of_halfTurn (hHT : MixedPrivateChildrenHTOff) :
    MixedPrivateChildrenAOff :=
  fun n F H χ ψ L s t j k hb hmf hc hw hact hph hjk hAct hpriv => by
    have hA := activationStatement_of_matched_normalized (matchedUpper_of_branch hb hmf)
    exact hHT n F H χ ψ L s t j k hb hmf hc hw hact hph hjk hAct hpriv
      (matrixPowers_conclusion L
        (mixedMatrixPowersOutcome_private_of_atlas n F H χ ψ L s t j k hb hA.2.1 hA.1 hc hw hph
          hjk hAct hpriv))

/-- **The mixed active exit**, with the first response and the private children off the main
fiber. -/
theorem mixedActiveExit_of_firstResponseAO (hF : MixedFirstResponseAOff) (hC : MixedPrivateChildrenAOff) :
    MixedActiveExit landingAct := by
  intro n F H χ ψ L hc hcd hw hact
  by_cases hmf : MainFiber H χ
  · exact Or.inl hmf
  refine absurd ?_ (not_zeroSecondConclusion L)
  have hl : L.μ.IsLegalNonempty := ⟨L.legal, nonempty_of_mixed L.legal (Or.inr hcd)⟩
  obtain ⟨s, t, j, k, hph, hjk, hA, hcase⟩ := hF n F H χ ψ L hc hmf hcd hw hact
  have hpriv : ∀ hpr : PrivateMixed L.μ L.δ j k, ZeroSecondConclusion L.μ := by
    intro hpr
    obtain ⟨h, k', b, S, T, hvh, hhr, hbL, hbr, hvk, hkh, hS, hT, hNS, hNT, cXS, cYS, cXT, cYT,
      hst, hSn⟩ := hC n F H χ ψ L s t j k hc hmf hcd hw hact hph hjk hA hpr
    have hA2 : span row2 = 2 := by exact_mod_cast span_row2
    exact zero_second_response hl hcd row2_connected hA2 hvh hhr hbL hbr hvk hkh hS hT hNS hNT
      cXS cYS cXT cYT hst hc.1.joint hSn
  rcases hcase with ⟨hδ, hcf⟩ | ⟨-, hpr⟩
  · have hph' : L.μ.HasPhases s t := Or.inr ⟨nonempty_of_mixed L.legal (Or.inr hcd), hph⟩
    have hn : L.μ.E.card < n := by
      have := L.minimal.1.inner_card_lt_of_chartOf L.minimal.2.1
      exact this.trans hc.2.2.2.2.2
    obtain ⟨c, hjY, hkY, hvj, hvk, hvak, hakN, hbk, hvaj, hajN, hbj, hek, hej⟩ := hcf
    obtain ⟨Hk, hk1, hk2, Pk⟩ := mixed_head_packet L.legal hcd hph' hn hδ hjk hkY hvk hvak hakN
      hbk hek
    obtain ⟨Hj, hj1, hj2, Pj⟩ := mixed_head_packet L.legal hcd hph' hn hδ
      (by rw [add_comm]; exact hjk) hjY hvj hvaj hajN hbj hej
    -- the larger head carries the packet
    have key : ∀ (Hh Lc b kk : ℕ) (S T : Diagram), HighHeadPacket L.μ n Hh Lc b kk S T →
        (Hh < L.μ.period.toNat → PrivateMixed L.μ L.δ j k) → ZeroSecondConclusion L.μ := by
      intro Hh Lc b kk S T hpk hpr
      obtain ⟨hLH, hvH, hHN, hbL, hbH, hkL, hkH, hbr, hvk, hbk, hS, hT, hNS, hNT, cXS, cYS, cXT,
        cYT, hst, hSn⟩ := hpk
      rcases lt_trichotomy Hh L.μ.period.toNat with hlt | heq | hgt
      · exact hpriv (hpr hlt)
      · exact absurd heq (head_ne_period hl hcd hLH hvH hHN hS hNS cXS)
      · exact (high_head hl hcd hLH hvH hHN hbL hbH hkL hkH hbr hvk hbk hS hT hNS hNT cXS cYS cXT
          cYT hst hc.1.joint hSn).1 hgt
    rcases le_total Hj Hk with hle | hle
    · obtain ⟨Lc, b, kk, S, T, hp, hpr⟩ := Pk Hj hj1 hj2 (by exact_mod_cast hle)
      exact key Hk Lc b kk S T hp hpr
    · obtain ⟨Lc, b, kk, S, T, hp, hpr⟩ := Pj Hk hk1 hk2 (by exact_mod_cast hle)
      exact key Hj Lc b kk S T hp (fun hr => privateMixed_swap (hpr hr))
  · exact hpriv hpr


/-- **`thm:recognition`**, with the endpoint inputs, the first response and the matched upper pair
all off the main fiber.  Hypotheses: `hΨ`, `hAW`, `hTP`, `hH`, `hM`, `hPS`, `hMFA`, `hHT`. -/
theorem recognition_final (hΨ : OrdinaryMarkCofactorEq)
    (hAW : OrdinaryActiveWeight) (hTP : OrdinaryTerminalPair)
    (hH : LandingHNonzeroInputK) (hM : MixedUpperEndpoint) (hPS : PrincipalStar)
    (hMFA : MixedFirstResponseAOff) (hHT : MixedPrivateChildrenHTOff) : Recognition :=
  recognition_of_inputs_lineCurB periodRigidity lineFinerGcd
    (lineFinerDeck_of_coarse (lineFinerCoarse_of_companion lineRowCompanion_proved)) landingAct
    (ordinaryZeroResponseCur_of_readersLt
      (ordinaryZeroReadersCoreLtCur_of (landingShapesCur_of_HK hH)))
    (emptyZeroResponseCur_of_core (emptyZeroReadersCoreCur_of (landingShapesCur_of_HK hH)))
    (ordinaryActiveExitCur_of_pairsO
      (ordinaryActivePairsCur_of
        (ordinaryFirstResponseCur_of_three hΨ hAW ordinaryClockFree_proved hTP))
      (terminalSignedOff_of_inputs (endpointSpliceScalarOff_of_star hPS hM) hM)
      (ordinaryAmplifiedCur_of (ordinaryTwoCopyPairCur_of hΨ))
      (emptyActivePairsCur_of emptyPSide_proved)
      (emptyAmplifiedCur_of empty_twoCopy_pair_cur)
      (ordinaryZeroResponseCur_of_readersLt
        (ordinaryZeroReadersCoreLtCur_of (landingShapesCur_of_HK hH)))
      (landingShapesCur_of_HK hH) (selfInner_of_two hPS selfInnerReader_proved))
    (selfInner_of_two hPS selfInnerReader_proved)
    (mixedEmptyUpper_of_core (mixedEmptyCore_of_reader mixedEmptyReader_proved))
    (mixedZeroResponseCur_of_core (mixedZeroReadersCoreCur_of (landingShapesCur_of_HK hH)))
    (mixedActiveExit_of_firstResponseAO hMFA (mixedPrivateChildrenAOff_of_halfTurn hHT))

end SkewRibbonRecognition
