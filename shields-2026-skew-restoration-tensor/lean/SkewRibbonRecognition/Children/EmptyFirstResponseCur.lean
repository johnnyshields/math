-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/EmptyFirstResponseCur.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/EmptyFirstResponseCur.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/EmptyFirstResponseCur.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ActiveRelationBranchH
import SkewRibbonRecognition.Cofaces.EmptyToepSecond
import SkewRibbonRecognition.Cofaces.TwoCopyPairHelpers
import SkewRibbonRecognition.Completion.RecognitionCurHO
import SkewRibbonRecognition.Completion.ToepRecognitionCurE
import SkewRibbonRecognition.Cofaces.EmptyToepPair
import SkewRibbonRecognition.Children.TwoCopyPairProof

/-!
# The first response at an empty finer, reduced to its `P`-side

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:first-response`, `ph:coface-data`, empty
finer: at a branch with the current equality and the pure `PG` shape, an active entry `A_{pg} = q`
gives the weight line `p + g = r - w`, the private target `p - δ ∈ X_J`, the column `g` of `J` and
the column `N_J - (p - δ)` of `J*` with `G*(r - p + δ) = -q G(g)`.  What remains is the `P`-side:
`EmptyPSide`, that `p ∉ X_{J*}` and `P*_p = -q P_p`.

* `EmptyPSide`, `EmptyActivePairsCur`, `emptyActivePairsCur_of`.
* `ordinaryActiveExitCur_of_pairs'`, `recognition_combined_curG`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewRibbonPeriod

/-- **The `P`-side at an active empty entry**: the numerator row `p` is not a row of `J*`, and
`P*_p = -A_{pg} P_p`. -/
def EmptyPSide : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    CurrentEq L → L.μ.W = ∅ → ∀ (σ : Fin (landingRows L).card), OrdinaryShape L 0 0 σ →
    ∀ (p : OutsideP L.μ.E L.μ.width) (g : OutsideG L.μ.E L.μ.width) (q : ℚ),
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L 0 0 σ) (.inl p) (.inr g) =
        (q : CoordField (LandingCoords L)) → q ≠ 0 →
      (∀ x, (cellProfile L.μ.rotate.E).2.xi x ≠ p.val) ∧
        cofaceP (cellProfile L.μ.rotate.E).2 p.val =
          -(q : FractionRing Lambda) * cofaceP (cellProfile L.μ.E).2 p.val

/-- **`EmptyFirstResponse`** at landings with the current equality and the pure `PG` shape. -/
def EmptyActivePairsCur : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    CurrentEq L → (∀ σ, OrdinaryShape L 0 0 σ) → L.μ.W = ∅ → landingAct L →
    ∃ (jk : Fin (cellProfile L.μ.E).1) (jk' : Fin (cellProfile L.μ.rotate.E).1) (i : ℤ),
      properCols (cellProfile L.μ.rotate.E).2 jk' = properCols (cellProfile L.μ.E).2 jk ∧
      0 < i ∧ 0 < properCols (cellProfile L.μ.E).2 jk ∧
      (∀ x, (cellProfile L.μ.E).2.xi x ≠ i) ∧ (∀ x, (cellProfile L.μ.rotate.E).2.xi x ≠ i) ∧
      (∃ σ : ℚ,
        cofaceG (cellProfile L.μ.rotate.E).2 jk' =
          (σ : FractionRing Lambda) * cofaceG (cellProfile L.μ.E).2 jk ∧
        cofaceP (cellProfile L.μ.rotate.E).2 i =
          (σ : FractionRing Lambda) * cofaceP (cellProfile L.μ.E).2 i) ∧
      i + properCols (cellProfile L.μ.E).2 jk = L.μ.period - L.w

theorem emptyActivePairsCur_of (hP : EmptyPSide) : EmptyActivePairsCur := by
  classical
  intro n F H χ ψ L hb hcur hsh hW hact
  obtain ⟨s, t, hph, hact⟩ := hact
  have hs0 : s = 0 ∧ t = 0 := by
    rcases hph with ⟨-, hs, ht⟩ | ⟨hWn, -⟩
    · exact ⟨hs, ht⟩
    · exact absurd hW (Finset.nonempty_iff_ne_empty.mp hWn)
  obtain ⟨rfl, rfl⟩ := hs0
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  have hca := (show L.μ.IsLegalEmpty from ⟨hl, hW⟩).case_a
  have hmix : ¬ L.μ.case.IsMixed := by rw [hca]; simp [AttachCase.IsMixed]
  rw [if_neg hmix] at hact
  obtain ⟨σ0, p, g, hne⟩ := hact
  have hne' : firstMatrix (landingPC L) (landingGC L) (landingF₁ L 0 0 σ0) (.inl p) (.inr g) ≠ 0 :=
    hne
  have hph' : L.μ.HasPhases ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ) := emptyPhases (L := L) hW
  have hw0 := emptyWidth (L := L) hW
  have hsp := emptySpan (L := L) hca hW
  have hN : (cellProfile L.μ.E).2.xi 0 = L.μ.period := by
    rw [← Comparison.span_eq_xi_zero hJ]; exact hsp
  obtain ⟨hp0, hpX, hpN, jk, hjk, hg0⟩ := empty_active_index hW p g
  have hline := active_line_branchH hb hcur hca hph' σ0 p g hne'
  obtain ⟨hr1, -⟩ := period_span hl
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hpz : ((p.val.toNat : ℕ) : ℤ) = p.val := Int.toNat_of_nonneg (by omega)
  have hgz : ((g.val.toNat : ℕ) : ℤ) = g.val := Int.toNat_of_nonneg (by omega)
  have hδ : L.δ = -(L.w : ℤ) := by unfold LandingData.δ; rw [hw0]; simp
  have hline' : p.val + g.val = L.μ.period + L.δ := by
    rw [hrz, hpz, hgz] at hline; simp only [Nat.cast_zero] at hline; omega
  have hw : (0 : ℤ) ≤ L.w := by positivity
  have hwz : (L.μ.width : ℤ) = 0 := by rw [hw0]; rfl
  have hb1 : (L.μ.width : ℤ) < p.val - L.δ := by omega
  have hb2 : p.val - L.δ < L.μ.period := by omega
  have hxX := active_target_memH hca hph' σ0 p g hb1 hb2 hne'
  obtain ⟨q, hq, hrel⟩ := active_relation_branchH hb hcur hca hph' σ0 (hsh σ0) p g hb1 hb2 hxX hne'
  have hq0 : q ≠ 0 := by
    intro h; rw [h] at hq; exact hne' (by rw [hq]; simp)
  obtain ⟨hPX, hPP⟩ := hP n F H χ ψ L hb hcur hW σ0 (hsh σ0) p g q hq hq0
  set P := (cellProfile L.μ.E).2 with hP'
  have hcf1 : cfK hΛ P (L.μ.period + ((0 : ℕ) : ℤ)) = 1 := by
    rw [show L.μ.period + ((0 : ℕ) : ℤ) = P.xi 0 by rw [hN]; simp, cfK_xi_zero]
  have hgf1 : gfullK hΛ P ((0 : ℕ) : ℤ) = 1 := by
    rw [show ((0 : ℕ) : ℤ) = 0 from rfl, gfullK_zero]
  rw [hcf1, hgf1, mul_one, mul_one] at hrel
  -- the column of `J` and the column of `J*`
  have hGg : cofaceG P jk = gfullK hΛ P g.val := by
    rw [← hjk]; simp only [properCols]; rw [gfullK_castSucc, cofaceGK_hΛ_eq]
  obtain ⟨m, hm⟩ := Endpoints.mem_betaX_iff.mp hxX
  have hm0 : m ≠ 0 := by
    rintro rfl
    have : P.xi 0 = p.val - L.δ := hm
    omega
  obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hm0
  have hjc : properCols P.rotate k.rev = P.xi 0 - (p.val - L.δ) := by
    simp only [properCols]
    rw [Profile.zeta_rotate, Fin.rev_castSucc, Fin.rev_rev, hm]
  have hL : cfK hΛ P (p.val - L.δ) = cofaceG P.rotate k.rev := by
    rw [← hm, cfK_xi_succ, cofaceGK_hΛ_eq]
  obtain ⟨jk', hjk'1, hjk'2⟩ : ∃ jk' : Fin (cellProfile L.μ.rotate.E).1,
      properCols (cellProfile L.μ.rotate.E).2 jk' = properCols P.rotate k.rev ∧
      cofaceG (cellProfile L.μ.rotate.E).2 jk' = cofaceG P.rotate k.rev := rot_col_bwd hJ k.rev
  refine ⟨jk, jk', p.val, ?_, hp0, by omega, hpX, hPX, ⟨-(q : ℚ), ?_, ?_⟩, by omega⟩
  · rw [hjk'1, hjc, hjk, hN]; omega
  · rw [hjk'2, ← hL]
    have : cfK hΛ P (p.val - L.δ) = -(q : FractionRing Lambda) * gfullK hΛ P g.val := by
      linear_combination -hrel
    rw [this, ← hGg]; push_cast; ring
  · rw [hPP]; push_cast; ring

/-- The empty branch of `ordinaryActiveExitCur_of_pairs`, with the pairs at landings with the
current equality. -/
theorem emptyActiveExit_Cur' (hP : EmptyActivePairsCur) (hE : EmptyAmplifiedCur)
    (hSh : LandingShapesCur) {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    (hc : BranchCtx n F H χ ψ L) (hcurE : CurrentEq L) (hW : L.μ.W = ∅)
    (hact : landingAct L) : Reflection L ∨ ImprovingChart L := by
  obtain ⟨jk, jk', i, hjk', hi0, hj0, hine, hine', hσ, hw⟩ :=
    hP n F H χ ψ L hc hcurE (hSh.emptyShape n F H χ ψ L hc hcurE hW) hW hact
  obtain ⟨hi, hj⟩ := active_private_empty (Int.natCast_nonneg L.w) hi0 hj0 hw
  obtain ⟨σ, hG, hPP⟩ := hσ
  exact hE n F H χ ψ L jk jk' i hc hcurE (hSh.emptyShape n F H χ ψ L hc hcurE hW) hW hjk' hine
    hine' ⟨σ, sign_of_cofaceG _ _ _ _ hG, hG, hPP⟩ hi0 hj0 hi hj hw

theorem ordinaryActiveExitCur_of_pairs' (hP : OrdinaryActivePairs) (hT : TerminalSigned)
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
      ordinaryActiveExit_caseA_Cur hP hT hO hSh hc hcurE hW hca hact
  cases hcase : L.μ.case with
  | a => exact Or.inr (ordinaryActiveExit_caseA_Cur hP hT hO hSh hc hcurE hWn hcase hact)
  | b =>
    exact Or.inl (ordinaryCaseB (mainFiber_caseACurB landingAct hZ hA hS) n F H χ ψ L hc hWn hcase)
  | c => exact absurd (by rw [hcase]; exact Or.inl rfl) hmix
  | d => exact absurd (by rw [hcase]; exact Or.inr rfl) hmix

/-- **`thm:recognition`** with the empty first response reduced to its `P`-side. -/
theorem recognition_combined_curG (hPs : EmptyPSide) (hH : LandingHNonzeroInputK)
    (hOF : OrdinaryFirstResponse) (hS : EndpointSpliceScalar) (hM : MixedUpperEndpoint)
    (hO : OrdinaryAmplifiedCur) (hPS : PrincipalStar)
    (hMFA : MixedFirstResponseA) (hMCA : MixedPrivateChildrenA) : Recognition :=
  recognition_of_inputs_lineCurB periodRigidity lineFinerGcd
    (lineFinerDeck_of_coarse (lineFinerCoarse_of_companion lineRowCompanion_proved)) landingAct
    (ordinaryZeroResponseCur_of_readersLt
      (ordinaryZeroReadersCoreLtCur_of (landingShapesCur_of_HK hH)))
    (emptyZeroResponseCur_of_core (emptyZeroReadersCoreCur_of (landingShapesCur_of_HK hH)))
    (ordinaryActiveExitCur_of_pairs' (ordinaryActivePairs_of_firstResponse hOF)
      (terminalSigned_of_inputs hS hM) hO (emptyActivePairsCur_of hPs)
      (emptyAmplifiedCur_of empty_twoCopy_pair_cur)
      (ordinaryZeroResponseCur_of_readersLt
        (ordinaryZeroReadersCoreLtCur_of (landingShapesCur_of_HK hH)))
      (landingShapesCur_of_HK hH) (selfInner_of_two hPS selfInnerReader_proved))
    (selfInner_of_two hPS selfInnerReader_proved)
    (mixedEmptyUpper_of_core (mixedEmptyCore_of_reader mixedEmptyReader_proved))
    (mixedZeroResponseCur_of_core (mixedZeroReadersCoreCur_of (landingShapesCur_of_HK hH)))
    (mixedActiveExit_of_firstResponseA hMFA hMCA)

/-- **`thm:recognition`** with the ordinary two-copy equation proved (from `Ψ`) and the empty first
response reduced to its `P`-side. -/
theorem recognition_combined_curH (hΨ : OrdinaryMarkCofactorEq) (hPs : EmptyPSide)
    (hH : LandingHNonzeroInputK) (hOF : OrdinaryFirstResponse) (hS : EndpointSpliceScalar)
    (hM : MixedUpperEndpoint) (hPS : PrincipalStar)
    (hMFA : MixedFirstResponseA) (hMCA : MixedPrivateChildrenA) : Recognition :=
  recognition_combined_curG hPs hH hOF hS hM (ordinaryAmplifiedCur_of (ordinaryTwoCopyPairCur_of hΨ))
    hPS hMFA hMCA

end SkewRibbonRecognition
