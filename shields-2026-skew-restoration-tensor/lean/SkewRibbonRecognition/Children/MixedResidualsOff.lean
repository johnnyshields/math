-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/MixedResidualsOff.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/MixedResidualsOff.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/MixedResidualsOff.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.SecondResponseZeroCtx
import SkewRibbonRecognition.Children.MixedHTFinal
import SkewRibbonRecognition.Children.SplLinePrivateCtx
import SkewRibbonRecognition.Children.RecognitionFinal
import SkewRibbonRecognition.Children.SplMatchedNormalized
import SkewRibbonRecognition.Children.MatchedUpperOfBranch
import SkewRibbonRecognition.Completion.CurrentEqBranch

/-!
# The mixed residual statements off the main fiber

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-native`, `ph:vanishing`,
`ph:intercept-exclusion`, `ph:two-copy-equation`, `ph:CF0`.  Each residual statement of the mixed
branch is restated with `¬ MainFiber H χ` after `BranchCtx`, so that it is not asked at the contexts
where the prescribed fiber holds.  `MixedSecondResponseZeroOff` is proved.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

attribute [local instance] Classical.propDecidable

/-- `MixedRowsOnLine` off the main fiber: the weight line at an active row. -/
def MixedRowsOnLineOff : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) (s t : ℕ)
    (σ : Fin (landingRows L).card) (a b : OutsideG L.μ.E L.μ.width),
    BranchCtx n F H χ ψ L → ¬ MainFiber H χ → L.μ.case = .d → L.μ.HasPhases (s : ℤ) (t : ℤ) →
    listOf (landingColsMix L s t) (landingRows L).card σ = s →
    firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr a) (.inr b) ≠ 0 →
    MixedRowOnLine L s t σ (Sum.inr a)

/-- `MixedSecondResponseZero` off the main fiber: the second response of a private input vanishes. -/
def MixedSecondResponseZeroOff : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) (s t : ℕ)
    (σ : Fin (landingRows L).card) (go : OutsideG L.μ.E L.μ.width),
    BranchCtx n F H χ ψ L → ¬ MainFiber H χ → L.μ.case = .d → HalfTurnPair L → L.μ.HasPhases (s : ℤ) (t : ℤ) →
    listOf (landingColsMix L s t) (landingRows L).card σ = s →
    (L.μ.width : ℤ) < (go.val : ℤ) - L.δ → (go.val : ℤ) - L.δ < L.μ.period →
    (L.μ.width : ℤ) < (go.val : ℤ) → (go.val : ℤ) < L.μ.period →
    fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsMix L s t) (landingRows L).card) σ 2 (.inr go) = 0

/-- `MixedFirstInterceptExcluded` off the main fiber: the first intercept is constant in the clock. -/
def MixedFirstInterceptExcludedOff : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) (s t : ℕ)
    (σ : Fin (landingRows L).card) (go : OutsideG L.μ.E L.μ.width),
    BranchCtx n F H χ ψ L → ¬ MainFiber H χ → L.μ.case = .d → HalfTurnPair L → L.μ.HasPhases (s : ℤ) (t : ℤ) →
    listOf (landingColsMix L s t) (landingRows L).card σ = s →
    (L.μ.width : ℤ) < (go.val : ℤ) - L.δ → (go.val : ℤ) - L.δ < L.μ.period →
    (L.μ.width : ℤ) < (go.val : ℤ) → (go.val : ℤ) < L.μ.period →
    partialField (clockG L s)
      (fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (.inr go)) = 0

/-- `MixedPointCofaceIdentity` off the main fiber: the point identity. -/
def MixedPointCofaceIdentityOff : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) (s t : ℕ)
    (σ : Fin (landingRows L).card) (go : OutsideG L.μ.E L.μ.width),
    BranchCtx n F H χ ψ L → ¬ MainFiber H χ → L.μ.case = .d → HalfTurnPair L → L.μ.HasPhases (s : ℤ) (t : ℤ) →
    listOf (landingColsMix L s t) (landingRows L).card σ = s →
    (L.μ.width : ℤ) < (go.val : ℤ) - L.δ → (go.val : ℤ) - L.δ < L.μ.period →
    (L.μ.width : ℤ) < (go.val : ℤ) → (go.val : ℤ) < L.μ.period →
    fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsMix L s t) (landingRows L).card) σ 2 (.inr go) = 0 →
    partialField (clockG L s)
      (fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (.inr go)) = 0 →
    ∀ (hM2 : 2 ≤ L.M) (p₂ q₂ : CoordPoly L)
      (c0 : AmpCoords L.μ 2 → FractionRing Lambda) (ev : CoordPoly L →+* FractionRing Lambda),
    (∀ i, ev (MvPolynomial.X i) = ampEmbed L hM2 c0 i) →
    (ampGcm L.μ 2 c0 s t).coeff 0 ≠ 0 →
    (∀ m : ℕ, (m : ℤ) ≤ 2 * L.μ.period + L.μ.width →
      PowerSeries.coeff m ((ampPcm L.μ 2 c0 s : PowerSeries (FractionRing Lambda)) *
        (ampGcm L.μ 2 c0 s t : PowerSeries (FractionRing Lambda))⁻¹) = hΛ m) →
    ev q₂ ≠ 0 →
    fineMap L (fineMixedF L t L.μ.period.toNat L.δ
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ 2 (.inr go)) -
      fineMap L (partialField (clockG L s)
        (fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
          (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (.inr go))) *
        PowerSeries.coeff 1 (returnedTail L) =
      algebraMap (CoordPoly L) (CoordField (LandingCoords L)) p₂ /
        algebraMap (CoordPoly L) (CoordField (LandingCoords L)) q₂ →
    MixedRemainderVanishes L.μ t ((go.val : ℤ) - L.δ)
      (toeplitzW (mixedEllAt (pointAlphabetW L (ampEmbed L hM2 c0) s t) L.μ.period.toNat
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ) L.μ.period)
      (ev p₂ / ev q₂)

/-- `PrivateAtActiveNeg` off the main fiber: the `δ < 0` private gate. -/
def PrivateAtActiveNegOff : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) (s t j k : ℤ),
    BranchCtx n F H χ ψ L → ¬ MainFiber H χ → L.μ.case = .d → 0 < L.w → L.δ < 0 → L.μ.IsPhases s t →
    ActiveGGAt L s t j k → PrivateMixed L.μ L.δ j k

set_option maxHeartbeats 12800000 in
-- the contact-data bookkeeping unfolds the landing data repeatedly
theorem mixedSecondResponseZeroOff : MixedSecondResponseZeroOff := by
  intro n F H χ ψ L s t σ go hb hmf hc hHT hph hσ hpr1 hpr2 hg1 hg2
  have hW : L.μ.W.Nonempty := nonempty_of_mixed L.legal (Or.inr hc)
  have nl := mixedListFacts hc hph
  have hσN : natColsMix L s t σ = s := by
    have := nl.hC σ
    rw [hσ] at this
    exact_mod_cast this
  obtain ⟨hs, hr0, hl', hD', -, -⟩ := mixed_private_hyps hc hph σ hσ
  have hB : (fun b => ((natRows L b : ℕ) : ℤ)) = listOf (landingRows L) (landingRows L).card :=
    funext nl.hB
  have hC : (fun c => ((natColsMix L s t c : ℕ) : ℤ)) =
      listOf (landingColsMix L s t) (landingRows L).card := funext nl.hC
  rw [← hB, ← hC] at hl' hD'
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases L.legal hc hph
  have hwl : (L.μ.width : ℤ) < L.μ.period := by
    have := L.legal.2.2.1
    unfold MarkedInner.IsNarrow at this
    omega
  have hper : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hwlt := L.w_lt
  have hN' : (span L.E : ℤ) = (span L.V : ℤ) * L.μ.period + L.μ.width :=
    MarkedInner.span_compose L.connV L.legal
  have hLQ : L.Q = (span L.E : ℤ) - L.w := rfl
  have hMM : (L.M : ℤ) = span L.V := rfl
  have hQM : L.Q = L.M * L.μ.period + L.δ := by rw [hLQ, hN', ← hMM, hδ]; ring
  have hM3 : 3 ≤ L.M := L.span_ge
  have hQnn : 0 ≤ L.Q := by
    have : (3 : ℤ) ≤ L.M := by exact_mod_cast hM3
    nlinarith
  have hQc : (((L.Q).toNat : ℕ) : ℤ) = L.Q := Int.toNat_of_nonneg hQnn
  obtain ⟨hBlt, -⟩ := mixed_flags_of_lists hc hph (r := L.μ.period.toNat) (v := L.μ.width) hper rfl
    (natRows L) (natColsMix L s t) nl.hρ nl.hκ
  set τ : ℕ := if (s : ℤ) < L.δ then 1 else 0 with hτdef
  have hτ : τ ≤ 1 := by simp only [hτdef]; split_ifs <;> omega
  have hβz : 0 ≤ (s : ℤ) - L.δ + τ * L.μ.period := by
    simp only [hτdef]; split_ifs <;> push_cast <;> omega
  have hβlt : (s : ℤ) - L.δ + τ * L.μ.period < L.μ.period := by
    simp only [hτdef]; split_ifs <;> push_cast <;> omega
  set β : ℕ := ((s : ℤ) - L.δ + τ * L.μ.period).toNat with hβdef
  have hβc : (β : ℤ) = (s : ℤ) - L.δ + τ * L.μ.period := Int.toNat_of_nonneg hβz
  have hβ : β < L.μ.period.toNat := by omega
  have hQβ : (L.Q).toNat + β = (L.M + τ) * L.μ.period.toNat + s := by
    have : (((L.Q).toNat + β : ℕ) : ℤ) = (((L.M + τ) * L.μ.period.toNat + s : ℕ) : ℤ) := by
      push_cast
      rw [hQc, hβc, hper, hQM]; ring
    exact_mod_cast this
  have hBβ : ∀ b, ((natRows L b : ℕ) : ℤ) - β < (L.μ.period.toNat : ℤ) := fun b => by
    have := hBlt b
    omega
  have hmix : L.μ.case.IsMixed := by rw [hc]; exact Or.inr rfl
  have hAct := activationStatement_of_matched_normalized (matchedUpper_of_branch hb hmf)
  have hM := hAct.2.1
  have hcurE := hAct.1
  have hg0 : ((go.val.toNat : ℕ) : ℤ) = go.val := Int.toNat_of_nonneg (by omega)
  have hlo : ∀ b, natRows L b ≤ L.μ.width ↔ natColsMix L s t b ≤ L.μ.width := fun b => by
    have := nl.hlo b; omega
  have hBβ' : ∀ b', ((natRows L b' : ℕ) : ℤ) - (((go.val.toNat : ℤ) - L.δ).toNat : ℕ) <
      (L.μ.period.toNat : ℤ) := by
    intro b'
    have := hBlt b'
    have h0 : (0 : ℤ) ≤ ((((go.val.toNat : ℤ) - L.δ).toNat : ℕ) : ℤ) := by positivity
    omega
  have hok : ∀ a, 1 ≤ a → a ≤ L.M - 1 → MixedWaveOK L.M L.μ.period.toNat L.μ.width s t
      (natRows L) (natColsMix L s t) false ((L.M - a) * L.μ.period.toNat + go.val.toNat) := by
    intro a h1 h2
    have := mixedWaveOK_of_input hM hph hc hper rfl (natRows L) (natColsMix L s t) nl.hρ nl.hκ
      hlo a (by omega) (Sum.inr go)
    simpa [inKind, inPos] using this
  have hGi : ∀ e e' : ℕ, ∃ Ginv : PowerSeries (WaveRing (CoordField (LandingCoords L))),
      Ginv * waveGK ((landingBaseG L s t : Polynomial (CoordField (LandingCoords L))) :
        PowerSeries (CoordField (LandingCoords L))) false false e e' = 1 :=
    fun e e' => exists_waveGK_inv _ (landingBaseGinv s t) (landingBaseGinv_mul s t) false false e e'
  choose Ginv hGinv using hGi
  have hF2 : ∀ o j, partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat L.δ (fun b => ((natRows L b : ℕ) : ℤ))
        (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ 2 o) = 0 := fun o j => by
    rw [hB, hC]
    exact fineMixed_outside_zero_of_block hb hcurE hc hph σ hσ (m := 2) le_rfl (by omega) o j
  have hF3 : ∀ o j, partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat L.δ (fun b => ((natRows L b : ℕ) : ℤ))
        (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ 3 o) = 0 := fun o j => by
    rw [hB, hC]
    exact fineMixed_outside_zero_of_block hb hcurE hc hph σ hσ (m := 3) (by omega) (by omega) o j
  have key := private_second_response_zero (L := L) hM hcurE hc hHT hph σ hσN hper rfl
    (L.Q).toNat β τ hQc hβ hτ hQβ go (by omega) (by omega) hok (by omega) (by omega)
    (fun a => Ginv _ _) (fun a h1 h2 => hGinv _ _) hmix hs hr0 hl' hD' hBβ hBβ'
    (fun o ho => hin_landing o ho) (mixed_lowP_mate hc hph) (mixed_lowG_mate hc hph) (by omega)
    hF2 hF3
  rw [← hB, ← hC]
  exact key



theorem mixedRowsOnLineOff_of_all (h : MixedRowsOnLine) : MixedRowsOnLineOff :=
  fun n F H χ ψ L s t σ a b hb _ => h n F H χ ψ L s t σ a b hb

theorem mixedFirstInterceptExcludedOff_of_all (h : MixedFirstInterceptExcluded) :
    MixedFirstInterceptExcludedOff :=
  fun n F H χ ψ L s t σ go hb _ => h n F H χ ψ L s t σ go hb

theorem mixedPointCofaceIdentityOff_of_all (h : MixedPointCofaceIdentity) :
    MixedPointCofaceIdentityOff :=
  fun n F H χ ψ L s t σ go hb _ => h n F H χ ψ L s t σ go hb

theorem privateAtActiveNegOff_of_all (h : PrivateAtActiveNeg) : PrivateAtActiveNegOff :=
  fun n F H χ ψ L s t j k hb _ => h n F H χ ψ L s t j k hb

end SkewRibbonRecognition
