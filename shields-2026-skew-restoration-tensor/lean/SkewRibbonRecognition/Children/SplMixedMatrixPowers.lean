-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/SplMixedMatrixPowers.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/SplMixedMatrixPowers.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/SplMixedMatrixPowers.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.SplMatrixPowersOutcome
import SkewRibbonRecognition.Children.MixedPrivateGate
import SkewRibbonRecognition.Children.SplLandingProfile
import SkewRibbonRecognition.Cofaces.ToepMixedConv
import SkewRibbonRecognition.Cofaces.ToepMixedHyps
import SkewRibbonRecognition.Cofaces.MatrixPowersOutcome
import SkewRibbonRecognition.Cofaces.MatrixPowersChain
import SkewRibbonRecognition.Completion.MixedHalfTurn

/-!
# The flag outcome of `ph:matrix-powers` at an active private mixed pair

`mixedMatrixPowersOutcome_private_of_line`: given the weight line (`MixedActiveOnLine`), the current
equality and the mate implications at the branch, an active mixed `GG` pair with the private gate
`PrivateMixed` gives `MatrixPowersOutcome L`.  The proof instantiates `matrixPowersOutcome_of_line`
at the active pair `(a, b)`; the contact data is derived: `Q = (L.Q).toNat`,
`τ = [s < δ]`, `β = (s - δ + τ r).toNat`.  `MixedMatrixPowers` itself carries no `PrivateMixed`
hypothesis, so it is not derived here.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

attribute [local instance] Classical.propDecidable

-- the proof instantiates a theorem with about forty hypotheses; elaboration exceeds the default
set_option maxHeartbeats 12800000 in
theorem mixedMatrixPowersOutcome_private_of_line
    (hMates : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
      BranchCtx n F H χ ψ L → Mates L.E L.w L.Q)
    (hCur : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
      BranchCtx n F H χ ψ L → CurrentEq L)
    (hLine : MixedActiveOnLine)
    (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) (s t j k : ℤ)
    (hb : BranchCtx n F H χ ψ L) (hc : L.μ.case = .d) (hw : 0 < L.w)
    (hph0 : L.μ.IsPhases s t)
    (hjk : j + k = L.μ.period + s + t + L.δ) (hAct : ActiveGGAt L s t j k)
    (hPriv : PrivateMixed L.μ L.δ j k) : MatrixPowersOutcome L := by
  have hline := hLine n F H χ ψ L hb hc s t j k hAct
  obtain ⟨hs1, hss, ht0, htv, -, -⟩ := id hph0
  lift s to ℕ using (by omega)
  lift t to ℕ using ht0
  have hW : L.μ.W.Nonempty := nonempty_of_mixed L.legal (Or.inr hc)
  have hph : L.μ.HasPhases (s : ℤ) (t : ℤ) := Or.inr ⟨hW, hph0⟩
  have nl := mixedListFacts hc hph
  obtain ⟨σ, hσ, a, b', ha, hb', hne0⟩ := hAct
  simp only [Int.toNat_natCast] at hσ hne0
  have hσN : natColsMix L s t σ = s := by
    have := nl.hC σ
    rw [hσ] at this
    exact_mod_cast this
  obtain ⟨hj, hk, hjδ, hkδ, hjr, hkr, hjδr, hkδr⟩ := hPriv
  subst ha hb'
  obtain ⟨hs, hr0, hl', hD', -, -⟩ := mixed_private_hyps hc hph σ hσ
  have hB : (fun b => ((natRows L b : ℕ) : ℤ)) = listOf (landingRows L) (landingRows L).card :=
    funext nl.hB
  have hC : (fun c => ((natColsMix L s t c : ℕ) : ℤ)) =
      listOf (landingColsMix L s t) (landingRows L).card := funext nl.hC
  rw [← hB, ← hC] at hl' hD'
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
  have hQnn : 0 ≤ L.Q := by
    have : (3 : ℤ) ≤ L.M := by exact_mod_cast L.span_ge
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
  have hne := active_hent hc hph σ hσ a b' hne0
  obtain ⟨t0, hdet⟩ := exists_hN (L := L) s (cellProfile L.V).2
  rw [span_betaDiagramOf, span_profile_xi L] at hdet
  simp only [Int.toNat_natCast] at hdet
  have hM3 : 3 ≤ L.M := L.span_ge
  exact matrixPowersOutcome_of_line hb (hMates n F H χ ψ L hb) (hCur n F H χ ψ L hb) hc hM3 hph hph0 σ
    hσN hper rfl (L.Q).toNat β τ hQc hβ hτ hQβ a b' (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) hmix hs hr0 hl' hD' hBβ hne
    (by simpa using hline) t0 hdet

/-- **The private gate at the active pair.**  The one named residual of the chain below. -/
def PrivateAtActive : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) (s t j k : ℤ),
    BranchCtx n F H χ ψ L → L.μ.case = .d → 0 < L.w → landingAct L → L.μ.IsPhases s t →
    j + k = L.μ.period + s + t + L.δ → ActiveGGAt L s t j k → PrivateMixed L.μ L.δ j k

/-- **The private gate at `δ < 0`**, from the line and `MixedGateBig`. -/
theorem privateMixed_neg_of_gate (hLine : MixedActiveOnLine) (hBig : MixedGateBig)
    (hSh : LandingShapesCur)
    (hSk : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
      CurrentEq L → L.μ.case = .d → ∀ s t : ℤ, L.μ.IsPhases s t → MixedSkewGG L s t)
    (hCur : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
      BranchCtx n F H χ ψ L → CurrentEq L)
    (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) (s t j k : ℤ)
    (hb : BranchCtx n F H χ ψ L) (hc : L.μ.case = .d) (hw : 0 < L.w) (hδ : L.δ < 0)
    (hph : L.μ.IsPhases s t) (hjk : j + k = L.μ.period + s + t + L.δ)
    (hAct : ActiveGGAt L s t j k) : PrivateMixed L.μ L.δ j k := by
  by_cases hst : s + t ≤ (L.μ.width : ℤ)
  · exact privateMixed_of_activeGG hδ hAct hjk hst
  · have hcur := hCur n F H χ ψ L hb
    exact hBig n F H χ ψ L hb hcur hc hw hδ s t j k hph
      (fun σ' hσ' => hSh.mixedShape n F H χ ψ L hb hcur hc hw s t hph σ' hσ')
      (hSk n F H χ ψ L hb hcur hc s t hph) hAct hjk (by omega)

/-- **`MixedMatrixPowers`, conditional on the weight line and the private gate.** -/
theorem mixedMatrixPowers_of_line
    (hAc : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
      BranchCtx n F H χ ψ L → ActivationStatement L)
    (hLine : MixedActiveOnLine) (hPriv : PrivateAtActive) : MixedMatrixPowers := by
  refine mixedMatrixPowers_of_outcome ?_
  intro n F H χ ψ L s t j k hb hc hw hact hph0 hjk hAct
  exact mixedMatrixPowersOutcome_private_of_line
    (fun n F H χ ψ L hb => (hAc n F H χ ψ L hb).2.1)
    (fun n F H χ ψ L hb => (hAc n F H χ ψ L hb).1) hLine n F H χ ψ L s t j k hb hc hw hph0 hjk hAct
    (hPriv n F H χ ψ L s t j k hb hc hw hact hph0 hjk hAct)

/-- **`MixedMatrixPowers` at a private active pair.**  This is all that
`mixedPrivateChildrenA_of_halfTurn` consumes: its context already carries `PrivateMixed`. -/
def MixedMatrixPowersPrivate : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) (s t j k : ℤ),
    BranchCtx n F H χ ψ L → L.μ.case = .d → 0 < L.w → landingAct L → L.μ.IsPhases s t →
    j + k = L.μ.period + s + t + L.δ → ActiveGGAt L s t j k → PrivateMixed L.μ L.δ j k →
    HalfTurnPair L

/-- **`MixedMatrixPowersPrivate`, conditional only on the activation statement and the weight
line.** -/
theorem mixedMatrixPowersPrivate_of_line
    (hAc : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
      BranchCtx n F H χ ψ L → ActivationStatement L)
    (hLine : MixedActiveOnLine) : MixedMatrixPowersPrivate := by
  intro n F H χ ψ L s t j k hb hc hw hact hph0 hjk hAct hpriv
  exact matrixPowers_conclusion L
    (mixedMatrixPowersOutcome_private_of_line
      (fun n F H χ ψ L hb => (hAc n F H χ ψ L hb).2.1)
      (fun n F H χ ψ L hb => (hAc n F H χ ψ L hb).1) hLine n F H χ ψ L s t j k hb hc hw hph0
      hjk hAct hpriv)
    |> fun ⟨t', ht⟩ => ⟨t', ht⟩

/-- `mixedPrivateChildrenA_of_halfTurn` with the private-pair form of `MixedMatrixPowers`. -/
theorem mixedPrivateChildrenA_of_halfTurn_private (hHT : MixedPrivateChildrenHT)
    (hMP : MixedMatrixPowersPrivate) : MixedPrivateChildrenA := by
  intro n F H χ ψ L s t j k hb hc hw hact hph hjk hAct hpriv
  exact hHT n F H χ ψ L s t j k hb hc hw hact hph hjk hAct hpriv
    (hMP n F H χ ψ L s t j k hb hc hw hact hph hjk hAct hpriv)

end SkewRibbonRecognition
