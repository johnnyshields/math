-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OrdPinFinal.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OrdPinFinal.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OrdPinFinal.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.OrdPinEntry7
import SkewRibbonRecognition.Completion.HnzBranch
import SkewRibbonRecognition.Completion.HnzNonHalf
import SkewRibbonRecognition.Completion.CaseBGGBranch
import SkewRibbonRecognition.Completion.CurrentEqAnti
import SkewRibbonRecognition.Completion.DualFlagsLanding

/-!
# The opposite duality of the antitranspose, from the named inputs

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`, `ph:gradient`: composes the
reduction to the neutral chart with the neutral entry identity.

* `oppositeDualityAnti_final`.

Hypotheses: `NeutralEntryInputs`, `ShiftFreeEntries` for `L` and for `L.anti`, and the phase facts.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

theorem oppositeDualityAnti_final {L : LandingData} (hW : L.μ.W.Nonempty) {s t : ℕ}
    (hca : L.μ.case = .a) (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (hin : NeutralEntryInputs hW s t)
    (σ : Fin (landingRows L).card) (σ' : Fin (landingRows (L.anti hW)).card)
    (hL : ShiftFreeEntries L s t σ) (hA : ShiftFreeEntries (L.anti hW) t s σ') :
    OppositeDualityAnti L hW s t t s σ σ' (phiAnti hW s t) :=
  oppositeDualityAnti_of_neutral L hW (neutralOppositeDuality_of_inputs hW hca hph hin σ σ') hL hA

open SkewGluing.FoldSupplied in
/-- **`LandingBranchI` of a non-main-fiber ordinary landing, from the named inputs.** -/
theorem landingBranchI_of_inputs {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L) (hW : L.μ.W.Nonempty)
    (hcurA : CurrentEq (L.anti hW)) {s t : ℕ} (hca : L.μ.case = .a)
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (hin : NeutralEntryInputs hW s t)
    (σ : Fin (landingRows L).card) (σ' : Fin (landingRows (L.anti hW)).card)
    (hL : ShiftFreeEntries L s t σ) (hA : ShiftFreeEntries (L.anti hW) t s σ') :
    LandingBranchI L s t σ := by
  obtain ⟨hc', hph', hW', -⟩ := anti_facts hW hca hph
  exact landingBranchI_of_opposite_anti
    (emptyBaselineHyp_of_current (originalMark_of_branch hb) hcur hca (Or.inr ⟨hW, hph⟩))
    hW σ σ' (phiAnti hW s t) (oppositeDualityAnti_final hW hca hph hin σ σ' hL hA)
    (landingGG_zero_of_current_anti hb hW hcurA hc' hph' σ')

/-- `CurrentEq (L.anti)` from `¬ MainFiber`, the form in which it is available at an endpoint. -/
theorem currentEq_anti_of_not_mainFiber {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    (hb : BranchCtx n F H χ ψ L) (hmf : ¬ MainFiber H χ) (hW : L.μ.W.Nonempty) :
    CurrentEq (L.anti hW) := currentEq_anti_of_branch hb hmf hW

/-- **`LandingBranchIInput` from the named inputs.**  The hypotheses are the residual list: the
branch is not the main fiber, `LandingHNonzero` holds at the empty-`W` landings with some `K_a ≠ 0` (the empty-`W` restriction of
`LandingHNonzeroInputK`), and for a nonempty `W`
the neutral entry inputs and the two shift-freeness statements hold. -/
theorem landingBranchIInput_of_inputs
    (hcurA : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
      CurrentEq L → ∀ hW : L.μ.W.Nonempty, CurrentEq (L.anti hW))
    (hHKe : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
      CurrentEq L → ∀ s t : ℕ, L.μ.case = .a → ¬ L.μ.W.Nonempty → L.μ.HasPhases (s : ℤ) (t : ℤ) →
      ¬ LineTail.LandingAllKZero L s → LandingHNonzero L s)
    (hin : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
      CurrentEq L → ∀ (hW : L.μ.W.Nonempty) (s t : ℕ), L.μ.case = .a →
      L.μ.IsPhases (s : ℤ) (t : ℤ) → NeutralEntryInputs hW s t)
    (hshift : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
      CurrentEq L → ∀ (hW : L.μ.W.Nonempty) (s t : ℕ), L.μ.case = .a →
      L.μ.IsPhases (s : ℤ) (t : ℤ) → ∀ (σ : Fin (landingRows L).card),
      ∃ σ' : Fin (landingRows (L.anti hW)).card,
        ShiftFreeEntries L s t σ ∧ ShiftFreeEntries (L.anti hW) t s σ') :
    LandingBranchIInput := by
  intro n F H χ ψ L hb hcur s t hca hph σ
  by_cases hW : L.μ.W.Nonempty
  · have hph' : L.μ.IsPhases (s : ℤ) (t : ℤ) := by
      rcases hph with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd hW (by rw [h]; simp)
      · exact h
    obtain ⟨σ', hL, hA⟩ := hshift n F H χ ψ L hb hcur hW s t hca hph' σ
    exact landingBranchI_of_inputs hb hcur hW (hcurA n F H χ ψ L hb hcur hW) hca hph'
      (hin n F H χ ψ L hb hcur hW s t hca hph') σ σ' hL hA
  · exact landingBranchI_of_branch_HK hb hcur hca hph σ (hHKe n F H χ ψ L hb hcur s t hca hW hph)

end SkewRibbonRecognition
