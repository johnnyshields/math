-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OrdPinFinal2.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OrdPinFinal2.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OrdPinFinal2.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.OrdPinFinal
import SkewRibbonRecognition.Completion.OrdPinUpper
import SkewRibbonRecognition.Completion.OrdPinUpperDual

/-!
# The opposite duality from three nonvanishing inputs

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`, `ph:gradient`: the two
outside-freeness inputs are theorems, so the neutral entry inputs reduce to `hR`, `hcf0`, `hcf`.

* `NeutralEntryInputs'`, `neutralEntryInputs_of`, `landingBranchIInput_of_inputs'`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- The inputs of the neutral entry identity: `hR`, `hcf0` (in `DualDetInputs`) and `hcf`. -/
structure NeutralEntryInputs' {L : LandingData} (hW : L.μ.W.Nonempty) (s t : ℕ) : Prop
    extends DualDetInputs hW s t where
  hcf : cfK (neutralAlphabet L s t) (cellProfile L.μ.E).2 ((L.μ.period : ℤ) + s) ≠ 0

theorem neutralEntryInputs_of {L : LandingData} (hW : L.μ.W.Nonempty) {s t : ℕ}
    (hca : L.μ.case = .a) (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (h : NeutralEntryInputs' hW s t) :
    NeutralEntryInputs hW s t :=
  { toDualDetInputs := h.toDualDetInputs
    hcf := h.hcf
    upper := upperCoframeOutsideFree hW hca hph h.toDualDetInputs
    upperDual := upperDualCoframeOutsideFree hW hca hph h.toDualDetInputs }

theorem landingBranchIInput_of_inputs'
    (hcurA : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
      CurrentEq L → ∀ hW : L.μ.W.Nonempty, CurrentEq (L.anti hW))
    (hHKe : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
      CurrentEq L → ∀ s t : ℕ, L.μ.case = .a → ¬ L.μ.W.Nonempty → L.μ.HasPhases (s : ℤ) (t : ℤ) →
      ¬ LineTail.LandingAllKZero L s → LandingHNonzero L s)
    (hin : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
      CurrentEq L → ∀ (hW : L.μ.W.Nonempty) (s t : ℕ), L.μ.case = .a →
      L.μ.IsPhases (s : ℤ) (t : ℤ) → NeutralEntryInputs' hW s t)
    (hshift : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
      CurrentEq L → ∀ (hW : L.μ.W.Nonempty) (s t : ℕ), L.μ.case = .a →
      L.μ.IsPhases (s : ℤ) (t : ℤ) → ∀ (σ : Fin (landingRows L).card),
      ∃ σ' : Fin (landingRows (L.anti hW)).card,
        ShiftFreeEntries L s t σ ∧ ShiftFreeEntries (L.anti hW) t s σ') :
    LandingBranchIInput :=
  landingBranchIInput_of_inputs hcurA hHKe
    (fun n F H χ ψ L hb hcur hW s t hca hph =>
      neutralEntryInputs_of hW hca hph (hin n F H χ ψ L hb hcur hW s t hca hph)) hshift

end SkewRibbonRecognition
