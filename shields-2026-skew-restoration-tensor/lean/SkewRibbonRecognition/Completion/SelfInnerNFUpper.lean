-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SelfInnerNFUpper.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SelfInnerNFUpper.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SelfInnerNFUpper.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SelfInnerNF
import SkewRibbonRecognition.Completion.GlobalScalarBranch

/-!
# `SelfInnerActivationBr` from the ordinary upper of a self-reflecting finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`: "The half-turn fixing `J` takes
`W_ω` to `W_ω + d` ... the two attachments are of the same kind: every narrow upper is ordinary."

`ReflectionUpperOrdinary` is that geometric statement for the original upper `χ.ω` of the landing's
branch context: empty or nonempty and not mixed.  It is not proved in the tree: the case of an upper
mark is a field of `MarkedInner` tied to `E = V ∘_μ J` only through legality, so the proof has to
compare the contacts of the upper at the end windows of `E` with those of the finer `J`.

* `selfInnerActivationBr_of_upper`: `SelfInnerActivationBr` from `ReflectionUpperOrdinary`, by
  `globalScalar_of_branch` (empty upper: `ordinaryActivation_empty_proved`; ordinary upper:
  `globalScalarComparison_ordinary`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- **A self-reflecting finer has an empty or ordinary original upper.** -/
def ReflectionUpperOrdinary : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    ¬ MainFiber H χ → Reflection L → (L.μ.W = ∅ ∨ L.μ.case = .a) →
      χ.ω.W = ∅ ∨ (χ.ω.W.Nonempty ∧ ¬ χ.ω.case.IsMixed)

theorem selfInnerActivationBr_of_upper (h : ReflectionUpperOrdinary) : SelfInnerActivationBr :=
  fun n F H χ ψ L hb hmf hR hca => globalScalar_of_branch hb hmf (h n F H χ ψ L hb hmf hR hca)

end SkewRibbonRecognition
