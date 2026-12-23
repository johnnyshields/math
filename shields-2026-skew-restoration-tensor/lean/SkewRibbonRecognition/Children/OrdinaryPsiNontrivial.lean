-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/OrdinaryPsiNontrivial.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/OrdinaryPsiNontrivial.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/OrdinaryPsiNontrivial.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryPairNormalizerEq

/-!
# `OrdinaryMarkCofactorEq` away from the corner phases

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-pair`: the normalizer identity
`A_{s,0}(W) = A_{v,t}(W)` is the identity of two coordinates of the mark solve; at `(s, t) = (v, 0)` the
two cofactors are the same entry, so only the phases with `s + t = v` and `(s, t) ≠ (v, 0)` carry content.

* `OrdinaryMarkCofactorEqNontrivial`, `ordinaryMarkCofactorEq_of_nontrivial`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- **Ψ away from the corner phases `(v, 0)`.** -/
def OrdinaryMarkCofactorEqNontrivial : Prop :=
  ∀ (μ : MarkedInner) (s t : ℤ), μ.IsLegal → μ.case = .a → μ.IsPhases s t → μ.W.Nonempty →
    s + t = μ.width → ¬ (s = μ.width ∧ t = 0) →
    markCofactor μ.W s 0 = markCofactor μ.W μ.width t

theorem ordinaryMarkCofactorEq_of_nontrivial (h : OrdinaryMarkCofactorEqNontrivial) :
    OrdinaryMarkCofactorEq := by
  intro μ s t hl hc hph hW hst
  by_cases hcorner : s = μ.width ∧ t = 0
  · obtain ⟨hs, ht⟩ := hcorner
    rw [hs, ht]
  · exact h μ s t hl hc hph hW hst hcorner

end SkewRibbonRecognition
