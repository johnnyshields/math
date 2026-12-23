/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Comparison.LandingGradient4Self

/-!
# The current equality of a half-turn pair

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:current` and `ph:gradient`, equation
`ph:ordinary-baseline`.

When the second coarse factor is the half-turn of the first, `V' = V*`, the current equality
`T_Q(V ∘_μ J) = T_Q(V* ∘_μ J)` is the equality of the raised traces of `V ∘_μ J` and of its
half-turn counterpart `V ∘_{μ*} J*` (`currentEq_iff_star`).  The implication from the current
equality to `SelfData` is therefore the injectivity of `J ↦ T_Q(V ∘_μ J)` on the half-turn pair
`{J, J*}`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

/-- For `V' = V*` the current equality compares `V ∘_μ J` with `V ∘_{μ*} J*`. -/
theorem currentEq_iff_star (L : LandingData) (h : L.V' = SkewGluing.rotate L.V) :
    CurrentEq L ↔ diagramRaisedTrace (L.μ.compose L.V) L.Q =
      diagramRaisedTrace (L.μ.rotate.compose L.V) L.Q := by
  have hV' := L.connV'
  have hU : L.μ.rotate.compose L.V = SkewGluing.rotate L.U := by
    have := MarkedInner.rotate_compose hV'.2.1 L.μ
    have e : SkewGluing.rotate L.V' = L.V := by rw [h, SkewGluing.rotate_rotate]
    rw [e] at this
    exact this
  unfold CurrentEq
  rw [hU, diagramRaisedTrace_rotate (D := L.U) (L.legal.isConnectedSkew_compose hV')]
  rfl

end SkewRibbonRecognition.Comparison
