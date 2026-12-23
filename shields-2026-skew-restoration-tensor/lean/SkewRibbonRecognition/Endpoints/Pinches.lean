-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/Pinches.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/Pinches.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/Pinches.lean (dependency closure of the cell admission)
import Mathlib

/-!
# The endpoint pinches

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:pinches`).

The upper's private diagonals `w` and `Q - 1` are singletons of the source, so both source heights
`h_E(w)` and `h_E(Q - 1)` equal one.  The two endpoint formulas
`h_E(w) = h_W(w) + [s ≤ w]` and `h_E(Q - 1) = h_W(δ - 1) + [t ≥ δ]` then combine with positivity of
the two window heights of the connected diagram `W` to force the four assertions of the lemma.
The heights are abstract functions here; the module consumes the three facts above as hypotheses,
each of which has a producer in the comparison layer.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

/-- `ph:pinches`: from the two endpoint formulas, the singleton source heights at `w` and `Q - 1`
and positivity of `h_W` at `w` and `δ - 1`, one gets `s > w`, `t < δ` and
`h_W(w) = h_W(δ - 1) = 1`. -/
theorem pinches (hE hW : ℤ → ℤ) (w s t δ Q : ℤ)
    (hEw : hE w = hW w + if s ≤ w then 1 else 0)
    (hEq : hE (Q - 1) = hW (δ - 1) + if δ ≤ t then 1 else 0)
    (hE1 : hE w = 1) (hE2 : hE (Q - 1) = 1)
    (hW1 : 0 < hW w) (hW2 : 0 < hW (δ - 1)) :
    w < s ∧ t < δ ∧ hW w = 1 ∧ hW (δ - 1) = 1 := by
  split_ifs at hEw hEq <;> omega

end SkewRibbonRecognition.Endpoints
