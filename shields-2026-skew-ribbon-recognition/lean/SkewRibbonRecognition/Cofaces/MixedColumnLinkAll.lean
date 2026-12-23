/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.MixedColumnLinkS

/-!
# The mixed column link from its strong and weak cases

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:zero-matrix`: the column equation at an
absent mixed column is `MixedColumnLinkS` when `t = 0` or `d > v`, and in the remaining range
`t > 0`, `d ≤ v` an outside-constant response does not occur (`MixedColumnLinkW`), so the equation
holds vacuously there.

* `mixedColumnLink_of_SW`: `MixedColumnLinkS` and `MixedColumnLinkW` give `MixedColumnLink`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison SkewCoframeRigidity SkewCoframeRigidity.Coframe
open SkewCoframeRigidity.FixedCap

/-- **`ph:zero-matrix`.**  The two cases cover every phase `t ≥ 0`. -/
theorem mixedColumnLink_of_SW (hS : MixedColumnLinkS) (hW : MixedColumnLinkW) :
    MixedColumnLink := by
  intro n F H χ ψ L hb hc hw s t hph σ hσ g h1 h2 hoc
  by_cases hcase : t = 0 ∨ (L.μ.width : ℤ) < g.val - L.δ
  · exact hS n F H χ ψ L hb hc hw s t hph σ hσ g h1 h2 hcase hoc
  · push Not at hcase
    have ht : 0 ≤ t := hph.2.2.1
    have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hcase.1)
    exact absurd hoc (hW n F H χ ψ L hb hc hw s t hph htpos σ hσ g h1 h2 hcase.2)

end SkewRibbonRecognition
