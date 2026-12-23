/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Domino.DominoMinimumFinal
import SkewRestorationClock.Domino.CollectiveBase
import SkewRestorationClock.Domino.SmallerChain

/-!
# The premises of `lem:order-two` and of the lift chain are those `prop:domino-minimum` refutes

Formalizes `shields-2026-skew-restoration-clock.tex`, «The leading levels on the pitch cycle»
(`lem:order-two`, `prop:domino-minimum`).

`PropDominoMinimum` asserts `False` from a domino comparison with a source minimum, canonical
strips, a primitive `p`-th root of unity and oriented leading levels
`OrientedLeading ζ S₁ S₂ S₃ S₄ Z B` (both colors present, the largest order in red).  `LemOrderTwo` has the same premises and concludes
`blueQ ζ B ≠ 2`.

* `lemOrderTwo_of_propDominoMinimum`: `PropDominoMinimum → LemOrderTwo`; the premises of
  `LemOrderTwo` are exactly those that `PropDominoMinimum` shows contradictory.
* `liftContext_false_of_propDominoMinimum`: a `LiftContext` whose strips are the canonical ones is
  impossible under `PropDominoMinimum`: its `LiftSetting` gives the oriented leading levels of the
  red and the blue matrices.

So `LemOrderTwo`, `Ceiling` and the other statements of the lift chain quantify over contexts that
are inconsistent if `prop:domino-minimum` holds: they are steps of the contradiction proving it, and
no instance of their premises exists.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

/-- **`LemOrderTwo` follows from `PropDominoMinimum`: its premises are contradictory.** -/
theorem lemOrderTwo_of_propDominoMinimum (h : PropDominoMinimum) : LemOrderTwo := by
  intro p r PF PH χ χ' hbase hmin S₁ S₂ S₃ S₄ hcan K' _ _ ζ hζ hp hq Z B hOL
  exact (h p r PF PH χ χ' hbase hmin S₁ S₂ S₃ S₄ hcan K' ζ hζ hp hq Z B hOL).elim

/-- **A `LiftContext` with canonical strips contradicts `PropDominoMinimum`.** -/
theorem liftContext_false_of_propDominoMinimum (h : PropDominoMinimum) {p r w q h' b x : ℕ}
    {PF PH : Profile (r + 1)} {χ χ' : Chart} {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : LiftContext p r w q h' b x PF PH χ χ' S₁ S₂ S₃ S₄)
    (hcan : CanonicalStrips χ.parent χ'.parent PF PH S₁ S₂ S₃ S₄) : False := by
  obtain ⟨K', hF, hA, ζ, hζ, hp, hq, -, hmax, -⟩ := ctx.setting.root
  exact h p r PF PH χ χ' ctx.base ctx.hmin S₁ S₂ S₃ S₄ hcan K' ζ hζ hp hq
    (redMat S₁ S₂ S₃) (blueMat S₁ S₂ S₄) ⟨Or.inl ⟨rfl, rfl⟩, ctx.setting.both, hmax⟩

end SkewRestorationClock.Domino
