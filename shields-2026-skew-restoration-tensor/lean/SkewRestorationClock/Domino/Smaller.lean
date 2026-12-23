/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/Smaller.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.CollectiveDefs
import SkewRestorationClock.Domino.CanonicalStrips
import SkewRestorationClock.Domino.DominoSetup

/-!
# The statement of `lem:smaller`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`sec:individual`, `lem:smaller`), with the chain of «Signed levels on the two actual copies»
(`sec:lifts`) and `sec:individual` that precedes it.

* `DominoBase`: the data of a domino comparison of a charted pair.
* `OrientedLeading`: after turning the mate if necessary, the matrices `Z`, `B` of `sec:shifts`
  have both colors and the largest order of a colored frequency in red.
* `LemSmaller`: in a domino comparison with a source minimum, both colors present and `eq:generate`
  (the generation test) holding with `2 < q`, the source composition has a proper legal
  chart of pitch `q`.  The statement is not proved here.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

/-- The data of a domino comparison of a charted pair of pitch `p`: the outers are dominoes and
the parents have profiles with `r + 2` rows and Schur-equal. -/
structure DominoBase (p r : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart) : Prop where
  pair : ChartedPair p χ χ'
  dom : IsDominoOuter χ.D
  dom' : IsDominoOuter χ'.D
  hcF : cellProfile χ.parent = ⟨r + 1, PF⟩
  hcH : cellProfile χ'.parent = ⟨r + 1, PH⟩
  hS : PF.schur = PH.schur

/-- `Z`, `B` are the matrices of `sec:shifts` of the strips `S₁, …, S₄`, in an orientation of the
mate in which both colors occur and the largest order of a colored frequency of the two leading
levels occurs in red. -/
def OrientedLeading {K' : Type*} [Field K'] [Algebra LambdaField K'] {p : ℕ} (ζ : K')
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries) (Z B : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) :
    Prop :=
  ((Z = redMat S₁ S₂ S₃ ∧ B = blueMat S₁ S₂ S₄) ∨ (Z = blueMat S₁ S₂ S₄ ∧ B = redMat S₁ S₂ S₃)) ∧
    BothLevels Z B ∧ MaxInRed ζ Z B

/-- **`lem:smaller`, with the chain of `sec:lifts` and `sec:individual` that leads to it.**  In a
domino comparison with a source minimum, both colors present and `eq:generate` (the test of
the generation test) holding with `2 < q`, the source composition has a proper legal chart of
pitch `q`. -/
def LemSmaller : Prop :=
  ∀ (p r : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart), DominoBase p r PF PH χ χ' →
    χ.IsSourceMinimal χ.parent →
    ∀ S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries,
      CanonicalStrips χ.parent χ'.parent PF PH S₁ S₂ S₃ S₄ →
      ∀ (K' : Type) [Field K'] [Algebra LambdaField K'] (ζ : K'), IsPrimitiveRoot ζ p →
        (p : K') ≠ 0 → (2 : K') ≠ 0 →
        ∀ Z B : Matrix (Fin p) (Fin p) LambdaField⟦X⟧,
          OrientedLeading ζ S₁ S₂ S₃ S₄ Z B →
          (dominoTestData Z B (blueQ ζ B) (greatestReach (constMat Z) p)).Passes p →
          2 < blueQ ζ B →
          ∃ χ'' : Chart, IsProperLegalOfPitch χ'' (blueQ ζ B) ∧ χ''.IsChartOf χ.parent

end SkewRestorationClock.Domino
