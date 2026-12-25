/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cited.Discharge
import SkewExistenceAyb.Cited.DischargeTensor
import SkewExistenceAyb.Classification.Headline
import SkewExistenceAyb.Grids.Doubled
import SkewExistenceAyb.Grids.Restoration
import SkewExistenceAyb.Grids.Connectivity

/-!
# Results without the cited hypotheses

The statements of the two companion papers are proved in `Cited/Discharge.lean` and
`Cited/DischargeTensor.lean`.  Here the results of the paper that took them as hypotheses are
restated without them.
-/

namespace SkewExistenceAyb.Cited

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
open SkewExistenceAyb.Classification SkewExistenceAyb.Induction

/-- `lem:maximal`, all clauses. -/
theorem maximal {N : ℕ}
    {A B : Diagram} (h : IsNonrotationPair A B) (hN : span A ≤ N) (hF : FirstMarkBelow N)
    (hχ : ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf A) :
    ∃ (T : Diagram) (hT : IsConnectedSkew T) (f : ℕ), (T = B ∨ T = rotate B) ∧ 2 ≤ f ∧
      f ≤ span A / 2 ∧ CommonTemplate f A T ∧
      (∀ (T' : Diagram) (f' : ℕ), IsConnectedSkew T' → (T' = B ∨ T' = rotate B) → 2 ≤ f' →
        f' ≤ span A / 2 → CommonTemplate f' A T' → f' ≤ f) ∧
      LagLt h.left (isConnectedSkew_rotate hT) f ∧
      (∀ i, uA hT i ≠ uA h.left i → (∀ j < i, uA hT j = uA h.left j) → f ∣ i) ∧
      (∃ χ χ' : Chart, χ.IsProperLegal ∧ χ'.IsProperLegal ∧ χ'.ω = χ.ω ∧ χ.IsChartOf A ∧
        χ'.IsChartOf T ∧ χ.period = f) ∧
      ∀ χ χ' : Chart, χ.IsProperLegal → χ'.IsProperLegal → χ'.ω = χ.ω → χ.IsChartOf A →
        χ'.IsChartOf T → χ.period = f → ∀ k, 2 ≤ k → k ≤ span χ.D / 2 →
          ¬ CommonTemplate k χ.D χ'.D :=
  maximal_of_cited pitch fixedInnerMark faithfulComposition prescribedFiber h hN hF hχ

/-- `lem:orientation`. -/
theorem orientation {N : ℕ} (hF : FirstMarkBelow N) {F G : SkewGluing.Diagram}
    (h : IsNonrotationPair F G) (hN : SkewGluing.span F = N)
    (hχ : ∃ χ : Chart, χ.IsProperLegal ∧ (χ.IsChartOf F ∨ χ.IsChartOf G)) :
    OrientedConclusion F G h.left :=
  orientedConclusion_of_chart (maximalPitch N) hF h hN hχ

/-- `thm:connected`, both parts, from `thm:first-mark`. -/
theorem connected (hFM : FirstMarkStatement) : ConnectedStatement :=
  connectedStatement_of hFM prescribedFiber minimalChartDivisorFree fiberCount

/-- `thm:connected`(ii), from `thm:first-mark`. -/
theorem connectedCount (hFM : FirstMarkStatement) : ConnectedCountStatement :=
  connectedCount_of hFM minimalChartDivisorFree fiberCount

/-- `ex:two-corners`, from `thm:first-mark`. -/
theorem ncardCorners (hFM : FirstMarkStatement) :
    (normalizedSchurClass (cornerMark.compose cornerL)).ncard = 4 :=
  ncard_corners hFM minimalChartDivisorFree fiberCount

/-- `lem:smaller-grid`, from its earlier case. -/
theorem smallerGrid {N : ℕ} (hearly : SkewExistenceAyb.Grids.EarlierCaseStatement N) :
    SkewExistenceAyb.Grids.SmallerGridStatement N :=
  SkewExistenceAyb.Grids.smallerGrid_of_earlier pitch fixedInnerMark faithfulComposition hearly

/-- `lem:smaller-grid`. -/
theorem smallerGridProved (N : ℕ) : SkewExistenceAyb.Grids.SmallerGridStatement N :=
  SkewExistenceAyb.Grids.smallerGrid pitch fixedInnerMark faithfulComposition N

/-- `lem:primitive-graph`, connectivity. -/
theorem primitiveGraphProved (N : ℕ) : SkewExistenceAyb.Grids.PrimitiveGraphStatement N :=
  SkewExistenceAyb.Grids.primitiveGraph pitch fixedInnerMark faithfulComposition N

end SkewExistenceAyb.Cited
