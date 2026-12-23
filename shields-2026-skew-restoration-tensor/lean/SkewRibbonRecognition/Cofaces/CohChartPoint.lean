-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/CohChartPoint.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/CohChartPoint.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/CohChartPoint.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.LandingSupportGen
import SkewRibbonRecognition.Cofaces.CoherentTop

/-!
# The mixed chart at the coherent letters

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:source-chart`, `ph:zero-matrix`: the
actual chart of a mixed case-(d) landing has a point over `CohField` whose letters below `2r` are
the coherent letters `cohH`, the free raw letters of the coherent coframes of `J`, and whose
denominator has nonzero constant term.

* `coh_jtK_det_ne_zero`: a weakly feasible Jacobi-Trudi determinant of `cohH` is nonzero.
* `coh_point`: the point, from `lambda_point_gen`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison SkewCoframeRigidity SkewCoframeRigidity.Coframe

theorem coh_jtK_det_ne_zero {k : ℕ} {ξ ζ : Fin k → ℤ} (hξ : StrictAnti ξ) (hζ : StrictAnti ζ)
    (hle : ∀ i, ζ i ≤ ξ i) : (jtK cohH ξ ζ).det ≠ 0 :=
  det_jtG_cohH_ne_zero hξ hζ hle

/-- **The chart point over the coherent letters.** -/
theorem coh_point {L : LandingData} (hc : L.μ.case = .d) {s t : ℤ} (hph : L.μ.HasPhases s t) :
    ∃ c : LandingCoords L → CohField,
      (chartG L c s.toNat t.toNat).coeff 0 ≠ 0 ∧ ∀ n : ℕ, n < 2 * L.μ.period.toNat →
      PowerSeries.coeff n ((chartP L c s.toNat : PowerSeries CohField) *
        (chartG L c s.toNat t.toNat : PowerSeries CohField)⁻¹) = cohH n :=
  lambda_point_gen cohH cohH_neg (fun {_ _ _} hξ hζ hle => coh_jtK_det_ne_zero hξ hζ hle) hc hph

end SkewRibbonRecognition
