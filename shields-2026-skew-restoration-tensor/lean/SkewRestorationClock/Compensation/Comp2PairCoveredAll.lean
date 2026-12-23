/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairCoveredAll.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2PairFinal

/-!
# The covered-opposite clause without a corner hypothesis

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»:
"a free head opposite a covered one is native".  The clause carries no condition on the corner.

* `CoveredOppositeDevAll`: at a head `j` of a Schur mate of a chart source with the windows of the
  mark, the two cuts of the free square at `j`, and the mirror window `M - j` not a free square, the
  row-deleted deviation of the plain board vanishes.
* `coveredOppositeDev_of_all`: it implies `CoveredOppositeDev` (the same statement under a nonzero
  plain corner).
* `coveredOppositeDevAll_of_cases`: it is `CoveredOppositeDev` together with the same statement
  under a zero plain corner.
* `nativePairResidue_of_choice_all`: `Cell.NativePairResidue` from the fixed-mark choice and
  `CoveredOppositeDevAll`.

Sorry-free.
-/

open scoped Matrix BigOperators

namespace SkewRestorationClock.Compensation

open Polynomial PowerSeries SkewRestorationClock.Operators SkewAreaInduction
  SkewRestorationClock.Ribbon SkewGluing SkewRestorationClock.Words SkewRestorationClock.Probes
  SkewRestorationClock.Windows SkewRestorationClock.Grid

/-- **A free head opposite a covered one is native** (no corner hypothesis): at a head `j` of a Schur
mate of a chart source with the windows of the mark, the two cuts of the free square at `j` and a
mirror window `M - j` that is not a free square (not cut at both ends), the row-deleted deviation of
the plain board vanishes. -/
def CoveredOppositeDevAll : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    WindowsAgree p χ.ω.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      ¬ (IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p) ∧
        IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p + (w + 1))) →
      Cell.headDev (Prof.properPaddedInverse PH) p w j = 0

/-- The covered-opposite clause under a zero plain corner. -/
def CoveredOppositeDevZero : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    WindowsAgree p χ.ω.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      ¬ (IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p) ∧
        IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p + (w + 1))) →
      blk (Prof.properPaddedInverse PH) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0 →
      Cell.headDev (Prof.properPaddedInverse PH) p w j = 0

/-- The corner-free clause gives the clause under a nonzero plain corner. -/
theorem coveredOppositeDev_of_all (h : CoveredOppositeDevAll) : CoveredOppositeDev :=
  by
    intro F χ p hχ hF hD H hH hS hwin r PH v hHv w hw M' hM' j hj1 hjM c1 c2 hmir _
    exact h F χ p hχ hF hD H hH hS hwin PH v hHv hw hM' j hj1 hjM c1 c2 hmir

/-- The corner-free clause gives the clause under a zero plain corner. -/
theorem coveredOppositeDevZero_of_all (h : CoveredOppositeDevAll) : CoveredOppositeDevZero :=
  by
    intro F χ p hχ hF hD H hH hS hwin r PH v hHv w hw M' hM' j hj1 hjM c1 c2 hmir _
    exact h F χ p hχ hF hD H hH hS hwin PH v hHv hw hM' j hj1 hjM c1 c2 hmir

/-- **The corner-free clause is the nonzero-corner clause and the zero-corner clause.** -/
theorem coveredOppositeDevAll_of_cases (hN : CoveredOppositeDev) (hZ : CoveredOppositeDevZero) :
    CoveredOppositeDevAll :=
  by
    intro F χ p hχ hF hD H hH hS hwin r PH v hHv w hw M' hM' j hj1 hjM c1 c2 hmir
    by_cases hc : blk (Prof.properPaddedInverse PH) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0
    · exact hZ F χ p hχ hF hD H hH hS hwin PH v hHv hw hM' j hj1 hjM c1 c2 hmir hc
    · exact hN F χ p hχ hF hD H hH hS hwin PH v hHv hw hM' j hj1 hjM c1 c2 hmir hc

/-- **`Cell.NativePairResidue` from the fixed-mark choice and the corner-free covered-opposite
clause.** -/
theorem nativePairResidue_of_choice_all (hMC : MateMarkChoice) (hC : CoveredOppositeDevAll) :
    Cell.NativePairResidue :=
  nativePairResidue_of_choice hMC (coveredOppositeDev_of_all hC)

end SkewRestorationClock.Compensation
