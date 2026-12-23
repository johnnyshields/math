/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairLastChain.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2PairZeroCases
import SkewRestorationClock.Compensation.Comp2EnteringEdge

/-!
# The doubly free zero-corner head: the chain to `EnteringEdgeNative`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:last-column` and the paragraph after it: a doubly free head with both corners zero is native).

The chain, from the abstract run lemma to the mate:

1. `lem_last_column`, `native_of_free_action`, `native_of_entrance` (`Compensation/LastColumn`,
   `Comp2EnteringEdge`): the run data and the entrance `X_i U_u x = 0` on `R_0` give `X_i = 0`.
   Proved on abstract run data.
2. `Cell.EnteringEdgeNative`: the conclusion at the level of the mate (both readings), at an interior
   head that is not covered by a matched component, with both corners zero.  Stated, unproved.
3. `doublyFreeZeroInterior_of_entering` (this module): `EnteringEdgeNative` gives the doubly free
   zero-corner statement `DoublyFreeZeroInterior` for the interior uncovered heads.  The two turned
   cuts and the turned projection corner of `EnteringEdgeNative` are produced from the plain cuts and
   the plain corner (`antiT_cuts_of_free_cuts`, `zeroCorner_projCorners`).
4. `doublyFreeZeroCornerDev_of_cases`: `DoublyFreeZeroCornerDev` from `EnteringEdgeNative`, the end
   heads `j = 1`, `j = M'`, and the heads covered by a matched component.

Sorry-free.
-/

open scoped Matrix BigOperators

namespace SkewRestorationClock.Compensation

open Polynomial PowerSeries SkewRestorationClock.Operators SkewAreaInduction
  SkewRestorationClock.Ribbon SkewGluing SkewRestorationClock.Words SkewRestorationClock.Probes
  SkewRestorationClock.Windows SkewRestorationClock.Grid SkewRestorationClock.Strip

/-- The doubly free zero-corner statement at an interior head that no matched component covers. -/
def DoublyFreeZeroInterior : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    WindowsAgree p χ.ω.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 < j → j + 1 < M' + 1 →
      ¬ CoveredHeadAt' H p w j →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p) →
      IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p + (w + 1)) →
      blk (Prof.properPaddedInverse PH) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0 →
      Cell.headDev (Prof.properPaddedInverse PH) p w j = 0

/-- **`EnteringEdgeNative` gives the interior doubly free zero-corner statement.** -/
theorem doublyFreeZeroInterior_of_entering (hE : Cell.EnteringEdgeNative) :
    DoublyFreeZeroInterior := by
  intro F χ p hχ hF hD H hH hS _hwin r PH v hHv w hwid M' hM' j hj1 hj2 hunc c1 c2 _ _ hz
  subst hwid
  have hsp : Prof.span PH = (M' + 1) * p + χ.ω.width := by
    rw [span_mate_of_chart hχ hF hD hS PH v hHv, hM']
  obtain ⟨-, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  obtain ⟨t1, t2⟩ := antiT_cuts_of_free_cuts PH hsp (by omega) c1 c2
  obtain ⟨z1, z2⟩ := zeroCorner_projCorners PH hsp (by omega) hwp c1 c2 hz
  exact (hE F χ p hχ hF hD H hH hS PH v hHv hM' j hj1 hj2 hunc ⟨c1, c2, t1, t2⟩ z1 z2).1

/-- The end heads `j = 1` and `j = M'` of the doubly free zero-corner statement. -/
def DoublyFreeZeroEnds : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    WindowsAgree p χ.ω.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 → (j = 1 ∨ j + 1 = M' + 1) →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p) →
      IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p + (w + 1)) →
      blk (Prof.properPaddedInverse PH) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0 →
      Cell.headDev (Prof.properPaddedInverse PH) p w j = 0

/-- The doubly free zero-corner statement at a head covered by a matched component. -/
def DoublyFreeZeroSandwiched : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    WindowsAgree p χ.ω.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 → CoveredHeadAt' H p w j →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p) →
      IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p + (w + 1)) →
      blk (Prof.properPaddedInverse PH) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0 →
      Cell.headDev (Prof.properPaddedInverse PH) p w j = 0

/-- **`DoublyFreeZeroCornerDev` from `EnteringEdgeNative`, the end heads and the sandwiched heads.** -/
theorem doublyFreeZeroCornerDev_of_cases (hE : Cell.EnteringEdgeNative) (hEnd : DoublyFreeZeroEnds)
    (hS : DoublyFreeZeroSandwiched) : DoublyFreeZeroCornerDev := by
  intro F χ p hχ hF hD H hH hSc hwin r PH v hHv w hwid M' hM' j hj1 hjM c1 c2 m1 m2 hz
  by_cases hend : j = 1 ∨ j + 1 = M' + 1
  · exact hEnd F χ p hχ hF hD H hH hSc hwin PH v hHv hwid hM' j hj1 hjM hend c1 c2 m1 m2 hz
  · by_cases hcov : CoveredHeadAt' H p w j
    · exact hS F χ p hχ hF hD H hH hSc hwin PH v hHv hwid hM' j hj1 hjM hcov c1 c2 m1 m2 hz
    · exact doublyFreeZeroInterior_of_entering hE F χ p hχ hF hD H hH hSc hwin PH v hHv hwid hM'
        j (by omega) (by omega) hcov c1 c2 m1 m2 hz

end SkewRestorationClock.Compensation
