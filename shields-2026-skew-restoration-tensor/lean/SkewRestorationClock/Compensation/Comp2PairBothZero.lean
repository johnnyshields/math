/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairBothZero.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2PairLastChain

/-!
# The doubly free head with a nonzero mirror corner is native; the both-corners-zero residual

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`eq:head-split`: `X_i = 0` when either corner is nonzero).

At the pair of index `j` the two readings have the heads at the windows `j p` of the plain board `L`
and `j p` of the turned board, that is the window `(M' + 1 - j) p` of `L`.  Their corners are the board
entries `c_j` and `c_{M' + 1 - j}`.  `Cell.NativePairResidue` is stated at `c_j ≠ 0`; the turned head
`j` is the geometric head `M' + 1 - j`, so `NativePairResidue` at the index `M' + 1 - j` gives the
turned deviation at `j`, and `headDev_plain_iff_turned` gives the plain one.

* `doublyFreeZeroCornerDev_of_npr`: `DoublyFreeZeroCornerDev` from `Cell.NativePairResidue` and
  `DoublyFreeBothZeroDev`, the doubly free head with both corners zero.
* `doublyFreeBothZeroDev_of_cases`: `DoublyFreeBothZeroDev` from `Cell.EnteringEdgeNative`, the end
  heads and the sandwiched heads.

Sorry-free.
-/

open scoped Matrix BigOperators

namespace SkewRestorationClock.Compensation

open Polynomial PowerSeries SkewRestorationClock.Operators SkewAreaInduction
  SkewRestorationClock.Ribbon SkewGluing SkewRestorationClock.Words SkewRestorationClock.Probes
  SkewRestorationClock.Windows SkewRestorationClock.Grid SkewRestorationClock.Strip

/-- **The doubly free head with both corners zero**: the plain corner at `j p` and the mirror corner
at `(M' + 1 - j) p` vanish. -/
def DoublyFreeBothZeroDev : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    WindowsAgree p χ.ω.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p) →
      IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p + (w + 1)) →
      blk (Prof.properPaddedInverse PH) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0 →
      blk (Prof.properPaddedInverse PH) ((M' + 1 - j) * p) ((M' + 1 - j) * p) (w + 1) 0
        (Fin.last w) = 0 →
      Cell.headDev (Prof.properPaddedInverse PH) p w j = 0

/-- **A doubly free head with a nonzero mirror corner is native** (`Cell.NativePairResidue` at the
reflected index, then plain and turned deviations vanish together); the both-zero case is the
residual. -/
theorem doublyFreeZeroCornerDev_of_npr (hN : Cell.NativePairResidue) (hB : DoublyFreeBothZeroDev) :
    DoublyFreeZeroCornerDev := by
  intro F χ p hχ hF hD H hH hS hwin r PH v hHv w hwid M' hM' j hj1 hjM c1 c2 m1 m2 hz
  by_cases hm : blk (Prof.properPaddedInverse PH) ((M' + 1 - j) * p) ((M' + 1 - j) * p) (w + 1) 0
      (Fin.last w) = 0
  · exact hB F χ p hχ hF hD H hH hS hwin PH v hHv hwid hM' j hj1 hjM c1 c2 m1 m2 hz hm
  · subst hwid
    have hsp : Prof.span PH = (M' + 1) * p + χ.ω.width := by
      rw [span_mate_of_chart hχ hF hD hS PH v hHv, hM']
    obtain ⟨-, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
    have hJ : M' + 1 - (M' + 1 - j) = j := by omega
    obtain ⟨t1, t2⟩ := antiT_cuts_of_free_cuts PH hsp (show M' + 1 - j ≤ M' + 1 by omega) m1 m2
    have hwinB : (M' + 1 - j) * p + (χ.ω.width + 1) ≤ Prof.span PH + 1 := by
      have : (M' + 1 - j) * p + p ≤ (M' + 1) * p := by
        have := Nat.mul_le_mul_right p (show M' + 1 - j + 1 ≤ M' + 1 by omega)
        nlinarith
      omega
    have hcor : blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
        ((M' + 1 - j) * p) ((M' + 1 - j) * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) ≠ 0 := by
      rw [corner_projOp_blk (properBoardPair PH).hL (properBoardPair PH).h0 hwinB m1 m2]
      exact hm
    have key := (hN F χ p hχ hF hD H hH hS PH v hHv hM' (M' + 1 - j) (by omega) (by omega)
      ⟨m1, m2, t1, t2⟩ (Or.inl hcor)).2
    rw [hJ] at key
    exact (headDev_plain_iff_turned hχ hF hD hS PH v hHv hj1 (by omega)).mpr key

/-- The end heads of `DoublyFreeBothZeroDev`. -/
def DoublyFreeBothZeroEnds : Prop :=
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
      blk (Prof.properPaddedInverse PH) ((M' + 1 - j) * p) ((M' + 1 - j) * p) (w + 1) 0
        (Fin.last w) = 0 →
      Cell.headDev (Prof.properPaddedInverse PH) p w j = 0

/-- The sandwiched heads of `DoublyFreeBothZeroDev`. -/
def DoublyFreeBothZeroSandwiched : Prop :=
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
      blk (Prof.properPaddedInverse PH) ((M' + 1 - j) * p) ((M' + 1 - j) * p) (w + 1) 0
        (Fin.last w) = 0 →
      Cell.headDev (Prof.properPaddedInverse PH) p w j = 0

/-- **`DoublyFreeBothZeroDev` from `EnteringEdgeNative`, the end heads and the sandwiched heads.** -/
theorem doublyFreeBothZeroDev_of_cases (hE : Cell.EnteringEdgeNative)
    (hEnd : DoublyFreeBothZeroEnds) (hS : DoublyFreeBothZeroSandwiched) : DoublyFreeBothZeroDev := by
  intro F χ p hχ hF hD H hH hSc hwin r PH v hHv w hwid M' hM' j hj1 hjM c1 c2 m1 m2 hz hz'
  by_cases hend : j = 1 ∨ j + 1 = M' + 1
  · exact hEnd F χ p hχ hF hD H hH hSc hwin PH v hHv hwid hM' j hj1 hjM hend c1 c2 m1 m2 hz hz'
  · by_cases hcov : CoveredHeadAt' H p w j
    · exact hS F χ p hχ hF hD H hH hSc hwin PH v hHv hwid hM' j hj1 hjM hcov c1 c2 m1 m2 hz hz'
    · exact doublyFreeZeroInterior_of_entering hE F χ p hχ hF hD H hH hSc hwin PH v hHv hwid hM'
        j (by omega) (by omega) hcov c1 c2 m1 m2 hz

end SkewRestorationClock.Compensation
