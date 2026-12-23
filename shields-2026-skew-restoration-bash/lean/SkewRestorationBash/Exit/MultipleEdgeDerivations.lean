/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleEulerLetters
import SkewRestorationBash.Exit.MultiplePrefixZero
import SkewRestorationBash.OrdinaryStrideProjection

/-!
# The tested derivations of a gap window

On a window of length `m ≤ p`, the chart derivative of the residue field along `p + q` has the
pure shift `T_q` as the Toeplitz series of its values on the letters `h_{p+r}`, `r < m`: the only
letter of index `p + r < 2p ≤ top` it moves is `h_{p+q}`, so the correction at the selected top
lies beyond the window and no compensator enters.  The same holds for the chart derivative along
`q ≥ 1` on the letters `h_r`, `r < m`, which gives the same shift for the same-index equation.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

section Shift

variable {K : Type*} [CommRing K]

/-- The Toeplitz matrix of a unit at lag `q` is the stride shift `T_q`. -/
theorem toeplitzLower_indicator (m q : ℕ) :
    Shields.toeplitzLower (fun r => if r = q then (1 : K) else 0) m = ordinaryStrideShift K m q := by
  apply Matrix.ext
  intro i j
  rw [Shields.toeplitzLower_apply]
  unfold ordinaryStrideShift
  simp only [Matrix.of_apply]
  by_cases hji : (j : ℕ) ≤ i
  · rw [if_pos hji]
    by_cases h : (i : ℕ) - j = q
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  · rw [if_neg hji, if_neg (by omega)]

/-- Toeplitz matrices of functions agreeing below `m` agree. -/
theorem toeplitzLower_congr_lt {a b : ℕ → K} (m : ℕ) (h : ∀ r < m, a r = b r) :
    Shields.toeplitzLower a m = Shields.toeplitzLower b m := by
  apply Matrix.ext
  intro i j
  rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
  by_cases hji : (j : ℕ) ≤ i
  · rw [if_pos hji, if_pos hji]
    exact h _ (by omega)
  · rw [if_neg hji, if_neg hji]

end Shift

variable {Y : CornerGluing.Diagram} {hY : CornerGluing.IsConnectedSkew Y}
  (c : SelectedCoordinate Y hY)

/-- **The matched edge derivation.**  For a window of length `m ≤ p` and a lag `q`, the chart
derivative along `p + q` vanishes on the first `p` letters and has the pure shift `T_q` on the
letters `h_{p+r}`, `r < m`. -/
theorem edge_shift_derivation (p m q : ℕ) (hp : 0 < p) (hm : m ≤ p) (hpt : 2 * p ≤ (c.top : ℕ)) :
    ∃ δ : Derivation ℚ (OtherField c.top) (OtherField c.top),
      (∀ r < p, δ (residuePhysicalLetters c r) = 0) ∧
      Shields.toeplitzLower (fun r => δ (residuePhysicalLetters c (p + r))) m =
        ordinaryStrideShift (OtherField c.top) m q := by
  refine ⟨residueChartDeriv c.top (Nat.toPNat (p + q) (by omega)), fun r hr => ?_, ?_⟩
  · rw [residueChartDeriv_low_letter c _ r (by omega)]
    have : r ≠ ((Nat.toPNat (p + q) (by omega) : ℕ+) : ℕ) := by
      change r ≠ p + q
      omega
    rw [if_neg this]
  · rw [← toeplitzLower_indicator m q]
    refine toeplitzLower_congr_lt m fun r hr => ?_
    rw [residueChartDeriv_low_letter c _ (p + r) (by omega)]
    change (if p + r = p + q then (1 : OtherField c.top) else 0) = _
    by_cases h : r = q
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]

/-- **The matched same-index derivation at `q ≥ 1`.**  The chart derivative along `q` has the pure
shift `T_q` on the letters `h_r`, `r < m`, the same shift as the edge derivation at `q`. -/
theorem self_shift_derivation (m q : ℕ) (hq : 0 < q) (hm : m ≤ (c.top : ℕ)) :
    ∃ δ : Derivation ℚ (OtherField c.top) (OtherField c.top),
      Shields.toeplitzLower (fun r => δ (residuePhysicalLetters c (0 + r))) m =
        ordinaryStrideShift (OtherField c.top) m q := by
  refine ⟨residueChartDeriv c.top (Nat.toPNat q hq), ?_⟩
  rw [← toeplitzLower_indicator m q]
  refine toeplitzLower_congr_lt m fun r hr => ?_
  rw [zero_add, residueChartDeriv_low_letter c _ r (by omega)]
  rfl

end SkewRestorationBash
