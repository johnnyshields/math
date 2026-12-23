-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosRotBridgeZ.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosRotBridgeZ.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosRotBridgeZ.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.PosRotBridgeSets
import SkewRibbonRecognition.Completion.PosCapStep

/-!
# The chart row as a literal series coefficient

`posZ r t C h g K n` (the literal coefficient of `z^n` in `H P`, summing `K` levels of `g`) equals
`posS r t C h g n` once `K` exceeds the level `n / r`; with the chart recurrence it is therefore the
coordinate `qSz` (`posZ_eq_qSz`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset

variable {F : Type} [Field F] [Algebra ℚ F]

theorem posZ_eq_posS {r t K : ℕ} (hr : 0 < r) {C : Finset ℕ} {h : ℕ → F} {g : ℕ → ℕ → F} {N : ℕ}
    (hK : N / r + 1 ≤ K) : posZ r t C h g K (N : ℤ) = posS r t C h g N := by
  classical
  unfold posZ posS
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  have hpt : ∀ l : ℕ, g c l * Hl h ((N : ℤ) - c - l * r) =
      (if c + l * r ≤ N then g c l * h (N - (c + l * r)) else 0) := by
    intro l
    by_cases hle : c + l * r ≤ N
    · rw [if_pos hle]
      have : (((N : ℤ) - c - l * r)).toNat = N - (c + l * r) := by omega
      have hnn : ¬ ((N : ℤ) - c - l * r < 0) := by omega
      unfold Hl; rw [if_neg hnn, this]
    · rw [if_neg hle, Hl_neg h (by omega), mul_zero]
  rw [Finset.sum_congr rfl (fun l _ => hpt l)]
  refine (Finset.sum_subset (fun l hl => ?_) (fun l hl hnot => ?_)).symm
  · exact Finset.mem_range.2 (by have := Finset.mem_range.1 hl; omega)
  · rw [if_neg]
    intro hle
    have : l ≤ N / r := by
      apply (Nat.le_div_iff_mul_le hr).2
      nlinarith
    exact hnot (Finset.mem_range.2 (by omega))

theorem posZ_eq_qSz {r L t K : ℕ} (hr : 0 < r) {C B0 : Finset ℕ} {h : ℕ → F} {g q : ℕ → ℕ → F}
    (hrec : ChartRecurrenceP r L t C B0 h g q) {N : ℕ} (hN : N ≤ r * (L + 1) - 1)
    (hK : N / r + 1 ≤ K) : posZ r t C h g K (N : ℤ) = qSz r B0 q (N : ℤ) := by
  rw [posZ_eq_posS hr hK, qSz_chart hr hrec hN]

end SkewRibbonRecognition
