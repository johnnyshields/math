-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/AdjDiffProps.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/AdjDiffProps.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/AdjDiffProps.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.StationaryPrefixId

/-!
# The boundary and symmetry properties of `adjDiff`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet`: for coframe
coefficient sequences `g`, `c` vanishing from `M` on, the array `adjDiff κ M g c`
vanishes at negative rows, beyond column `M`, at the row `0` and at the column `M`, and is
antisymmetric under the half-turn `(j, k) ↦ (M - k, M - j)`.

Sorry-free.
-/

namespace SkewRibbonRecognition

variable {K : Type*} [CommRing K] (κ : K) (M : ℕ) (g c : ℕ → K)

theorem adjDiff_neg (j k : ℤ) (h : j < 0) : adjDiff κ M g c j k = 0 := by
  unfold adjDiff; rw [if_neg (by omega)]

theorem adjDiff_big (j k : ℤ) (h : (M : ℤ) < k) : adjDiff κ M g c j k = 0 := by
  unfold adjDiff; rw [if_neg (by omega)]

theorem adjDiff_row0 (hg : g M = 0) (hc : c M = 0) (k : ℤ) : adjDiff κ M g c 0 k = 0 := by
  unfold adjDiff
  split_ifs with h
  · simp [hg, hc]
  · rfl

theorem adjDiff_colM (hg : g M = 0) (hc : c M = 0) (j : ℤ) : adjDiff κ M g c j M = 0 := by
  unfold adjDiff
  split_ifs with h
  · simp [hg, hc]
  · rfl

theorem adjDiff_anti (j k : ℤ) (hj0 : 0 ≤ j) (hjM : j ≤ M) (hk0 : 0 ≤ k) (hkM : k ≤ M) :
    adjDiff κ M g c j k = -adjDiff κ M g c ((M : ℤ) - k) ((M : ℤ) - j) := by
  unfold adjDiff
  rw [if_pos ⟨hj0, hjM, hk0, hkM⟩, if_pos ⟨by omega, by omega, by omega, by omega⟩]
  ring

end SkewRibbonRecognition
