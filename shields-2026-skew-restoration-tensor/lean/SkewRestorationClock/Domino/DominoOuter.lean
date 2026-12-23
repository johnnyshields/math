/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/DominoOuter.lean (neutral strip)
import SkewRestorationClock.Domino.HHStrip
import SkewRestorationClock.Domino.SlotWords

/-!
# The outer bits of a domino

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`) and `sec:domino`: a connected diagram `D` of span `2` has closed word
bits `(x₀,y₀) = (0,1)`, `(x₂,y₂) = (1,0)` and middle bits `(x₁,y₁) = (e,e)` with `e ∈ {0,1}`
(`outer_bits`): the height of the word at `span D - 1 = 1` is `1`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators

theorem wordX_01 {D : Diagram} (hD : IsConnectedSkew D) (k : ℕ) :
    wordX D k = 0 ∨ wordX D k = 1 := by
  rw [wordX_cellProfile hD, Prof.wordX_cells]; split_ifs <;> simp

theorem wordY_01 {D : Diagram} (hD : IsConnectedSkew D) (k : ℕ) :
    wordY D k = 0 ∨ wordY D k = 1 := by
  rw [wordY_cellProfile hD, Prof.wordY_cells]; split_ifs <;> simp

/-- **The outer bits of a domino.**  A connected diagram of span `2` has `x₁ = y₁`. -/
theorem outer_bits {D : Diagram} (hD : IsConnectedSkew D) (h2 : span D = 2) :
    (wordX D 1 = 0 ∧ wordY D 1 = 0) ∨ (wordX D 1 = 1 ∧ wordY D 1 = 1) := by
  have h := heightB_pred hD
  rw [h2] at h
  have h1 : heightB D 1 = 1 := by simpa using h
  unfold heightB at h1
  rw [wordHeight_succ, wordHeight_zero, wordY_zero, wordX_zero] at h1
  rcases wordX_01 hD 1 with hx | hx <;> rcases wordY_01 hD 1 with hy | hy <;>
    rw [hx, hy] at h1 <;>
    first | (left; exact ⟨hx, hy⟩) | (right; exact ⟨hx, hy⟩) | (exfalso; norm_num at h1)

end SkewRestorationClock.Domino
