/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/ExtremeEntry.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Operators.Border

/-!
# The extreme entry of a bordered padded inverse

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`, `lem:paired`, `eq:border`): "At a positive component's extreme upper
entry `(a, b)` the value is `1/χ_C` for the whole `C`, by `eq:border`".

* `borderInv_extreme`: the padded inverse of the bordered square (`Operators.borderInv`) has entry
  `χ⁻¹` at the added column `a` and the added row `b`, where `χ` is the Schur complement.
* `borderInv_extreme_ne_zero`: this entry is nonzero when `χ` is.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open Matrix Finset SkewRestorationClock.Operators

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
  {M L : Matrix n n K} {a b : n} {C I : Finset n}

/-- **The extreme entry of `eq:border` is `1/χ`.** -/
theorem borderInv_extreme (hL : IsPaddedInverse M L C I) (ha : a ∉ C) (hb : b ∉ I) :
    borderInv M L a b a b = (borderChi M L a b)⁻¹ := by
  simp only [borderInv, Matrix.of_apply, hL.row_eq_zero a ha b,
    borderU_a a hL.row_eq_zero ha, borderW_b b hL.col_eq_zero hb]
  ring

/-- The extreme entry is nonzero when the Schur complement is. -/
theorem borderInv_extreme_ne_zero (hL : IsPaddedInverse M L C I) (ha : a ∉ C) (hb : b ∉ I)
    (hχ : borderChi M L a b ≠ 0) : borderInv M L a b a b ≠ 0 := by
  rw [borderInv_extreme hL ha hb]
  exact inv_ne_zero hχ

end SkewRestorationClock.Ribbon
