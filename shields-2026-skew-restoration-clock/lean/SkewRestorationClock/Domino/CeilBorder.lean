/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Border

/-!
# The bare last column of the bordered inverse

Formalizes `shields-2026-skew-restoration-clock.tex`, «A component enclosing the first active row»
(`lem:ceiling`): "By the two outside cuts and the bare last column in `eq:border`".

For the bordered padded inverse `L + χ⁻¹ u ⊗ w` of a padded inverse `L` of `M[I, C]` with deleted
column `a ∉ C` and row `b ∉ I`, the column `b` is `χ⁻¹ u` (`borderInv_last_column`) and the row `a`
is `χ⁻¹ w` (`borderInv_first_row`): the retained extreme column and row are not touched by `L`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators Matrix Finset

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n] {M L : Matrix n n K}
  {C I : Finset n} {a b : n}

/-- **The column `b` of the bordered inverse is `χ⁻¹ u`.** -/
theorem borderInv_last_column (hL : IsPaddedInverse M L C I) (hb : b ∉ I) (c : n) :
    borderInv M L a b c b = (borderChi M L a b)⁻¹ * borderU M L a c := by
  simp only [borderInv, Matrix.of_apply, hL.col_eq_zero c b hb, zero_add,
    borderW_b b hL.col_eq_zero hb, mul_one]

/-- **The row `a` of the bordered inverse is `χ⁻¹ w`.** -/
theorem borderInv_first_row (hL : IsPaddedInverse M L C I) (ha : a ∉ C) (i : n) :
    borderInv M L a b a i = (borderChi M L a b)⁻¹ * borderW M L b i := by
  simp only [borderInv, Matrix.of_apply, hL.row_eq_zero a ha i, zero_add,
    borderU_a a hL.row_eq_zero ha, mul_one]

end SkewRestorationClock.Domino
