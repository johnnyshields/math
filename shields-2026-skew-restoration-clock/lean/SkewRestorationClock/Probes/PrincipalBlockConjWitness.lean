/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Probes.PrincipalBlockConj

/-!
# Non-vacuity of `principalBlock_conj`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Private return» (`lem:private-return`).

`principalBlock_conj_witness`: every hypothesis holds for `m = 3`, `p = 2`, windows of length `1`
starting at `a = 0`, the matrix `P = 1`, and the gridded series `R = 1 + X²`, `S = 1 - X²`, whose
product `1 - X⁴` is `1` through degree `3`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewRestorationClock.Operators PowerSeries Matrix

theorem principalBlock_conj_witness :
    blk (mulMat 3 (1 - X ^ 2 : ℚ⟦X⟧) * (1 : Matrix (Fin 4) (Fin 4) ℚ) * mulMat 3 (1 + X ^ 2))
        (0 + 1 * 2) (0 + 1 * 2) 1 = blk (1 : Matrix (Fin 4) (Fin 4) ℚ) (0 + 1 * 2) (0 + 1 * 2) 1 := by
  refine principalBlock_conj (m := 3) (P := (1 : Matrix (Fin 4) (Fin 4) ℚ))
    (S := (1 - X ^ 2 : ℚ⟦X⟧)) (R := (1 + X ^ 2 : ℚ⟦X⟧)) (p := 2) (a := 0) (ℓ := 1) (i := 1)
    (D := 4) (by norm_num) (by norm_num) (by norm_num) (by simp) (by simp) (by norm_num)
    (by norm_num) ?_ ?_ ?_
  · intro d hd hnd
    interval_cases d <;> simp [coeff_one, coeff_X_pow] at hnd ⊢
  · intro d hd hnd
    interval_cases d <;> simp [coeff_one, coeff_X_pow] at hnd ⊢
  · intro i' i'' x y hlt hx hy
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    unfold Operators.ext
    split_ifs with h
    · rw [Matrix.one_apply_ne]
      intro e
      have := congrArg Fin.val e
      simp at this
      omega
    · rfl

end SkewRestorationClock.Probes
