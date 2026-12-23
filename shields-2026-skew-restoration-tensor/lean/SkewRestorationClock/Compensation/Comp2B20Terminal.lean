/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2B20Terminal.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.N20bEnter

/-!
# The terminal data of `lem:enter` at the `N = 20b` mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:enter`).

At the mate `b20Mate` (`p = 3`, `w = 2`, span `20`) the terminal head is the window `[18, 20]`.
`b20Mate_terminal_enter` supplies the four arguments `Yt`, `hT`, `hYtup`, `hcorner` of
`b20Mate_firstHeadBetween_of_enter`:

* `Yt` is `T_+ - A_+ - e f`, with `f` the first row of `T_+`; its first row is `-(A_+)_0`, which is
  zero (`b20Mate_hAp`), so `Yt` vanishes above the displacement `d = 1` (`hYtup`);
* the corner `T_+[0, 2] = L[18, 20]` is zero (row `20` is no selected row), and so is the corner
  `PB 3 [0, 2] = L[3, 5]` (`b20Mate_corner_zero`), which is `hcorner`.

What `lem:enter` would add.  At a window with the four cuts and the source inclusions, `lem:enter`
gives `B^± - A^± = e f_± ± X` with one deviation `X` for both reads (`e_0^t X = 0`), together with
`eq:comm` and `eq:polar` for `X`.  A terminal analog would read `T_± = A_± + e f_±^t ± Yt` with the
same `Yt` in both reads.  That relation does not hold at `b20Mate`: with `Yt_σ` the deviation
`T_σ - A_σ - e f_σ^t` of each read, exact-rational evaluation at three generic points gives
`Yt_+ ≠ Yt_-` and `Yt_+ ≠ -Yt_-` (the first read has `Yt_+` nonzero in rows `1, 2`, the second only
in row `2`).  The `Yt` here is therefore the deviation of the plus read alone, which is all that
`b20Mate_firstHeadBetween_of_enter` uses (`hT`, `hYtup`, `hcorner`); the terminal head of the minus
read enters the paper through `T_σ = A_{-σ}^*`, not through `lem:enter` at the terminal window.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Operators
  SkewRestorationClock.Windows SkewRestorationClock.Domino PowerSeries Matrix Finset

local notation "PB" => Operators.blk (projOp (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate)
  jtSeries)

/-- **The corner entry of a head block**: `B[0, 2] = L[a, a + 2]` when `U` has constant term `1`. -/
theorem projBlk_corner {m : ℕ} (Lx : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) {a : ℕ}
    (hw : a + (2 + 1) ≤ m + 1) (c1 : IsCut Lx a) (c2 : IsCut Lx (a + (2 + 1)))
    (u0 : coeff 0 (unitU m Lx jtSeries) = 1) :
    Operators.blk (projOp m Lx jtSeries) a a (2 + 1) 0 2 = Operators.blk Lx a a (2 + 1) 0 2 := by
  set U := unitU m Lx jtSeries with hU
  have hB := blk_projOpOf Lx jtSeries U (a := a) (w := 2) hw c1 c2
  have hB' : Operators.blk (projOp m Lx jtSeries) a a (2 + 1) =
      mulMat 2 U⁻¹ * Operators.blk Lx a a (2 + 1) * mulMat 2 (jtSeries * U) := hB
  have hcc : constantCoeff U = 1 := by rw [← coeff_zero_eq_constantCoeff_apply]; exact u0
  have i0 : coeff 0 U⁻¹ = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_inv, hcc, inv_one]
  have g0 : coeff 0 (jtSeries * U) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, hcc, constantCoeff_jtSeries, one_mul]
  rw [hB']
  simp [Matrix.mul_apply, Fin.sum_univ_three, mulMat, i0, g0]

/-- The corner `T_+[0, 2]` of the terminal head vanishes. -/
theorem b20Mate_terminal_corner : PB 18 18 (2 + 1) 0 (Fin.last 2) = 0 := by
  have hsp : Prof.span b20Mate = 20 := b20Mate_span
  have h := projBlk_corner (Prof.properPaddedInverse b20Mate) (a := 18) b20F_hws18
    b20F_cuts.2.2.1 b20F_cut_top (unit_const_one b20Mate)
  change PB 18 18 (2 + 1) 0 2 = 0
  rw [h]
  simp only [Operators.blk, Matrix.of_apply]
  exact ext_col_zero_prof b20Mate 18 (l := 18 + 2) (by simp [b20Mate_rows])

/-- **The terminal data of `lem:enter` at the first internal window of the mate.** -/
theorem b20Mate_terminal_enter :
    ∃ Yt : Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField,
      PB 18 18 (2 + 1) = PB 0 0 (2 + 1) +
        Matrix.vecMulVec (coeffVec 2 (1 : LambdaField⟦X⟧)) (PB 18 18 (2 + 1) 0) + Yt ∧
      (∀ x y : Fin (2 + 1), (x : ℕ) + 1 < (y : ℕ) → Yt x y = 0) ∧
      PB 3 3 (2 + 1) 0 (Fin.last 2) = PB 18 18 (2 + 1) 0 (Fin.last 2) := by
  refine ⟨PB 18 18 (2 + 1) - PB 0 0 (2 + 1) -
    Matrix.vecMulVec (coeffVec 2 (1 : LambdaField⟦X⟧)) (PB 18 18 (2 + 1) 0), by abel, ?_, ?_⟩
  · intro x y hxy
    have hx : x = 0 := by
      have := y.2
      ext; simp; omega
    subst hx
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, b20Mate_hAp y]
    simp [coeffVec_one_eq_single]
  · rw [b20Mate_terminal_corner]
    have h := (projBlk_entries (Prof.properPaddedInverse b20Mate) (by rw [b20Mate_span]; norm_num)
      b20F_cuts.1 b20F_cuts.2.1 (unit_const_one b20Mate)).2.1
    change PB 3 3 (2 + 1) 0 2 = 0
    rw [h]
    exact b20Mate_corner_zero.1

end SkewRestorationClock.Cell
