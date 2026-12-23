/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FirstHeadF1.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.FirstHeadDiag

/-!
# The first head and the terminal head share the `d`-diagonal before `c`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`): "Before `c` on the `d`-diagonal it agrees with the terminal cap: the correction
in `eq:free-first` is `(B_1^σ e_w) ρ`, since the proper terminal input at `w` is absent.  This
column starts no earlier than `c` by the terminal extremes and the displacement bound."

* `col_order_of_upper`: if `B - T = col ρ`, and `B`, `T` have no entries above the displacement `d`
  in the last column (`B_{x,w} = T_{x,w} = 0` for `x + d < w`), then `col_x = 0` for
  `x < c = w - d`.
* `dDiag_first_terminal`: hence the `d`-diagonals of `B` and `T` agree at the starts `x < c`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open PowerSeries Matrix SkewRestorationClock.Operators

variable {K : Type*} [Field K] {w : ℕ}

/-- **The correction column starts at `c`.** -/
theorem col_order_of_upper {W : K⟦X⟧} (hW : constantCoeff W ≠ 0)
    (B T : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (col : Fin (w + 1) → K)
    (hBT : B - T = Matrix.vecMulVec col (rhoRow w W)) {d : ℕ}
    (hB : ∀ x : Fin (w + 1), (x : ℕ) + d < w → B x (Fin.last w) = 0)
    (hT : ∀ x : Fin (w + 1), (x : ℕ) + d < w → T x (Fin.last w) = 0)
    (x : Fin (w + 1)) (hx : (x : ℕ) + d < w) : col x = 0 := by
  have h := congrFun (congrFun hBT x) (Fin.last w)
  simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, rhoRow, Nat.sub_self,
    coeff_zero_eq_constantCoeff_apply, Fin.val_last, hB x hx, hT x hx, sub_self] at h
  exact (mul_eq_zero.mp h.symm).resolve_right hW

/-- **The `d`-diagonals of the first head and the terminal head agree at the starts `x < c`.** -/
theorem dDiag_first_terminal {W : K⟦X⟧} (hW : constantCoeff W ≠ 0)
    (B T : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (col : Fin (w + 1) → K)
    (hBT : B - T = Matrix.vecMulVec col (rhoRow w W)) {d : ℕ}
    (hB : ∀ x : Fin (w + 1), (x : ℕ) + d < w → B x (Fin.last w) = 0)
    (hT : ∀ x : Fin (w + 1), (x : ℕ) + d < w → T x (Fin.last w) = 0)
    (x : ℕ) (hx : x + d < w) : dDiag B d x = dDiag T d x := by
  unfold dDiag
  split_ifs with h
  · have hc := col_order_of_upper hW B T col hBT hB hT ⟨x, by omega⟩ hx
    have h2 := congrFun (congrFun hBT ⟨x, by omega⟩) ⟨x + d, h⟩
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, hc, zero_mul] at h2
    exact sub_eq_zero.mp h2
  · rfl

/-- **The terminal extremes from the deviations.**  The first head `B = A + e f + X` and the
terminal head `T = A + e g + X'` of one reading over the same initial head `A` (zero first row,
`lem:enter` at the two windows): if `X`, `X'` have no entries above the displacement `d`
(`upper_zero_above`, from `eq:polar` at each window) and the corners `f_w`, `g_w` agree, then
`(B - T)_{x,w} = 0` for `x + d < w`.  With `B` and `T` replaced by this difference,
`col_order_of_upper` and `dDiag_first_terminal` need no bound on the entries of `T` itself. -/
theorem last_col_diff_zero (A B T X X' : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (f g : Fin (w + 1) → K) {d : ℕ}
    (hB : B = A + Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) f + X)
    (hT : T = A + Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) g + X')
    (hX : ∀ a b : Fin (w + 1), (a : ℕ) + d < (b : ℕ) → X a b = 0)
    (hX' : ∀ a b : Fin (w + 1), (a : ℕ) + d < (b : ℕ) → X' a b = 0)
    (hfg : f (Fin.last w) = g (Fin.last w)) (x : Fin (w + 1)) (hx : (x : ℕ) + d < w) :
    (B - T) x (Fin.last w) = 0 := by
  have e1 : ∀ i : Fin (w + 1), coeffVec w (1 : K⟦X⟧) i = if i = 0 then 1 else 0 := by
    intro i
    rw [coeffVec_one_eq_single]
    simp [Pi.single_apply]
  rw [hB, hT]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply, e1,
    hX x (Fin.last w) (by simpa using hx), hX' x (Fin.last w) (by simpa using hx), hfg]
  ring

end SkewRestorationClock.Cell
