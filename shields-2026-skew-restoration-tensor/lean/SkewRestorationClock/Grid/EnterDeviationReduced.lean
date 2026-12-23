/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/EnterDeviationReduced.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Probes.ThinEnter

/-!
# `EnterDeviationLower` as a comparison of two blocks

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:enter`, `lem:lower-entry`).

`enterDeviationLower_iff`: `EnterDeviationLower LH` at the window `s` holds exactly when, the first
row of the initial block `blk P 0 0 (w + 1)` being zero, the principal block `blk P s s (w + 1)` and
the initial block agree on the entries `(i, j)` with `1 ≤ i ≤ j ≤ w`, where
`P = projOp m LH jtSeries`.
The deviation `Y` of `lem:enter` is the difference of the two blocks with the first row of the
principal block removed, so the statement says that the strictly upper part and the diagonal of
the deviation vanish.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewRestorationClock.Operators PowerSeries Matrix

theorem deviation_iff_blocks {w : ℕ} (Bs B0 : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) :
    (∀ Y : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField, (∀ j, Y 0 j = 0) →
      Bs - B0 = Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧)) (Bs 0) +
        (1 : LambdaField) • Y → ∀ i j : Fin (w + 1), (i : ℕ) ≤ j → Y i j = 0) ↔
      ((∀ j : Fin (w + 1), B0 0 j = 0) →
        ∀ i j : Fin (w + 1), 1 ≤ (i : ℕ) → (i : ℕ) ≤ j → Bs i j = B0 i j) := by
  have hcoef : ∀ i : Fin (w + 1), coeffVec w (1 : LambdaField⟦X⟧) i =
      if (i : ℕ) = 0 then 1 else 0 := by
    intro i
    simp [coeffVec, coeff_one]
  have h0 : ((0 : Fin (w + 1)) : ℕ) = 0 := rfl
  constructor
  · intro h hrow i j hi hij
    have hY0 : ∀ j', (Bs - B0 - Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧)) (Bs 0))
        0 j' = 0 := by
      intro j'
      simp [Matrix.vecMulVec_apply, hrow j']
    have := h _ hY0 (by rw [one_smul]; abel) i j hij
    have hi0 : (i : ℕ) ≠ 0 := by omega
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, hcoef, hi0, ite_false, zero_mul,
      sub_zero] at this
    exact sub_eq_zero.mp this
  · intro h Y hY0 heq i j hij
    have hrow : ∀ j' : Fin (w + 1), B0 0 j' = 0 := by
      intro j'
      have e := congrFun (congrFun heq 0) j'
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply, hcoef, h0, ite_true,
        one_mul, one_smul, hY0 j', add_zero] at e
      linear_combination -e
    by_cases hi : (i : ℕ) = 0
    · have : i = 0 := Fin.ext hi
      subst this
      exact hY0 j
    · have hi1 : 1 ≤ (i : ℕ) := Nat.pos_of_ne_zero hi
      have e := congrFun (congrFun heq i) j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply, hcoef, hi, ite_false,
        zero_mul, zero_add, one_smul] at e
      have := h hrow i j hi1 hij
      rw [this] at e
      linear_combination -e

theorem enterDeviationLower_iff {m w s : ℕ}
    (LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) :
    EnterDeviationLower (m := m) (w := w) (s := s) LH ↔
      ((∀ j : Fin (w + 1), blk (projOp m LH jtSeries) 0 0 (w + 1) 0 j = 0) →
        ∀ i j : Fin (w + 1), 1 ≤ (i : ℕ) → (i : ℕ) ≤ j →
          blk (projOp m LH jtSeries) s s (w + 1) i j =
            blk (projOp m LH jtSeries) 0 0 (w + 1) i j) :=
  deviation_iff_blocks (blk (projOp m LH jtSeries) s s (w + 1))
    (blk (projOp m LH jtSeries) 0 0 (w + 1))

end SkewRestorationClock.Ribbon
