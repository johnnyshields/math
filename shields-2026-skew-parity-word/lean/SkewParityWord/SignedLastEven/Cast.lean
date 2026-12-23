/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib
import SkewParityWord.Minor
import SkewParityWord.LastEven

/-!
# Signs and row-count casts of flag pairs

Support for `prop:signed-last-even` in «Cutting at the last even letter» (`sec:reduction`): the
sign `ε(B)` of `eq:minor` equals its form `eq:height-sign` (`FlagPair.eps_eq_sign`),
and a flag pair can be recast to an equal native row count, which is needed to place all residuals
of `eq:signed-last-even` in one family of fixed row count.

Sorry-free.
-/

namespace SkewParityWord

open Finset

variable {N r : ℕ}

theorem FlagPair.eps_eq_sign (F : FlagPair N r) : F.eps = F.sign := by
  rw [FlagPair.sign_eq_pB]
  unfold FlagPair.eps FlagPair.pB
  have : (∑ t ∈ range (N + 1) \ F.Y, (((F.target.filter (· < 2 * t + 1)).card : ℤ) + t)) =
      ((∑ t ∈ range (N + 1) \ F.Y, ((F.target.filter (· < 2 * t + 1)).card + t) : ℕ) : ℤ) := by
    push_cast; rfl
  rw [this, Int.negOnePow_def, zpow_natCast, Units.val_pow_eq_pow_val]
  simp

theorem FlagPair.eps_eq_one_or (F : FlagPair N r) : F.eps = 1 ∨ F.eps = -1 := by
  unfold FlagPair.eps; exact neg_one_pow_eq_or ℤ _

/-- Change of the native row count along an equality. -/
def FlagPair.castRow {q q' : ℕ} (h : q = q') (D : FlagPair N q) : FlagPair N q' := h ▸ D

theorem FlagPair.castRow_X {q q' : ℕ} (h : q = q') (D : FlagPair N q) : (D.castRow h).X = D.X := by
  subst h; rfl
theorem FlagPair.castRow_Y {q q' : ℕ} (h : q = q') (D : FlagPair N q) : (D.castRow h).Y = D.Y := by
  subst h; rfl
theorem FlagPair.castRow_target {q q' : ℕ} (h : q = q') (D : FlagPair N q) :
    (D.castRow h).target = D.target := by subst h; rfl
theorem FlagPair.castRow_s {q q' : ℕ} (h : q = q') (D : FlagPair N q) : (D.castRow h).s = D.s := by
  subst h; rfl
theorem FlagPair.castRow_eps {q q' : ℕ} (h : q = q') (D : FlagPair N q) :
    (D.castRow h).eps = D.eps := by subst h; rfl

/-- Two flag pairs of the same native row count with the same flags are equal. -/
theorem FlagPair.ext_row {q : ℕ} {D D' : FlagPair N q} (hX : D.X = D'.X) (hY : D.Y = D'.Y) :
    D = D' := by
  cases D; cases D'; simp only at hX hY; subst hX; subst hY; rfl

end SkewParityWord
