/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/RowOuter.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Strip.Low

/-!
# The row outer of `j` cells

The outer `rowOuter j` of `j ≥ 1` cells in one row is connected of span `j`, with `Y = 0` at the
positions `1 ≤ i ≤ j` and `X = 0` at the positions `i < j`.  Its coarse input is `l = 1`, and its
terminal value is `[z^j] c`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators

/-- The profile of a single row of `j` cells. -/
def rowProf (j : ℕ) (hj : 0 < j) : Profile 0 where
  r := fun _ => j
  g := Fin.elim0
  r_pos := fun _ => hj
  g_lt_castSucc := fun k => k.elim0
  g_lt_succ := fun k => k.elim0

/-- The row outer of `j ≥ 1` cells. -/
def rowOuter (j : ℕ) (hj : 0 < j) : Diagram := (rowProf j hj).cells

theorem rowOuter_connected (j : ℕ) (hj : 0 < j) : IsConnectedSkew (rowOuter j hj) :=
  (rowProf j hj).isConnectedSkew_cells

theorem rowProf_xi (j : ℕ) (hj : 0 < j) : (rowProf j hj).xi 0 = j := by
  simp [Profile.xi, Profile.zeta, rowProf]

theorem rowProf_zeta (j : ℕ) (hj : 0 < j) : (rowProf j hj).zeta 0 = 0 := by
  simp [Profile.zeta]

theorem span_rowOuter (j : ℕ) (hj : 0 < j) : span (rowOuter j hj) = j := by
  have := Prof.span_cells (P := rowProf j hj)
  rw [rowProf_xi] at this
  unfold rowOuter
  rw [this]; simp

theorem wordY_rowOuter (j : ℕ) (hj : 0 < j) (i : ℕ) (hi : 1 ≤ i) :
    wordY (rowOuter j hj) i = 0 := by
  unfold rowOuter
  rw [Prof.wordY_cells]
  rw [if_neg]
  rintro ⟨k, hk⟩
  have : k = 0 := Fin.ext (by have := k.2; omega)
  subst this
  rw [rowProf_zeta] at hk
  omega

theorem wordX_rowOuter (j : ℕ) (hj : 0 < j) (i : ℕ) (hi : i < j) :
    wordX (rowOuter j hj) i = 0 := by
  unfold rowOuter
  rw [Prof.wordX_cells]
  rw [if_neg]
  rintro ⟨k, hk⟩
  have : k = 0 := Fin.ext (by have := k.2; omega)
  subst this
  rw [rowProf_xi] at hk
  omega

end SkewRestorationClock.Strip
