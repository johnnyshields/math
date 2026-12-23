-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Fold/DescentArithmetic.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Row-layer arithmetic of the line-entry comparison

Formalizes `shields-2026-skew-ribbon-period.tex`, "Fresh factors and the arbitrary competing outer"
(`sec:descent`, `prop:line-entry`, `prop:coprime-exit`), the divisibility step.

Two row-line actions have periods `P = A g`, `Q = B g` with `gcd A B = 1`, and widths `v`, `t`.
A source outer with row lengths `r_i` has row-layer parent of lengths `P r_i + v` and gaps `v`; a
fine parent of row lengths `Q s_j + t` and gaps `Q h_j + t`.  Matching a gap and a row length
gives `v = Q h + t` and `P r + v = Q s + t`.

* `dvd_row_of_gap`: these force `B ∣ r`.
* `not_dvd_of_column`: for a column source of length at least two the matching reads
  `P + v = Q s + t`, which forces `Q ∣ P`, hence `B = 1`.

Sorry-free.
-/

namespace SkewRibbonPeriod

/-- A source row length is divisible by the smaller ratio term. -/
theorem dvd_row_of_gap {A B g r v t h s : ℕ} (hg : 0 < g) (hcop : Nat.Coprime A B)
    (hv : v = B * g * h + t) (hr : A * g * r + v = B * g * s + t) : B ∣ r := by
  have h1 : A * g * r = B * g * (s - h) := by
    rw [Nat.mul_sub]; omega
  have h2 : A * r = B * (s - h) := by
    have : g * (A * r) = g * (B * (s - h)) := by
      calc g * (A * r) = A * g * r := by ring
        _ = B * g * (s - h) := h1
        _ = g * (B * (s - h)) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg this
  exact hcop.symm.dvd_of_dvd_mul_left ⟨s - h, h2⟩

/-- A column source of at least two cells cannot match: `Q ∣ P` forces `B = 1`. -/
theorem not_dvd_of_column {A B g v t h s : ℕ} (hg : 0 < g) (hcop : Nat.Coprime A B)
    (hB : 2 ≤ B) (hv : v = B * g * h + t) (hr : A * g + v = B * g * s + t) : False := by
  have hh : h < s := by
    by_contra hc
    have : B * g * s ≤ B * g * h := Nat.mul_le_mul_left _ (by omega)
    have : 0 < A * g := Nat.mul_pos (by
      rcases Nat.eq_zero_or_pos A with h0 | h0
      · subst h0; simp at hcop; omega
      · exact h0) hg
    omega
  have h1 : A * g = B * g * (s - h) := by
    rw [Nat.mul_sub]; omega
  have h2 : A = B * (s - h) := by
    have : g * A = g * (B * (s - h)) := by
      calc g * A = A * g := by ring
        _ = B * g * (s - h) := h1
        _ = g * (B * (s - h)) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg this
  have hd : B ∣ A := ⟨s - h, h2⟩
  have := Nat.Coprime.eq_one_of_dvd hcop.symm hd
  omega

end SkewRibbonPeriod
