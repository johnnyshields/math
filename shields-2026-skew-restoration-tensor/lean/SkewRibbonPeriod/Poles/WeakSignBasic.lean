-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Poles/WeakSignBasic.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Poles/WeakSignBasic.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Poles/WeakSignBasic.lean (dependency closure of the cell admission)
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sign exponent and the diagonal specialization of weak Jacobi--Trudi entries

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `lem:weak-sign`).

The exponent `η(X, Y) = #{(i, j) : i ≥ j, X_i > Y_j}`, and the specialization `h₀ = 1`,
`h_z = -T^{B^z}` of a Jacobi--Trudi entry at `T ≥ 1`, with `B` a base exceeding the matrix size.

Sorry-free.
-/

namespace SkewRibbonPeriod

/-- The exponent `η(X, Y)` of `lem:weak-sign`, as a double sum of indicators. -/
def etaSum {n : ℕ} (X Y : Fin n → ℤ) : ℕ :=
  ∑ i, ∑ j, if j ≤ i ∧ Y j < X i then 1 else 0

theorem etaSum_eq_card {n : ℕ} (X Y : Fin n → ℤ) :
    etaSum X Y = (Finset.univ.filter fun p : Fin n × Fin n => p.2 ≤ p.1 ∧ Y p.2 < X p.1).card := by
  rw [Finset.card_filter, etaSum, Fintype.sum_prod_type]

/-- The specialized Jacobi--Trudi entry: `0` below zero, `h₀ = 1`, and `h_z = -T^{B^z}`. -/
noncomputable def hR (T : ℝ) (B : ℕ) (z : ℤ) : ℝ :=
  if z < 0 then 0 else if z = 0 then 1 else -(T ^ (B ^ z.toNat))

/-- The specialized weak Jacobi--Trudi matrix of two lists. -/
noncomputable def wMat (T : ℝ) (B : ℕ) {n : ℕ} (X Y : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => hR T B (X i - Y j)

theorem hR_of_pos {T : ℝ} {B : ℕ} {z : ℤ} (hz : 0 < z) :
    hR T B z = -(T ^ (B ^ z.toNat)) := by
  simp [hR, show ¬ z < 0 by omega, show z ≠ 0 by omega]

theorem hR_of_neg {T : ℝ} {B : ℕ} {z : ℤ} (hz : z < 0) : hR T B z = 0 := by
  simp [hR, hz]

theorem hR_zero {T : ℝ} {B : ℕ} : hR T B 0 = 1 := by
  simp [hR]

theorem abs_hR_le {T : ℝ} (hT : 1 ≤ T) {B : ℕ} (hB : 1 ≤ B) {z : ℤ} {w : ℕ} (hz : z ≤ w) :
    |hR T B z| ≤ T ^ (B ^ w) := by
  have hT0 : 0 < T := by linarith
  rcases lt_trichotomy z 0 with h | h | h
  · rw [hR_of_neg h, abs_zero]; positivity
  · rw [h, hR_zero, abs_one]
    exact one_le_pow₀ hT
  · rw [hR_of_pos h, abs_neg, abs_of_pos (by positivity)]
    apply pow_le_pow_right₀ hT
    apply Nat.pow_le_pow_right hB
    omega

end SkewRibbonPeriod
