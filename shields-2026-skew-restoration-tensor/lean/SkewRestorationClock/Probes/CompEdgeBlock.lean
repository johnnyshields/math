/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/CompEdgeBlock.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Probes.CompEdge
import SkewRestorationClock.Ribbon.EdgeCommon
import Mathlib.Tactic.NoncommRing

/-!
# `eq:edge` on the compensated columns

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof): "test the differentiated projection `eq:motion` on the columns
`M_{1/W} E_{I_i}` ... On that interval their blocks are `C` and `A_i C`, with `C` the same invertible
local multiplier on both boards and `A_i = P[I_i, I_i]`. ... canceling `C` gives `eq:edge`."

* `blk_comp_diag`: the block of `K = P N` on a window is the block of `P` times the block `C` of `N`
  (C1, from the vanishing of the rows of `P` on later bands).
* `comp_motion_block`: under `CompCuts` and the start of `P f` at `s`, the block between the two windows
  of `(motionExpr P u s) N` is the right side of `eq:edge` times `C` (the compensated column test).
* `edge_block_of_comp`: if moreover the rows of `motionExpr P u s` on the second window vanish on the
  columns after the first window (`MotionRowsLocal`), `C` cancels and the block of `motionExpr` is
  the right side of `eq:edge`: the conclusion of `Operators.edge_block` with the compensated
  cuts in place of `EdgeCuts`.
-/

namespace SkewRestorationClock.Operators

open Matrix Finset PowerSeries SkewRestorationClock.Ribbon

variable {K : Type*} [Field K] {m : ℕ}
  (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (n u : K⟦X⟧) {s ℓ a : ℕ}

/-- **C1.**  The block of `K = P N` on the window `[b, b + ℓ)` is the block of `P` times the block of
`N`, when the rows of `P` on the window vanish after the window. -/
theorem blk_comp_diag (b : ℕ) (hb : b + ℓ ≤ m + 1)
    (hrows : ∀ i k, i < ℓ → b + ℓ ≤ k → ext P (b + i) k = 0) :
    blk (P * mulMat m n) b b ℓ = blk P b b ℓ * Tmat n ℓ := by
  rw [show blk (P * mulMat m n) b b ℓ = blk P b b ℓ * blk (mulMat m n) b b ℓ from ?_]
  · congr 1
    ext i j
    simp only [blk, Matrix.of_apply, Tmat, ext_mulMat]
    have hi := i.2
    by_cases h : (j : ℕ) ≤ i
    · simp only [show b + (j : ℕ) ≤ b + i ∧ b + (i : ℕ) < m + 1 by omega, and_self, h, ↓reduceIte,
        show b + (i : ℕ) - (b + j) = (i : ℕ) - j by omega]
    · simp only [h, ↓reduceIte, show ¬ (b + (j : ℕ) ≤ b + i ∧ b + (i : ℕ) < m + 1) by omega]
  · refine block_mul _ _ _ _ _ _ hb fun i j k hk => ?_
    rcases hk with hk | hk
    · rw [ext_mulMat]
      simp only [show ¬ (b + (j : ℕ) ≤ k ∧ k < m + 1) by omega, ↓reduceIte, mul_zero]
    · rw [hrows i k i.2 hk, zero_mul]

/-- **The compensated column test.**  Under `CompCuts` and the start of `P f` at `s`, the block of
`(motionExpr P u s) N` between the two windows is the right side of `eq:edge` times the block `C` of
`N`. -/
theorem comp_motion_block (c : CompCuts P n s ℓ a)
    (hstart : ∀ k, k < s → coeff k (drive P u s) = 0) (hw : a + s + ℓ ≤ m + 1) :
    blk (motionExpr P u s * mulMat m n) (a + s) a ℓ =
      (blk P (a + s) (a + s) ℓ * Tmat u ℓ * (1 - blk P a a ℓ) + Zmat P u s ℓ * blk P a a ℓ -
        blk P (a + s) (a + s) ℓ * Zmat P u s ℓ) * Tmat n ℓ := by
  have hf : ∀ k, k < s → coeff k ((X : K⟦X⟧) ^ s * u) = 0 := fun k hk => coeff_lt_shift_mul u s hk
  have hexp : motionExpr P u s * mulMat m n =
      mulMat m (drive P u s) * (P * mulMat m n) - (P * mulMat m n) * mulMat m (drive P u s) +
        (P * mulMat m n) * mulMat m ((X : K⟦X⟧) ^ s * u) -
        P * mulMat m ((X : K⟦X⟧) ^ s * u) * (P * mulMat m n) := by
    have c1 : P * mulMat m (drive P u s) * mulMat m n = P * mulMat m n * mulMat m (drive P u s) := by
      rw [Matrix.mul_assoc, mulMat_comm (drive P u s) n, ← Matrix.mul_assoc]
    have c2 : P * mulMat m ((X : K⟦X⟧) ^ s * u) * mulMat m n =
        P * mulMat m n * mulMat m ((X : K⟦X⟧) ^ s * u) := by
      rw [Matrix.mul_assoc, mulMat_comm ((X : K⟦X⟧) ^ s * u) n, ← Matrix.mul_assoc]
    have e : motionExpr P u s * mulMat m n =
        mulMat m (drive P u s) * P * mulMat m n - P * mulMat m (drive P u s) * mulMat m n +
          P * mulMat m ((X : K⟦X⟧) ^ s * u) * mulMat m n -
          P * mulMat m ((X : K⟦X⟧) ^ s * u) * P * mulMat m n := by
      unfold motionExpr
      noncomm_ring
    rw [e, c1, c2]
    noncomm_ring
  rw [hexp, blk_comp_edge P n c _ _ hstart hf hw,
    blk_mulMat_shift s ℓ a _ hstart hw, blk_mulMat_f u s ℓ a hw]
  have hK0 := blk_comp_diag P n a (by omega) (fun i k hi hk => c.rows0 i k hi hk)
  have hK1 := blk_comp_diag P n (a + s) hw (fun i k hi hk => by
    have := c.rows1 i k hi (by omega); simpa using this)
  rw [hK0, hK1]
  have hZeq : (Matrix.of fun (i j : Fin ℓ) =>
      if (j : ℕ) ≤ i then coeff ((i : ℕ) - j + s) (drive P u s) else 0) = Zmat P u s ℓ := rfl
  rw [hZeq]
  have hZ : Zmat P u s ℓ * Tmat n ℓ = Tmat n ℓ * Zmat P u s ℓ := by
    cases ℓ with
    | zero => exact Subsingleton.elim _ _
    | succ k => rw [zmat_eq_mulMat, tmat_eq_mulMat]; exact (mulMat_comm _ _).symm
  have hT : Tmat u ℓ * Tmat n ℓ = Tmat n ℓ * Tmat u ℓ := by
    cases ℓ with
    | zero => exact Subsingleton.elim _ _
    | succ k => rw [tmat_eq_mulMat, tmat_eq_mulMat]; exact (mulMat_comm _ _).symm
  have h1 : blk P (a + s) (a + s) ℓ * Tmat n ℓ * Zmat P u s ℓ =
      blk P (a + s) (a + s) ℓ * Zmat P u s ℓ * Tmat n ℓ := by
    rw [Matrix.mul_assoc, ← hZ, ← Matrix.mul_assoc]
  have h2 : blk P (a + s) (a + s) ℓ * Tmat n ℓ * Tmat u ℓ =
      blk P (a + s) (a + s) ℓ * Tmat u ℓ * Tmat n ℓ := by
    rw [Matrix.mul_assoc, ← hT, ← Matrix.mul_assoc]
  rw [h1, h2]
  noncomm_ring

/-- The rows of `motionExpr P u s` on the second window vanish on the columns after the first
window. -/
def MotionRowsLocal (u : K⟦X⟧) (s ℓ a : ℕ) : Prop :=
  ∀ i k, i < ℓ → a + ℓ ≤ k → ext (motionExpr P u s) (a + s + i) k = 0

/-- **`Operators.edge_block` with the compensated cuts.**  Under `CompCuts`, the start of `P f` at
`s`, a unit `N` (`constantCoeff n ≠ 0`) and `MotionRowsLocal`, the block of `motionExpr P u s`
between the two windows is the right side of `eq:edge`: `C` cancels. -/
theorem edge_block_of_comp (c : CompCuts P n s ℓ a) (hn : constantCoeff n ≠ 0)
    (hstart : ∀ k, k < s → coeff k (drive P u s) = 0) (hw : a + s + ℓ ≤ m + 1)
    (hloc : MotionRowsLocal P u s ℓ a) :
    blk (motionExpr P u s) (a + s) a ℓ =
      blk P (a + s) (a + s) ℓ * Tmat u ℓ * (1 - blk P a a ℓ) + Zmat P u s ℓ * blk P a a ℓ -
        blk P (a + s) (a + s) ℓ * Zmat P u s ℓ := by
  have h1 := comp_motion_block P n u c hstart hw
  have h2 : blk (motionExpr P u s * mulMat m n) (a + s) a ℓ =
      blk (motionExpr P u s) (a + s) a ℓ * Tmat n ℓ := by
    rw [show blk (motionExpr P u s * mulMat m n) (a + s) a ℓ =
      blk (motionExpr P u s) (a + s) a ℓ * blk (mulMat m n) a a ℓ from ?_]
    · congr 1
      ext i j
      simp only [blk, Matrix.of_apply, Tmat, ext_mulMat]
      have hi := i.2
      by_cases h : (j : ℕ) ≤ i
      · simp only [show a + (j : ℕ) ≤ a + i ∧ a + (i : ℕ) < m + 1 by omega, and_self, h,
          ↓reduceIte, show a + (i : ℕ) - (a + j) = (i : ℕ) - j by omega]
      · simp only [h, ↓reduceIte, show ¬ (a + (j : ℕ) ≤ a + i ∧ a + (i : ℕ) < m + 1) by omega]
    · refine block_mul _ _ _ _ _ _ (by omega) fun i j k hk => ?_
      rcases hk with hk | hk
      · rw [ext_mulMat]
        simp only [show ¬ (a + (j : ℕ) ≤ k ∧ k < m + 1) by omega, ↓reduceIte, mul_zero]
      · rw [hloc i k i.2 hk, zero_mul]
  rw [h2] at h1
  cases ℓ with
  | zero => exact Subsingleton.elim _ _
  | succ k =>
    rw [tmat_eq_mulMat] at h1
    have hu : IsUnit (mulMat k n) := isUnit_mulMat (by simpa using Ne.isUnit hn)
    exact (hu.mul_left_inj).mp h1

end SkewRestorationClock.Operators
