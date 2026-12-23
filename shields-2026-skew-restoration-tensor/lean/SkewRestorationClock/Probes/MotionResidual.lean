/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/MotionResidual.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Probes.CompEdgeBlock

/-!
# The rows of the motion on the second window: the residual

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof): "Thus the rows on `I_{i+1}` use just the indicated blocks and canceling `C`
gives `eq:edge`."

`MotionRowsLocal` asks that the rows of `motionExpr P u s` on the second window `[a + s, a + s + ℓ)`
vanish on the columns from `a + ℓ`.  `CompCuts` (rows of `P` on both windows vanish on later bands) and
the start of `g = P f` and `f` at `s` kill every term of the row except the two sums over the rows
before the first window:
`MotionResidual`: `Σ_{t < a} (M_g - P M_f)[r, t] P[t, k] = 0`.
`motionRowsLocal_of_residual` shows `MotionRowsLocal` follows from `CompCuts`, the starts and this
residual; `CompCuts` says nothing of `P[t, k]` for `t < a`, so the residual is the exact extra input.
-/

namespace SkewRestorationClock.Operators

open Matrix Finset PowerSeries SkewRestorationClock.Ribbon

variable {K : Type*} [Field K] {m : ℕ}

/-- **The residual of the motion rows on the second window.**  The combination `M_g - P M_f` of the rows
of the second window, against the entries of `P` in rows before the first window, vanishes on the
columns from `a + ℓ`. -/
def MotionResidual (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (g f : K⟦X⟧) (s ℓ a : ℕ) : Prop :=
  ∀ i k, i < ℓ → a + ℓ ≤ k →
    ∑ t ∈ range a, (ext (mulMat m g) (a + s + i) t - ext (P * mulMat m f) (a + s + i) t) *
      ext P t k = 0

/-- A row of a matrix `X` supported before `a + ℓ` against `P`: the terms in the first window vanish by
the rows of `P`. -/
theorem sum_ext_mul_window (P X : Matrix (Fin (m + 1)) (Fin (m + 1)) K) {ℓ a : ℕ} (r k : ℕ)
    (ha : a ≤ m + 1) (hr : ∀ i, i < ℓ → a + ℓ ≤ k → ext P (a + i) k = 0) (hk : a + ℓ ≤ k)
    (hX : ∀ t, a + ℓ ≤ t → ext X r t = 0) :
    ∑ t ∈ range (m + 1), ext X r t * ext P t k = ∑ t ∈ range a, ext X r t * ext P t k := by
  refine (Finset.sum_subset (Finset.range_subset_range.2 ha) fun t _ ht => ?_).symm
  have ht' : a ≤ t := by simpa using ht
  by_cases h : a + ℓ ≤ t
  · rw [hX t h, zero_mul]
  · rw [show t = a + (t - a) by omega, hr (t - a) (by omega) hk, mul_zero]

/-- The second-window rows of `P M_h`, for `h` starting at `s`, vanish on the columns from `a + ℓ`. -/
theorem ext_mul_mulMat_zero (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (h : K⟦X⟧) {s ℓ a : ℕ}
    (hh : ∀ k, k < s → coeff k h = 0)
    (rows1 : ∀ i k, i < ℓ → a + s + ℓ ≤ k → ext P (a + s + i) k = 0) (i k : ℕ) (hi : i < ℓ)
    (hk : a + ℓ ≤ k) : ext (P * mulMat m h) (a + s + i) k = 0 := by
  rw [ext_mul]
  refine Finset.sum_eq_zero fun q _ => ?_
  by_cases hq : a + s + ℓ ≤ q
  · rw [rows1 i q hi hq, zero_mul]
  · rw [ext_mulMat]
    split_ifs with h1
    · rw [hh _ (by omega), mul_zero]
    · rw [mul_zero]

/-- **`MotionRowsLocal` from the rows of `P` on the two windows, the starts at `s`, and the residual.** -/
theorem motionRowsLocal_of_rows (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (u : K⟦X⟧)
    {s ℓ a : ℕ}
    (rows0 : ∀ i k, i < ℓ → a + ℓ ≤ k → ext P (a + i) k = 0)
    (rows1 : ∀ i k, i < ℓ → a + s + ℓ ≤ k → ext P (a + s + i) k = 0) (ha : a ≤ m + 1)
    (hg : ∀ k, k < s → coeff k (drive P u s) = 0)
    (hres : MotionResidual P (drive P u s) ((X : K⟦X⟧) ^ s * u) s ℓ a) :
    MotionRowsLocal P u s ℓ a := by
  intro i k hi hk
  have hf : ∀ k, k < s → coeff k ((X : K⟦X⟧) ^ s * u) = 0 := by
    intro k hk
    rw [coeff_X_pow_mul']
    simp [show ¬ s ≤ k by omega]
  have hMg : ∀ t, a + ℓ ≤ t → ext (mulMat m (drive P u s)) (a + s + i) t = 0 := by
    intro t ht
    rw [ext_mulMat]
    split_ifs with h1
    · rw [hg _ (by omega)]
    · rfl
  have hPf : ∀ t, a + ℓ ≤ t → ext (P * mulMat m ((X : K⟦X⟧) ^ s * u)) (a + s + i) t = 0 :=
    fun t ht => ext_mul_mulMat_zero P _ hf rows1 i t hi ht
  have hA := sum_ext_mul_window P (mulMat m (drive P u s)) (a + s + i) k ha (fun i' hi' _ => rows0 i' k hi' hk) hk hMg
  have hD := sum_ext_mul_window P (P * mulMat m ((X : K⟦X⟧) ^ s * u)) (a + s + i) k ha (fun i' hi' _ => rows0 i' k hi' hk) hk hPf
  have hB := ext_mul_mulMat_zero P _ hg rows1 i k hi hk
  have hC := ext_mul_mulMat_zero P _ hf rows1 i k hi hk
  have hr := hres i k hi hk
  unfold motionExpr
  rw [Matrix.mul_sub, Matrix.mul_one, ext_add, ext_sub, ext_sub, hB, hC,
    ext_mul (mulMat m (drive P u s)) P, ext_mul (P * mulMat m ((X : K⟦X⟧) ^ s * u)) P, hA, hD]
  simp only [sub_mul, Finset.sum_sub_distrib] at hr
  linear_combination hr

/-- **`MotionRowsLocal` from `CompCuts`, the starts at `s`, and the residual.** -/
theorem motionRowsLocal_of_residual (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (n u : K⟦X⟧)
    {s ℓ a : ℕ} (c : CompCuts P n s ℓ a) (ha : a ≤ m + 1)
    (hg : ∀ k, k < s → coeff k (drive P u s) = 0)
    (hres : MotionResidual P (drive P u s) ((X : K⟦X⟧) ^ s * u) s ℓ a) :
    MotionRowsLocal P u s ℓ a :=
  motionRowsLocal_of_rows P u c.rows0 c.rows1 ha hg hres

/-- **Disjoint supports give the residual.**  If for every row `t` before the first window and every
column `k` from `a + ℓ`, either `P[t, k] = 0` or the coefficient `(M_g - P M_f)[r, t]` vanishes on all
rows `r` of the second window, the residual holds. -/
theorem motionResidual_of_support (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (g f : K⟦X⟧)
    {s ℓ a : ℕ}
    (h : ∀ i k t, i < ℓ → a + ℓ ≤ k → t < a →
      ext P t k = 0 ∨ ext (mulMat m g) (a + s + i) t - ext (P * mulMat m f) (a + s + i) t = 0) :
    MotionResidual P g f s ℓ a := by
  intro i k hi hk
  refine Finset.sum_eq_zero fun t ht => ?_
  rcases h i k t hi hk (by simpa using ht) with h0 | h0
  · rw [h0, mul_zero]
  · rw [h0, zero_mul]

end SkewRestorationClock.Operators
