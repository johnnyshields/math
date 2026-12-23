/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.CountEnumeration
import NewtonBoundary.GapPlacement

/-!
# The interior zeros, located

Assembling the three previous modules: the Hadamard gap between the coefficient ratios
(`mlRatio_gap`), the Rouché count it supports (`zeroCount_Phi_eq`), and the identification of
that count with the enumeration (`zeroCount_eq_of_split`).

The circle is `|λ| = ((k+1)m)^m`, which the gap leaves admissible at `θ = 1/4`
(`four_mul_mlRatio_le`, `four_mul_pow_le_mlRatio`), and `2θ/(1-θ) = 2/3 < 1`.  So `Φ_m` has
exactly `k` zeros inside it, and `w_{k-1}` is the last of them.

What comes out is a two-sided bracket on the zeros in closed form, with no root extraction:

\[
  w_{k-1} \;<\; ((k+1)m)^m \;\le\; w_k ,
\]

for every `k` with `5(k+1) \le m`.  In the variable `s = λ^{1/m}` of `subsec:Newton-ML` this reads
`w_{k-1}^{1/m} < (k+1)m \le w_k^{1/m}`, and `(k+1)m` lies between the two-term zeros
`s_k ≈ (k+1/2)m` and `s_{k+1} ≈ (k+3/2)m`.  So the `(k-1)`-st zero is below the disc about
`s_{k+1}` and the `k`-th is above the disc about `s_k` — which is the index alignment, over
exactly the range the two-term asymptotic cannot reach.

The remaining range, `k` above roughly `0.12m`, is where that asymptotic does apply, and the two
overlap.

## Main results

* `zeroCount_Phi_pow` — exactly `k` zeros inside `|λ| = ((k+1)m)^m`.
* `MLSpectrumData.w_lt_pow`, `MLSpectrumData.pow_le_w` — the bracket.
-/

open Metric

namespace NewtonBoundary

variable {m : ℕ}

/-- **Exactly `k` zeros inside `|λ| = ((k+1)m)^m`.**  The Hadamard gap leaves that radius
admissible at `θ = 1/4`, which is what `zeroCount_Phi_eq` asks for. -/
theorem zeroCount_Phi_pow (hm : 1 ≤ m) {k : ℕ} (hk : 1 ≤ k) (hmk : 5 * (k + 1) ≤ m) :
    Shields.zeroCount (Phi m) 0 ((((k + 1) * m : ℕ) : ℝ) ^ m) = k := by
  have hbase : (0 : ℝ) < (((k + 1) * m : ℕ) : ℝ) := by
    have : 0 < (k + 1) * m := Nat.mul_pos (by omega) hm
    exact_mod_cast this
  have hRpos : (0 : ℝ) < (((k + 1) * m : ℕ) : ℝ) ^ m := pow_pos hbase m
  refine zeroCount_Phi_eq (θ := 1 / 4) hm hRpos (by norm_num) (by norm_num) ?_ ?_
  · -- `R ≤ r_{k+1}/4`
    have hnat := four_mul_pow_le_mlRatio hm hk hmk
    have hcast : (4 : ℝ) * (((k + 1) * m : ℕ) : ℝ) ^ m ≤ (mlRatio m (k + 1) : ℝ) := by
      have h := (Nat.cast_le (α := ℝ)).mpr hnat
      push_cast at h ⊢
      linarith
    linarith
  · -- `r_{n+1} ≤ r_k ≤ R/4` for every `n < k`
    intro n hn
    have hmono : (mlRatio m (n + 1) : ℝ) ≤ (mlRatio m k : ℝ) := by
      exact_mod_cast mlRatio_mono m (show n + 1 ≤ k by omega)
    refine le_trans hmono ?_
    have hnat := four_mul_mlRatio_le hm hmk
    have hcast : (4 : ℝ) * (mlRatio m k : ℝ) ≤ (((k + 1) * m : ℕ) : ℝ) ^ m := by
      have h := (Nat.cast_le (α := ℝ)).mpr hnat
      push_cast at h ⊢
      linarith
    linarith

namespace MLSpectrumData

/-- **The `(k-1)`-st zero is inside.**  In `s = λ^{1/m}`: `w_{k-1}^{1/m} < (k+1)m`. -/
theorem w_lt_pow (D : MLSpectrumData m) {k : ℕ} (hk : 1 ≤ k) (hmk : 5 * (k + 1) ≤ m) :
    D.w (k - 1) < (((k + 1) * m : ℕ) : ℝ) ^ m :=
  D.lt_of_zeroCount (zeroCount_Phi_pow D.one_le hk hmk) (show k - 1 < k by omega)

/-- **The `k`-th zero is outside.**  In `s = λ^{1/m}`: `(k+1)m ≤ w_k^{1/m}`. -/
theorem pow_le_w (D : MLSpectrumData m) {k : ℕ} (hk : 1 ≤ k) (hmk : 5 * (k + 1) ≤ m) :
    (((k + 1) * m : ℕ) : ℝ) ^ m ≤ D.w k :=
  D.zeroCount_le (zeroCount_Phi_pow D.one_le hk hmk) (le_refl k)

end MLSpectrumData

end NewtonBoundary
