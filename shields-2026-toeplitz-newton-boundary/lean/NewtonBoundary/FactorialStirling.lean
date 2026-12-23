/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# A Stirling lower bound for `(2m-1)!/(m-1)!`

Supporting `shields-2026-toeplitz-newton-boundary.tex`, `thm:ML-spectrum`.

`MLSpectrum.MLSpectrumData.factorial_div_le_w` puts every zero of `Φ_m` at or above
`(2m-1)!/(m-1)!`, and to compare that with the first Rouché disc one needs the ratio from below
with the *right constant*.  The geometric mean of `m, m+1, …, 2m-1` is asymptotically `4m/e`, and
`4/e = 1.4715…` against the disc edge's `1.4204…` — a margin of only `3.6%`, so a crude bound
will not do.  Pairing `k` with `3m-1-k` gives `√(2)m = 1.4142m`, which is *below* the edge; the
central-binomial route gives the right constant but loses a factor `2(2m+1)`, which the `3.6%`
only recovers past `m ≈ 250`.

Stirling with explicit constants is what carries it, and Mathlib has both halves:
`Stirling.sqrt_pi_le_stirlingSeq` is the sharp lower bound `√π ≤ stirlingSeq n`, effective at
every `n ≠ 0`, and `Stirling.stirlingSeq'_antitone` with `stirlingSeq_one` gives the upper bound
`stirlingSeq n ≤ e/√2`.  Writing `(2m-1)!/(m-1)! = (2m)!/(2·m!)` and using the sharp bound on the
numerator against the crude one on the denominator, the `√(m)` factors cancel and the constant
`√π/e = 0.652…` survives.

`Stirling` is stated for `n!` alone, so this ratio form is not in Mathlib; it is a Mathlib
candidate rather than anything special to this paper.

Sorry-free.
-/

open Real

namespace NewtonBoundary

/-- The Stirling lower bound at `n`: `n! ≥ √π·√(2n)·(n/e)^n`. -/
theorem factorial_ge_stirling {n : ℕ} (hn : n ≠ 0) :
    Real.sqrt π * (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n)
      ≤ (Nat.factorial n : ℝ) := by
  have hpos : 0 < Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by
    have hn' : (0 : ℝ) < n := by positivity
    have h1 : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr (by linarith)
    have h2 : 0 < ((n : ℝ) / Real.exp 1) ^ n := by positivity
    exact mul_pos h1 h2
  have h := Stirling.sqrt_pi_le_stirlingSeq hn
  rw [Stirling.stirlingSeq, le_div_iff₀ hpos] at h
  exact h

/-- The Stirling upper bound at `n ≥ 1`: `n! ≤ e·√n·(n/e)^n`, from the antitone sequence and its
value `e/√2` at `n = 1`. -/
theorem factorial_le_stirling {n : ℕ} (hn : n ≠ 0) :
    (Nat.factorial n : ℝ)
      ≤ (Real.exp 1 / Real.sqrt 2) * (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hpos : 0 < Real.sqrt (2 * ((k + 1 : ℕ) : ℝ))
      * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) := by
    have h1 : 0 < Real.sqrt (2 * ((k + 1 : ℕ) : ℝ)) := by
      refine Real.sqrt_pos.mpr ?_
      have : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      linarith
    have h2 : 0 < (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) := by positivity
    exact mul_pos h1 h2
  have hanti : Stirling.stirlingSeq (k + 1) ≤ Stirling.stirlingSeq 1 := by
    have := Stirling.stirlingSeq'_antitone (Nat.zero_le k)
    simpa using this
  rw [Stirling.stirlingSeq_one] at hanti
  rw [Stirling.stirlingSeq, div_le_iff₀ hpos] at hanti
  exact hanti

/-- **The ratio, from below, with the sharp constant.**  `(2m-1)!/(m-1)! ≥ (√π/e)·(4m/e)^m`. -/
theorem stirling_le_factorial_ratio {m : ℕ} (hm : 1 ≤ m) :
    (Real.sqrt π / Real.exp 1) * (4 * (m : ℝ) / Real.exp 1) ^ m
      ≤ (Nat.factorial (2 * m - 1) : ℝ) / (Nat.factorial (m - 1) : ℝ) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hepos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  -- `(2m-1)!/(m-1)! = (2m)!/(2·m!)`
  have hfac2 : Nat.factorial (2 * m) = (2 * m) * Nat.factorial (2 * m - 1) := by
    conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega]
    rw [Nat.factorial_succ, show (2 * m - 1) + 1 = 2 * m by omega]
  have hfac1 : Nat.factorial m = m * Nat.factorial (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    rw [Nat.factorial_succ, show (m - 1) + 1 = m by omega]
  have hd1 : (0 : ℝ) < (Nat.factorial (m - 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hratio : (Nat.factorial (2 * m - 1) : ℝ) / (Nat.factorial (m - 1) : ℝ)
      = (Nat.factorial (2 * m) : ℝ) / (2 * (Nat.factorial m : ℝ)) := by
    rw [hfac2, hfac1]
    push_cast
    field_simp
  rw [hratio]
  -- the two Stirling bounds
  have hlow := factorial_ge_stirling (n := 2 * m) (by omega)
  have hup := factorial_le_stirling (n := m) (by omega)
  have hsq4 : Real.sqrt (2 * ((2 * m : ℕ) : ℝ)) = 2 * Real.sqrt (m : ℝ) := by
    have : (2 : ℝ) * ((2 * m : ℕ) : ℝ) = 2 ^ 2 * (m : ℝ) := by push_cast; ring
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hsq2 : Real.sqrt (2 * (m : ℝ)) = Real.sqrt 2 * Real.sqrt (m : ℝ) :=
    Real.sqrt_mul (by norm_num) _
  have hmsq : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmR
  rw [hsq4, show ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) by push_cast; ring] at hlow
  rw [hsq2] at hup
  have hden : (0 : ℝ) < 2 * (Nat.factorial m : ℝ) := by
    have : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    linarith
  rw [le_div_iff₀ hden]
  have hL : (0 : ℝ) ≤ (Real.sqrt π / Real.exp 1) * (4 * (m : ℝ) / Real.exp 1) ^ m := by
    have : (0 : ℝ) ≤ Real.sqrt π := Real.sqrt_nonneg _
    positivity
  have hstep : (Real.sqrt π / Real.exp 1) * (4 * (m : ℝ) / Real.exp 1) ^ m
      * (2 * (Nat.factorial m : ℝ))
      ≤ (Real.sqrt π / Real.exp 1) * (4 * (m : ℝ) / Real.exp 1) ^ m
        * (2 * ((Real.exp 1 / Real.sqrt 2)
          * (Real.sqrt 2 * Real.sqrt (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m))) := by
    nlinarith [hup, hL]
  refine hstep.trans (le_trans (le_of_eq ?_) hlow)
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have hpow : (4 * (m : ℝ) / Real.exp 1) ^ m * ((m : ℝ) / Real.exp 1) ^ m
      = (2 * (m : ℝ) / Real.exp 1) ^ (2 * m) := by
    rw [← mul_pow, pow_mul]
    congr 1
    field_simp
    ring
  calc (Real.sqrt π / Real.exp 1) * (4 * (m : ℝ) / Real.exp 1) ^ m
        * (2 * ((Real.exp 1 / Real.sqrt 2)
          * (Real.sqrt 2 * Real.sqrt (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m)))
      = (Real.sqrt π * (2 * Real.sqrt (m : ℝ)))
        * ((4 * (m : ℝ) / Real.exp 1) ^ m * ((m : ℝ) / Real.exp 1) ^ m) := by
        field_simp
    _ = Real.sqrt π * (2 * Real.sqrt (m : ℝ) * (2 * (m : ℝ) / Real.exp 1) ^ (2 * m)) := by
        rw [hpow]; ring

end NewtonBoundary
