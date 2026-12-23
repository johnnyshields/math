-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplRowRecord.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplRowRecord.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplRowRecord.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.ReturnedChart

/-!
# The row record as the response at a clock position

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `app:first-responses`, `ph:gradient`
(`ph:row-value`): the neutral values `T_n = [u^n] L_β` at `β = s - δ + τ r` are the coefficients of
the first responses `F_{P_i} = Λ_{i-δ}` at the clock positions `i = s + (τ + m) r`
(`rowRecord_coeff_eq_fineP`), and `T_n + G'_{(n-τ) r + δ + t}` has weight `(n - τ) r + δ`, which
never vanishes for `0 < δ < r` (`rowValue_weight_ne_zero`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries

variable {K : Type*} [CommRing K] {k : ℕ}

/-- Shifting the response series back one period multiplies it by `X` when the
new constant coefficient vanishes. -/
theorem respSeries_sub_period (h : ℤ → K) (r : ℕ) (d : ℤ) (hneg : h (d - r) = 0) :
    respSeries h r (d - r) = X * respSeries h r d := by
  ext n
  cases n with
  | zero => simpa [respSeries, coeff_zero_eq_constantCoeff_apply] using hneg
  | succ n =>
    rw [coeff_succ_X_mul]
    simp only [respSeries, coeff_mk]
    congr 1
    push_cast
    ring

/-- `Λ_{b + m r} = u^m Λ_b` for `0 ≤ b < r`. -/
theorem lambdaSeries_add_mul (h : ℤ → K) (r : ℕ) (hr : 0 < r) (s : ℤ) (B₀ C₀ : Fin k → ℤ)
    {b : ℤ} (hb0 : 0 ≤ b) (hbr : b < r) (m : ℕ) :
    lambdaSeries h r s B₀ C₀ (b + m * r) =
      X ^ m * lambdaBase h r s B₀ C₀ b := by
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  unfold lambdaSeries
  have h0 : ¬ (b + m * r < 0) := by
    have : (0 : ℤ) ≤ m * r := by positivity
    omega
  rw [if_neg h0]
  have e1 : (b + m * r) / (r : ℤ) = m := by
    rw [Int.add_mul_ediv_right _ _ hr'.ne', Int.ediv_eq_zero_of_lt hb0 hbr, zero_add]
  have e2 : (b + m * r) % (r : ℤ) = b := by
    rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt hb0 hbr]
  rw [e1, e2, Int.toNat_natCast]

/-- **The neutral values are first responses at clock positions.**  For a row `β ∈ [0, r)`, `β ≠ s`,
the coefficient `[u^n] L_β` is the coefficient `[u^{n+m}]` of `Λ_{β + m r}`, that is of the first
response `F_{P_i}` at `i = β + δ + m r`. -/
theorem rowRecord_coeff_eq_lambda (h : ℤ → K) (r : ℕ) (hr : 0 < r) (s : ℤ) (B₀ C₀ : Fin k → ℤ)
    {β : ℤ} (hb0 : 0 ≤ β) (hbr : β < r) (hbs : β ≠ s) (n m : ℕ) :
    coeff n (rowRecordAt h r s B₀ C₀ β) =
      coeff (n + m) (lambdaSeries h r s B₀ C₀ (β + m * r)) := by
  rw [lambdaSeries_add_mul h r hr s B₀ C₀ hb0 hbr m, coeff_X_pow_mul', if_pos (by omega),
    Nat.add_sub_cancel]
  unfold lambdaBase
  rw [if_neg hbs]

/-- At the principal range `0 < δ < r`, `τ = [s < δ]`, the row `β = s - δ + τ r` lies in `[0, r)`
and differs from `s`, for `0 ≤ s < r`. -/
theorem rowBeta_range {r : ℕ} {s δ : ℤ} (hs0 : 0 ≤ s) (hsr : s < r) (hδ0 : 0 < δ) (hδr : δ < r) :
    0 ≤ s - δ + (if s < δ then 1 else 0) * r ∧ s - δ + (if s < δ then 1 else 0) * r < r ∧
      s - δ + (if s < δ then 1 else 0) * r ≠ s := by
  by_cases h : s < δ
  · rw [if_pos h]; push_cast; omega
  · rw [if_neg h]; push_cast; omega

/-- **The weight of the row value never vanishes.**  `(n - τ) r + δ ≠ 0` for `0 < δ < r`,
`τ ∈ {0, 1}`. -/
theorem rowValue_weight_ne_zero {r : ℕ} {δ : ℤ} (hδ0 : 0 < δ) (hδr : δ < r) (τ n : ℕ)
    (hτ : τ ≤ 1) : ((n : ℤ) - τ) * r + δ ≠ 0 := by
  intro h
  have hr : (0 : ℤ) < r := by omega
  rcases Nat.lt_or_ge n τ with hlt | hge
  · have : n = 0 ∧ τ = 1 := by omega
    obtain ⟨rfl, rfl⟩ := this
    push_cast at h; nlinarith
  · have : (0 : ℤ) ≤ ((n : ℤ) - τ) := by omega
    nlinarith

end SkewRibbonRecognition.Comparison
