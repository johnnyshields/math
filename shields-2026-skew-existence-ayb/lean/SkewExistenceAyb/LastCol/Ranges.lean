/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The numerical inequalities of `subsec:row-promotion`

`eq:row-range` and the order `eq:displacement-order` of the ordered tests.
-/

namespace SkewExistenceAyb.LastCol

/-- **`eq:row-range`.**  For a source `U ∣ q ≤ c < b` with `U ∣ b`, `ρ = c mod U`, `L = U - ρ`
and `A = c - (c mod q)`: `A ≥ U`, `2A - c ≥ L` and `b - c ≥ L`.  The bound
`c mod q ≤ q - U + ρ` used in the paper is the first conclusion. -/
theorem row_range {U q c b : ℕ} (hq : 0 < q) (hUq : U ∣ q) (hqc : q ≤ c) (hUb : U ∣ b)
    (hcb : c < b) :
    c % q ≤ q - U + c % U ∧ U ≤ c - c % q ∧ U - c % U ≤ (c - c % q) - c % q ∧
      U - c % U ≤ b - c := by
  have hU : 0 < U := Nat.pos_of_dvd_of_pos hUq hq
  have hUle : U ≤ q := Nat.le_of_dvd hq hUq
  have hmod : c % q % U = c % U := Nat.mod_mod_of_dvd c hUq
  have hlt := Nat.mod_lt c hq
  have hρ := Nat.mod_lt c hU
  have first : c % q ≤ q - U + c % U := by
    have hdvd : U ∣ q - U - (c % q - c % U) := by
      refine Nat.dvd_sub (Nat.dvd_sub hUq dvd_rfl) ?_
      rw [← hmod]
      exact Nat.dvd_sub_mod _
    have : c % q - c % U < q := lt_of_le_of_lt (Nat.sub_le _ _) hlt
    have h2 : U ∣ q - (c % q - c % U) := by
      rw [← hmod]
      exact Nat.dvd_sub hUq (Nat.dvd_sub_mod _)
    have := Nat.le_of_dvd (by omega) h2
    omega
  have hA : q ≤ c - c % q := by
    have := Nat.le_of_dvd (by
      have : c % q < c := lt_of_lt_of_le hlt hqc
      omega) (Nat.dvd_sub_mod (n := q) c)
    exact this
  refine ⟨first, hUle.trans hA, by omega, ?_⟩
  have h : U ∣ b - (c - c % U) := Nat.dvd_sub hUb (Nat.dvd_sub_mod _)
  have hle : c % U ≤ c := Nat.mod_le _ _
  have := Nat.le_of_dvd (by omega) h
  have hbc : U ≤ b - c + c % U := by omega
  omega

/-- **`eq:displacement-order`.**  In the test of displacement `δ₀ + v` at the step `z`, an earlier
displacement `δ' = δ₀ + v - w` whose last common source is `h₀ < z` comes before `(δ₀ + z, z)` in
the lexicographic order: `δ' + h₀ ≤ δ₀ + z`, with `h₀ < z` in case of equality. -/
theorem displacement_earlier {z h₀ : ℕ} {δ₀ v w ρ : ℤ} (hz : (z : ℤ) ∣ δ₀ + ρ) (hh : h₀ ∣ z)
    (hlt : h₀ < z) (hvz : v < z) (hw : 0 ≤ w)
    (hh' : (h₀ : ℤ) ∣ δ₀ + v - w + ρ) :
    δ₀ + v - w + h₀ ≤ δ₀ + z := by
  have hhz : (h₀ : ℤ) ∣ z := Int.natCast_dvd_natCast.2 hh
  have hvw : (h₀ : ℤ) ∣ v - w := by
    have := Int.dvd_sub hh' (hhz.trans hz)
    rwa [show δ₀ + v - w + ρ - (δ₀ + ρ) = v - w by ring] at this
  have hlt' : (h₀ : ℤ) < z := by exact_mod_cast hlt
  rcases lt_or_ge w v with h | h
  · have := Int.le_of_dvd (show (0 : ℤ) < z - (v - w) by omega) (Int.dvd_sub hhz hvw)
    omega
  · omega

/-- The hypotheses of `displacement_earlier` hold together with equality in its conclusion. -/
theorem displacement_earlier_nonvacuous :
    ∃ (z h₀ : ℕ) (δ₀ v w ρ : ℤ), (z : ℤ) ∣ δ₀ + ρ ∧ h₀ ∣ z ∧ h₀ < z ∧ 0 < v ∧ v < z ∧ 0 ≤ w ∧
      (h₀ : ℤ) ∣ δ₀ + v - w + ρ ∧ δ₀ + v - w + h₀ = δ₀ + z :=
  ⟨4, 2, 4, 3, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

end SkewExistenceAyb.LastCol
