/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CopyDriver.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.CopyGlue

/-!
# The driver `z^p b` as an exact derivation of `Λ`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:cell-blocks`, `eq:free-first`): "Differentiate this congruence logarithmically
with the positive driver `z^p u`."

* `exists_integral_multiple`: a finite family of fractions of `Λ` has a common denominator;
* `exists_driver`: for `ψ ∈ Λ[[z]]` with `ψ_0 = 0` there is a `ℤ`-derivation `D₀` of `Λ` with
  `serD (extendDer D₀) 𝓗 = 𝓗 ψ` in every degree (`D₀ h_n = ∑_k h_{n-k} ψ_k`), so `IsVariation`
  holds for every `m`;
* `freeFirst_of_scaled`: the identity `B_1^σ b = T_σ b` follows from the same for `c • b`, `c ≠ 0`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon PowerSeries

theorem exists_integral_multiple {ι : Type*} [Finite ι] (b : ι → LambdaField) :
    ∃ den : Lambda, den ≠ 0 ∧ ∃ b' : ι → Lambda,
      ∀ i, algebraMap Lambda LambdaField (b' i) = algebraMap Lambda LambdaField den * b i := by
  obtain ⟨a, ha⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors Lambda) b
  choose b' hb' using ha
  refine ⟨(a : Lambda), nonZeroDivisors.coe_ne_zero a, b', fun i => ?_⟩
  rw [hb' i, Algebra.smul_def]

/-- **The driver as an exact derivation.** -/
theorem exists_driver (ψ : PowerSeries Lambda) (h0 : coeff 0 ψ = 0) :
    ∃ D₀ : Derivation ℤ Lambda Lambda, ∀ n,
      coeff n (serD (extendDer D₀) jtSeries) =
        coeff n (jtSeries * PowerSeries.map (algebraMap Lambda LambdaField) ψ) := by
  refine ⟨letterBasedDer fun j => ∑ k ∈ Finset.range ((j : ℕ) + 1), hPos k * coeff ((j : ℕ) - k) ψ,
    fun n => ?_⟩
  rw [coeff_serD]
  simp only [jtSeries, coeff_mk, hh_natCast]
  rw [extendDer_algebraMap]
  have hmul : coeff n (PowerSeries.mk (fun i => algebraMap Lambda LambdaField (hPos i)) *
      PowerSeries.map (algebraMap Lambda LambdaField) ψ) =
      algebraMap Lambda LambdaField (∑ k ∈ Finset.range (n + 1), hPos k * coeff (n - k) ψ) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [coeff_mk, coeff_map, map_mul]
  rw [hmul]
  congr 1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hPos_zero, h0]
  · rw [letterBasedDer_hPos _ n hn]
    rfl

/-- **The exact driver `z^p b'` for a `Λ`-vector `b'`**: `IsVariation` in every degree. -/
theorem exists_driver_vec {w : ℕ} (p : ℕ) (hp : 0 < p) (b' : Fin (w + 1) → Lambda) :
    ∃ D₀ : Derivation ℤ Lambda Lambda, ∀ m, IsVariation (extendDer D₀) m jtSeries
      ((PowerSeries.X : PowerSeries LambdaField) ^ p *
        ofVec w (fun i => algebraMap Lambda LambdaField (b' i))) := by
  obtain ⟨D₀, hD⟩ := exists_driver ((PowerSeries.X : PowerSeries Lambda) ^ p * ofVec w b')
    (by rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega)])
  refine ⟨D₀, fun m n _ => ?_⟩
  rw [hD n]
  congr 2
  ext k
  simp only [coeff_map, PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · by_cases hk : k - p < w + 1
    · simp [coeff_ofVec_of_lt _ hk]
    · simp [coeff_ofVec_of_not_lt _ hk]
  · simp

/-- **Scaling**: `B_1^σ b = T_σ b` follows from `B_1^σ (c • b) = T_σ (c • b)` for `c ≠ 0`. -/
theorem freeFirst_of_scaled {w : ℕ} {B T : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    {b : Fin (w + 1) → LambdaField} {c : LambdaField} (hc : c ≠ 0)
    (h : B.mulVec (c • b) = T.mulVec (c • b)) : B.mulVec b = T.mulVec b := by
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul] at h
  exact smul_right_injective _ hc h

end SkewRestorationClock.Cell
