-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryResponseRows.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryResponseRows.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryResponseRows.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.ReturnedChart

/-!
# The ordinary first response at a high native row and at the protected row

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-zero`: the ordinary first
response is `F_{P_i} = Λ_{i - δ}` (`ordinaryFP`) and its first coefficient at an input `i` is read
off the extended row record.

* `coeff_one_ordinaryFP_high_row`: at the high input `i = r + b + δ` over a native row `b ≠ s`,
  `[u]Λ_{r + b} = [u^0] L_b`, the constant coefficient of the left record.
* `coeff_one_ordinaryFP_protected_row`: at the protected input `i = r + s + δ` the response is the
  constant `-1` (`Λ_s = -1`), whatever the alphabet.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

variable {K : Type*} [Field K] {k : ℕ}

/-- The extended row record at the high row `r + b` of a native row `b` is `u L_b`. -/
theorem lambdaSeries_high_row (h : ℤ → K) (r : ℕ) (s : ℤ) (B₀ C₀ : Fin k → ℤ) (b : ℤ)
    (hb0 : 0 ≤ b) (hbr : b < r) :
    lambdaSeries h r s B₀ C₀ (r + b) = PowerSeries.X * lambdaBase h r s B₀ C₀ b := by
  have hr : (0 : ℤ) < r := by omega
  have h1 : ((r : ℤ) + b) / (r : ℤ) = 1 := by
    rw [show (r : ℤ) + b = b + r * 1 by ring, Int.add_mul_ediv_left _ _ hr.ne',
      Int.ediv_eq_zero_of_lt hb0 hbr]
    simp
  have h2 : ((r : ℤ) + b) % (r : ℤ) = b := by
    rw [show (r : ℤ) + b = b + r * 1 by ring, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt hb0 hbr]
  unfold lambdaSeries
  rw [ite_eq_right (by omega), h1, h2]
  simp

/-- **`[u]Λ_{r + b} = [u^0] L_b`** at a native row `b ≠ s`. -/
theorem coeff_one_ordinaryFP_high_row (h : ℤ → K) (r : ℕ) (s δ : ℤ) (B₀ C₀ : Fin k → ℤ)
    (hinj : Function.Injective B₀) (β : Fin k) (hb0 : 0 ≤ B₀ β) (hbr : B₀ β < r)
    (hbs : B₀ β ≠ s) :
    PowerSeries.coeff 1 (ordinaryFP h r s δ B₀ C₀ (r + B₀ β + δ)) =
      PowerSeries.constantCoeff (leftRecord h r s B₀ C₀ β) := by
  classical
  unfold ordinaryFP
  rw [show (r : ℤ) + B₀ β + δ - δ = r + B₀ β by ring, lambdaSeries_high_row h r s B₀ C₀ _ hb0 hbr]
  have hex : ∃ b, B₀ b = B₀ β := ⟨β, rfl⟩
  have hch : hex.choose = β := hinj hex.choose_spec
  have hbase : lambdaBase h r s B₀ C₀ (B₀ β) = leftRecord h r s B₀ C₀ β := by
    unfold lambdaBase rowRecordAt
    rw [ite_eq_right hbs, dite_eq_left hex, hch]
  rw [hbase]
  simp

/-- **The protected input.**  At `i = r + s + δ` with `0 ≤ s < r` the response is `-1`. -/
theorem coeff_one_ordinaryFP_protected_row (h : ℤ → K) (r : ℕ) (s δ : ℤ) (B₀ C₀ : Fin k → ℤ)
    (hs0 : 0 ≤ s) (hsr : s < r) :
    PowerSeries.coeff 1 (ordinaryFP h r s δ B₀ C₀ (r + s + δ)) = -1 := by
  unfold ordinaryFP
  rw [show (r : ℤ) + s + δ - δ = r + s by ring, lambdaSeries_high_row h r s B₀ C₀ _ hs0 hsr]
  unfold lambdaBase
  rw [ite_eq_left rfl]
  simp

end SkewRibbonRecognition.Comparison
