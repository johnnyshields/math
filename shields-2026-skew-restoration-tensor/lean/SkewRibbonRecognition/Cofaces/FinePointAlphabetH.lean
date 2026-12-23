-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/FinePointAlphabetH.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/FinePointAlphabetH.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/FinePointAlphabetH.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.FinePointAlphabet
import SkewRibbonRecognition.Cofaces.FinePointGH

/-!
# The alphabet of the fine point agrees with the letters below the top row, at either phases

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-pair`: `pointAlphabet_finePoint`
for phases of either kind (`HasPhases`), the empty finer included.

* `pointAlphabet_finePointH`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison

variable {K : Type*} [Field K] {L : LandingData}

section Alphabet

variable (hc : L.μ.case = .a) {s t : ℤ} (hph : L.μ.HasPhases s t)
include hc hph

/-- **The alphabet of the fine point is the letters below the span of `J`.** -/
theorem pointAlphabet_finePointH (hk Gp : ℤ → K) (hneg : ∀ m < 0, hk m = 0)
    (hGt : Gp t = 1) (hGs : ∀ y, y ∉ betaY L.μ.E → Gp y = 0)
    (hY0 : ∀ y ∈ betaY L.μ.E, 0 ≤ y) (h0 : Gp 0 ≠ 0)
    (hrows : ∀ x ∈ betaX L.μ.E, x < span L.μ.E → ∑ y ∈ betaY L.μ.E, Gp y * hk (x - y) = 0)
    (n : ℤ) (hn0 : 0 ≤ n) (hn : n < span L.μ.E) :
    pointAlphabet (finePoint L hk Gp) s.toNat t.toNat n = hk n := by
  classical
  set P' := chartBaseP L (finePoint L hk Gp) s.toNat with hP'
  set G' := chartBaseG L (finePoint L hk Gp) s.toNat t.toNat with hG'
  have hcG : ∀ a : ℕ, G'.coeff a = Gp a := coeff_chartBaseG_finePointH hc hph hk Gp hGt hGs
  have hG0 : PowerSeries.constantCoeff (G' : PowerSeries K) ≠ 0 := by
    rw [Polynomial.constantCoeff_coe, hcG 0]; simpa using h0
  set Hs : PowerSeries K := PowerSeries.mk fun m => hk m with hHs
  set N := (span L.μ.E : ℕ) with hN
  have hcoef : ∀ x : ℕ, x < N → PowerSeries.coeff x (P' : PowerSeries K) =
      PowerSeries.coeff x ((G' : PowerSeries K) * Hs) := by
    intro x hx
    rw [Polynomial.coeff_coe, PowerSeries.coeff_mul]
    simp only [Polynomial.coeff_coe, hHs, PowerSeries.coeff_mk, hcG]
    rw [← finePco_eq_antidiagonal hk Gp hneg hGs hY0 x,
      hP', coeff_chartBaseP_finePointH hc hph hk Gp x]
    by_cases hX : (x : ℤ) ∈ betaX L.μ.E
    · rw [if_neg (fun h => h.2 hX)]
      exact (hrows _ hX (by exact_mod_cast hx)).symm
    · rw [if_pos ⟨by exact_mod_cast hx, hX⟩]
  have hdvd : (PowerSeries.X ^ N : PowerSeries K) ∣ (P' : PowerSeries K) - (G' : PowerSeries K) * Hs := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro d hd
    rw [map_sub, hcoef d hd, sub_self]
  obtain ⟨T, hT⟩ := hdvd
  have hinv : (G' : PowerSeries K) * (G' : PowerSeries K)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ hG0
  have hmain : (P' : PowerSeries K) * (G' : PowerSeries K)⁻¹ =
      Hs + PowerSeries.X ^ N * (T * (G' : PowerSeries K)⁻¹) := by
    have : (P' : PowerSeries K) = (G' : PowerSeries K) * Hs + PowerSeries.X ^ N * T := by
      linear_combination hT
    rw [this]
    linear_combination Hs * hinv
  unfold pointAlphabet
  rw [if_neg (by omega)]
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn0
  simp only [Int.toNat_natCast]
  rw [hmain, map_add, PowerSeries.coeff_X_pow_mul', if_neg (by
    have : (m : ℤ) < (span L.μ.E : ℤ) := hn
    simp only [hN]; omega), add_zero, hHs, PowerSeries.coeff_mk]

end Alphabet

end SkewRibbonRecognition
