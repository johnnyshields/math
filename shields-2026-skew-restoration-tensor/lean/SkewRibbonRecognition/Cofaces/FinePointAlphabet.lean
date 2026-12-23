-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/FinePointAlphabet.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/FinePointAlphabet.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/FinePointAlphabet.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.FinePointG
import SkewRibbonRecognition.Cofaces.MixedF1Eval

/-!
# The alphabet of the fine point agrees with the letters below the top row

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-pair`: at the fine point of
`finePoint`, the alphabet `P' / G'` of the wave-free chart equals the letters `hk` below the span
of `J`, provided the vector `Gp` satisfies the row equations of `J` below the span.

* `pointAlphabet_finePoint`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison

variable {K : Type*} [Field K] {L : LandingData}

theorem finePco_eq_antidiagonal (hk Gp : ℤ → K) (hneg : ∀ m < 0, hk m = 0)
    (hGs : ∀ y, y ∉ betaY L.μ.E → Gp y = 0) (hY0 : ∀ y ∈ betaY L.μ.E, 0 ≤ y) (x : ℕ) :
    finePco L hk Gp x = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal x, Gp p.1 * hk p.2 := by
  classical
  unfold finePco
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only
  have hI : ∑ a ∈ Finset.range (x + 1), Gp (a : ℤ) * hk (((x - a : ℕ) : ℤ)) =
      ∑ y ∈ (Finset.range (x + 1)).image (fun a : ℕ => (a : ℤ)), Gp y * hk ((x : ℤ) - y) := by
    rw [Finset.sum_image (fun a _ b _ h => by exact_mod_cast h)]
    refine Finset.sum_congr rfl fun a ha => ?_
    have := Finset.mem_range.mp ha
    congr 2
    push_cast [Nat.cast_sub (by omega : a ≤ x)]
    ring
  rw [hI]
  set I := (Finset.range (x + 1)).image (fun a : ℕ => (a : ℤ))
  have h1 : ∑ y ∈ betaY L.μ.E ∩ I, Gp y * hk ((x : ℤ) - y) =
      ∑ y ∈ betaY L.μ.E, Gp y * hk ((x : ℤ) - y) := by
    refine Finset.sum_subset Finset.inter_subset_left fun y hy hn => ?_
    have hy0 := hY0 y hy
    have : (x : ℤ) < y := by
      by_contra hle
      apply hn
      refine Finset.mem_inter.mpr ⟨hy, Finset.mem_image.mpr ⟨y.toNat, ?_, by omega⟩⟩
      rw [Finset.mem_range]; omega
    rw [hneg _ (by omega), mul_zero]
  have h2 : ∑ y ∈ betaY L.μ.E ∩ I, Gp y * hk ((x : ℤ) - y) =
      ∑ y ∈ I, Gp y * hk ((x : ℤ) - y) := by
    refine Finset.sum_subset Finset.inter_subset_right fun y hy hn => ?_
    have : y ∉ betaY L.μ.E := fun h => hn (Finset.mem_inter.mpr ⟨h, hy⟩)
    rw [hGs y this, zero_mul]
  rw [← h1, h2]


section Alphabet

variable (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) {s t : ℤ} (hph : L.μ.IsPhases s t)
include hc hW hph

/-- **The alphabet of the fine point is the letters below the span of `J`.** -/
theorem pointAlphabet_finePoint (hk Gp : ℤ → K) (hneg : ∀ m < 0, hk m = 0)
    (hGt : Gp t = 1) (hGs : ∀ y, y ∉ betaY L.μ.E → Gp y = 0)
    (hY0 : ∀ y ∈ betaY L.μ.E, 0 ≤ y) (h0 : Gp 0 ≠ 0)
    (hrows : ∀ x ∈ betaX L.μ.E, x < span L.μ.E → ∑ y ∈ betaY L.μ.E, Gp y * hk (x - y) = 0)
    (n : ℤ) (hn0 : 0 ≤ n) (hn : n < span L.μ.E) :
    pointAlphabet (finePoint L hk Gp) s.toNat t.toNat n = hk n := by
  classical
  set P' := chartBaseP L (finePoint L hk Gp) s.toNat with hP'
  set G' := chartBaseG L (finePoint L hk Gp) s.toNat t.toNat with hG'
  have hcG : ∀ a : ℕ, G'.coeff a = Gp a := coeff_chartBaseG_finePoint hc hW hph hk Gp hGt hGs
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
      hP', coeff_chartBaseP_finePoint hc hW hph hk Gp x]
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
