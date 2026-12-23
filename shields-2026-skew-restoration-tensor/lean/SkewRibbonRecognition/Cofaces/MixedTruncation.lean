-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedTruncation.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedTruncation.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedTruncation.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.SplProductEq

/-!
# The truncated product depends on its factors only modulo `z^M`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers` ("use the independent own
reflected atlas `H̄ = Q/C`"): `[H̄^p C]_{<M}` depends on `H̄` only through `H̄ mod z^M`, and the
truncated product `tprod` is the truncation of the product of the series.

* `Cong`, `cong_mul`, `cong_pow`, `cong_inv`.
* `tprod_eq_trunc`, `tprod_congr`, `tprod_smul`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries Polynomial

variable {K : Type*} [Field K]

/-- Congruence of power series modulo `z^M`. -/
def Cong (M : ℕ) (x y : PowerSeries K) : Prop := (X : PowerSeries K) ^ M ∣ x - y

theorem cong_iff {M : ℕ} {x y : PowerSeries K} :
    Cong M x y ↔ ∀ n < M, coeff n x = coeff n y := by
  unfold Cong
  rw [PowerSeries.X_pow_dvd_iff]
  exact ⟨fun h n hn => sub_eq_zero.mp (by simpa using h n hn),
    fun h n hn => by simp [h n hn]⟩

theorem Cong.refl' {M : ℕ} (x : PowerSeries K) : Cong M x x := by simp [Cong]

theorem cong_mul {M : ℕ} {x x' y y' : PowerSeries K} (hx : Cong M x x') (hy : Cong M y y') :
    Cong M (x * y) (x' * y') := by
  unfold Cong at *
  have : x * y - x' * y' = (x - x') * y + x' * (y - y') := by ring
  rw [this]
  exact dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_right hy _)

theorem cong_pow {M : ℕ} {x y : PowerSeries K} (h : Cong M x y) (p : ℕ) :
    Cong M (x ^ p) (y ^ p) :=
  dvd_trans h (sub_dvd_pow_sub_pow x y p)

theorem cong_inv {M : ℕ} {x y : PowerSeries K} (hx : constantCoeff x ≠ 0)
    (hy : constantCoeff y ≠ 0) (h : Cong M x y) : Cong M x⁻¹ y⁻¹ := by
  unfold Cong at *
  have e : x⁻¹ - y⁻¹ = x⁻¹ * y⁻¹ * (y - x) := by
    have h1 : x⁻¹ * x = 1 := PowerSeries.inv_mul_cancel _ hx
    have h2 : y⁻¹ * y = 1 := PowerSeries.inv_mul_cancel _ hy
    calc x⁻¹ - y⁻¹ = x⁻¹ * (y⁻¹ * y) - (x⁻¹ * x) * y⁻¹ := by rw [h1, h2]; ring
      _ = _ := by ring
  rw [e]
  have : y - x = -(x - y) := by ring
  rw [this]
  exact dvd_mul_of_dvd_right ((dvd_neg).mpr h) _

theorem tprod_eq_trunc (M : ℕ) (S : PowerSeries K) (C : K[X]) :
    tprod M (fun k => coeff k S) C = PowerSeries.trunc M (S * (C : PowerSeries K)) := by
  ext j
  rw [coeff_tprod, PowerSeries.coeff_trunc, PowerSeries.coeff_mul]
  by_cases hj : j < M
  · rw [if_pos hj, if_pos hj]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Polynomial.coeff_coe]
  · rw [if_neg hj, if_neg hj]

theorem tprod_congr (M : ℕ) {S S' : PowerSeries K} (h : Cong M S S') (C : K[X]) :
    tprod M (fun k => coeff k S) C = tprod M (fun k => coeff k S') C := by
  rw [tprod_eq_trunc, tprod_eq_trunc]
  ext j
  rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc]
  by_cases hj : j < M
  · rw [if_pos hj, if_pos hj]
    have := cong_iff.mp (cong_mul h (Cong.refl' (C : PowerSeries K))) j hj
    exact this
  · rw [if_neg hj, if_neg hj]

theorem tprod_smul (M : ℕ) (c : K) (S : PowerSeries K) (C : K[X]) :
    tprod M (fun k => coeff k S / c) C = tprod M (fun k => coeff k (c⁻¹ • S)) C := by
  congr 1
  funext k
  simp [div_eq_inv_mul]

end SkewRibbonRecognition
