/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/OrderedRead3.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.OrderedRead2

/-!
# The six readings as sums over the reach `s`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:ordered-step`, `eq:ordered-terms`).  Each of the six operators of `eq:ordered-motion`,
applied to `z^j` and read at `z^m` with `m + h + T = j + ℓ`, is a sum over the window
`[-(m + p), 2p]` of reaches `s`, with `t = h + T - s`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ} {Z C Ct Cp : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {h T ℓ j m : ℕ}

section
variable (hp : 0 < p) (hℓ : ℓ < p) (hj : j < p) (hm : m + h + T = j + ℓ)
include hp hℓ hj hm

theorem win_one :
    coeff m (cycApply (phaseMat p (cycApply Z (X ^ ℓ)) * C) (X ^ j)) =
      ∑ s ∈ Finset.Icc (-((m : ℤ) + p)) (2 * p),
        Lv p Z s ℓ * Lv p C ((h : ℤ) + T - s) j := by
  rw [read_leftMul hp]
  refine Eq.trans ?_ (sum_range_dec (fun s => Lv p Z s ℓ * Lv p C ((h : ℤ) + T - s) j) ℓ (m + 1)
    (-((m : ℤ) + p)) (2 * p) (by omega) (by omega) ?_)
  · refine Finset.sum_congr rfl fun a ha => ?_
    have ha' := Finset.mem_range.mp ha
    simp only [Lv, sLevel_eq_sZ hp]
    exact congrArg₂ (· * ·) (sZ_args (by omega) (by omega)) (sZ_args (by omega) (by omega))
  · intro s _ hs
    rcases hs with hs | hs
    · have : Lv p C ((h : ℤ) + T - s) j = 0 := Lv_zero_of_neg hp C hj (by omega)
      rw [this, mul_zero]
    · have : Lv p Z s ℓ = 0 := Lv_zero_of_neg hp Z hℓ (by omega)
      rw [this, zero_mul]

theorem win_two :
    coeff m (cycApply (Ct * phaseMat p (cycApply Z (X ^ ℓ))) (X ^ j)) =
      ∑ s ∈ Finset.Icc (-((m : ℤ) + p)) (2 * p),
        Lv p Z s ℓ * Lv p Ct ((h : ℤ) + T - s) (j + ℓ - s) := by
  rw [read_rightMul hp]
  refine Eq.trans ?_ (sum_range_dec
    (fun s => Lv p Z s ℓ * Lv p Ct ((h : ℤ) + T - s) (j + ℓ - s)) ℓ (m + p)
    (-((m : ℤ) + p)) (2 * p) (by omega) (by omega) ?_)
  · refine Finset.sum_congr rfl fun a ha => ?_
    have ha' := Finset.mem_range.mp ha
    simp only [Lv, sLevel_eq_sZ hp]
    exact congrArg₂ (· * ·) (sZ_args (by omega) (by omega)) (sZ_args (by omega) (by omega))
  · intro s _ hs
    rcases hs with hs | hs
    · have : Lv p Ct ((h : ℤ) + T - s) (j + ℓ - s) = 0 := Lv_zero_of_ge hp Ct (by omega) _
      rw [this, mul_zero]
    · have : Lv p Z s ℓ = 0 := Lv_zero_of_neg hp Z hℓ (by omega)
      rw [this, zero_mul]

theorem win_three :
    coeff m (cycApply (phaseMat p (cycApply Ct (X ^ ℓ)) * Z) (X ^ j)) =
      ∑ s ∈ Finset.Icc (-((m : ℤ) + p)) (2 * p),
        Lv p Ct ((h : ℤ) + T - s) ℓ * Lv p Z s j := by
  rw [read_leftMul hp]
  refine Eq.trans ?_ (sum_range_inc (fun s => Lv p Ct ((h : ℤ) + T - s) ℓ * Lv p Z s j)
    ((h : ℤ) + T - ℓ) (m + 1) (-((m : ℤ) + p)) (2 * p) (by omega) (by omega) ?_)
  · refine Finset.sum_congr rfl fun a ha => ?_
    have ha' := Finset.mem_range.mp ha
    simp only [Lv, sLevel_eq_sZ hp]
    exact congrArg₂ (· * ·) (sZ_args (by omega) (by omega)) (sZ_args (by omega) (by omega))
  · intro s _ hs
    rcases hs with hs | hs
    · have : Lv p Ct ((h : ℤ) + T - s) ℓ = 0 := Lv_zero_of_neg hp Ct hℓ (by omega)
      rw [this, zero_mul]
    · have : Lv p Z s j = 0 := Lv_zero_of_neg hp Z hj (by omega)
      rw [this, mul_zero]

theorem win_four :
    coeff m (cycApply (Z * phaseMat p (cycApply Cp (X ^ ℓ))) (X ^ j)) =
      ∑ s ∈ Finset.Icc (-((m : ℤ) + p)) (2 * p),
        Lv p Z s (j + ℓ - ((h : ℤ) + T - s)) * Lv p Cp ((h : ℤ) + T - s) ℓ := by
  rw [read_rightMul hp]
  refine Eq.trans ?_ (sum_range_inc
    (fun s => Lv p Z s (j + ℓ - ((h : ℤ) + T - s)) * Lv p Cp ((h : ℤ) + T - s) ℓ)
    ((h : ℤ) + T - ℓ) (m + p) (-((m : ℤ) + p)) (2 * p) (by omega) (by omega) ?_)
  · refine Finset.sum_congr rfl fun a ha => ?_
    have ha' := Finset.mem_range.mp ha
    simp only [Lv, sLevel_eq_sZ hp]
    rw [mul_comm]
    exact congrArg₂ (· * ·) (sZ_args (by omega) (by omega)) (sZ_args (by omega) (by omega))
  · intro s _ hs
    rcases hs with hs | hs
    · have : Lv p Cp ((h : ℤ) + T - s) ℓ = 0 := Lv_zero_of_neg hp Cp hℓ (by omega)
      rw [this, mul_zero]
    · have : Lv p Z s (j + ℓ - ((h : ℤ) + T - s)) = 0 := Lv_zero_of_ge hp Z (by omega) _
      rw [this, zero_mul]

theorem win_five :
    coeff m (cycApply (Z * phaseMat p (X ^ ℓ) * C) (X ^ j)) =
      ∑ s ∈ Finset.Icc (-((m : ℤ) + p)) (2 * p),
        Lv p Z s (j + ℓ - ((h : ℤ) + T - s)) * Lv p C ((h : ℤ) + T - s) j := by
  rw [read_mid hp]
  refine Eq.trans ?_ (sum_range_inc
    (fun s => Lv p Z s (j + ℓ - ((h : ℤ) + T - s)) * Lv p C ((h : ℤ) + T - s) j)
    ((h : ℤ) + T - j) (m + p) (-((m : ℤ) + p)) (2 * p) (by omega) (by omega) ?_)
  · refine Finset.sum_congr rfl fun a ha => ?_
    have ha' := Finset.mem_range.mp ha
    simp only [Lv, sLevel_eq_sZ hp]
    rw [mul_comm]
    exact congrArg₂ (· * ·) (sZ_args (by omega) (by omega)) (sZ_args (by omega) (by omega))
  · intro s _ hs
    rcases hs with hs | hs
    · have : Lv p C ((h : ℤ) + T - s) j = 0 := Lv_zero_of_neg hp C hj (by omega)
      rw [this, mul_zero]
    · have : Lv p Z s (j + ℓ - ((h : ℤ) + T - s)) = 0 := Lv_zero_of_ge hp Z (by omega) _
      rw [this, zero_mul]

theorem win_six :
    coeff m (cycApply (Ct * phaseMat p (X ^ ℓ) * Z) (X ^ j)) =
      ∑ s ∈ Finset.Icc (-((m : ℤ) + p)) (2 * p),
        Lv p Ct ((h : ℤ) + T - s) (j + ℓ - s) * Lv p Z s j := by
  rw [read_mid hp]
  refine Eq.trans ?_ (sum_range_dec
    (fun s => Lv p Ct ((h : ℤ) + T - s) (j + ℓ - s) * Lv p Z s j) j (m + p)
    (-((m : ℤ) + p)) (2 * p) (by omega) (by omega) ?_)
  · refine Finset.sum_congr rfl fun a ha => ?_
    have ha' := Finset.mem_range.mp ha
    simp only [Lv, sLevel_eq_sZ hp]
    rw [mul_comm]
    exact congrArg₂ (· * ·) (sZ_args (by omega) (by omega)) (sZ_args (by omega) (by omega))
  · intro s _ hs
    rcases hs with hs | hs
    · have : Lv p Ct ((h : ℤ) + T - s) (j + ℓ - s) = 0 := Lv_zero_of_ge hp Ct (by omega) _
      rw [this, zero_mul]
    · have : Lv p Z s j = 0 := Lv_zero_of_neg hp Z hj (by omega)
      rw [this, mul_zero]

end

end SkewRestorationClock.Domino
