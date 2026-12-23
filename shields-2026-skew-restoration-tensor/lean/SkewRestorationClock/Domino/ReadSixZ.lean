/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/ReadSixZ.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.OrderedRead4

/-!
# The six readings at an integer reach

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:joint-transfer`, `eq:ordered-terms`): the readings `win_one` ... `win_six` and `read_six` of
`OrderedRead3`, `OrderedRead4` with the reach `T` an integer (`m + h + T = j + ℓ`), as the reaches
`T ≥ 1 - d_*` of `lem:joint-transfer` may be negative.

* `winZ_one` ... `winZ_six`, `read_sixZ`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ} {Z C Ct Cp : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {h ℓ j m : ℕ} {T : ℤ}

section
variable (hp : 0 < p) (hℓ : ℓ < p) (hj : j < p) (hm : (m : ℤ) + h + T = j + ℓ)
include hp hℓ hj hm

theorem winZ_one :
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

theorem winZ_two :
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

theorem winZ_three :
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

theorem winZ_four :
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

theorem winZ_five :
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

theorem winZ_six :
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


theorem read_sixZ (hp : 0 < p) {Z C Ct Cp : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    {h ℓ j m : ℕ} {T : ℤ} (hℓ : ℓ < p) (hj : j < p) (hm : (m : ℤ) + h + T = j + ℓ) (hh : h ≤ 2 * p)
    (hZ : ∀ v : ℤ, v < -(h : ℤ) → ∀ y : ℕ, sLevel Z v y = 0) :
    coeff m (cycApply (phaseMat p (cycApply Z (X ^ ℓ)) * C +
        phaseMat p (cycApply Ct (X ^ ℓ)) * Z + Z * phaseMat p (cycApply Cp (X ^ ℓ)) -
        Ct * phaseMat p (cycApply Z (X ^ ℓ)) - Z * phaseMat p (X ^ ℓ) * C -
        Ct * phaseMat p (X ^ ℓ) * Z) (X ^ j)) =
      ∑ s ∈ Finset.Icc (-((m : ℤ) + p)) (h : ℤ),
        sixTerm p Z C Ct Cp s ((h : ℤ) + T - s) ℓ j := by
  simp only [cycApply_sub, cycApply_add, map_sub, map_add]
  rw [winZ_one (Z := Z) (C := C) hp hℓ hj hm, winZ_two (Z := Z) (Ct := Ct) hp hℓ hj hm,
    winZ_three (Z := Z) (Ct := Ct) hp hℓ hj hm, winZ_four (Z := Z) (Cp := Cp) hp hℓ hj hm,
    winZ_five (Z := Z) (C := C) hp hℓ hj hm, winZ_six (Z := Z) (Ct := Ct) hp hℓ hj hm]
  have hsub : ∑ s ∈ Finset.Icc (-((m : ℤ) + p)) (h : ℤ),
        sixTerm p Z C Ct Cp s ((h : ℤ) + T - s) ℓ j =
      ∑ s ∈ Finset.Icc (-((m : ℤ) + p)) (2 * p),
        sixTerm p Z C Ct Cp s ((h : ℤ) + T - s) ℓ j := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (by omega)) ?_
    intro s hs hn
    simp only [Finset.mem_Icc] at hs hn
    have hLZ : ∀ y : ℤ, Lv p Z s y = 0 := fun y => by
      unfold Lv sZ; exact hZ _ (by omega) _
    simp [sixTerm, hLZ]
  rw [hsub]
  simp only [sixTerm, Finset.sum_add_distrib, Finset.sum_sub_distrib]

end SkewRestorationClock.Domino
