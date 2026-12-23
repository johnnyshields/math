/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/STestZero.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.PulseZeroRead
import SkewRestorationClock.Domino.STest

/-!
# The `S` test equation at the pulse zero

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:joint-transfer`): "For `S` average `eq:ordered-motion` for `C - C̃` and `C̃' - C'`", at the
pulse zero, where the derivation varies `𝓗` along the positive part of `1/W` (`posInv`) and the
two identities carry the same scalar `l0 = lamZero S₁ S₂` (`lamZeroB_eq`).

`sTest_equation_zero`: `2 D (Z_{m-j}(j)) + 2 l0 Z_{m-j}(j) = Σ_s sixTerm (…) 0 j`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

theorem sTest_equation_zero (hThm : ThmPitch) {p r w q h b : ℕ} {PF PH : Profile (r + 1)}
    {χ χ' : Chart} {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : ShiftContext p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄)
    {j m : ℕ} {T : ℤ} (hj : j < p)
    (hm : (m : ℤ) + h + T = j + 0) (hmj : (m : ℤ) - j ≤ (p : ℤ) + w + 1)
    (hTp : -(p : ℤ) ≤ T) (hUT : (indU S₁ S₂ S₃ S₄ : ℤ) ≤ T + h + ((p : ℤ) + w + 1))
    (D : SkewRestorationClock.Ribbon.DerOn LambdaField)
    (hD : IsVariation D (3 * p) jtSeries (posInv (normW S₁ S₂))) :
    2 * D (sLevel (redMat S₁ S₂ S₃) ((m : ℤ) - j) j) +
        2 * lamZero S₁ S₂ * sLevel (redMat S₁ S₂ S₃) ((m : ℤ) - j) j =
      ∑ s ∈ Finset.Icc (-((m : ℤ) + p)) (h : ℤ),
        sixTerm p (redMat S₁ S₂ S₃) (indOp S₁ S₁ S₂ + indOp S₂ S₁ S₂)
          (indOp S₁ S₁ S₂ + indOp S₂ S₁ S₂) (indOp S₁ S₁ S₂ + indOp S₂ S₁ S₂) s
          ((h : ℤ) + T - s) 0 j := by
  have hsh := ctx.setting
  have hp : 0 < p := by have := hsh.hp; omega
  have hw := hsh.hw
  have hhp : h < p := by rw [hsh.hh]; exact greatestReach_lt hp _
  obtain ⟨-, hPS, -, hcs⟩ := liftHorizonS_basic hThm p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx
  set Z := redMat S₁ S₂ S₃ with hZ
  set N : ℤ := (p : ℤ) + w + 1 with hN
  have hZ0 : ∀ v : ℤ, v < -(h : ℤ) → ∀ c, sLevel Z v c = 0 := by
    intro v hv c
    refine sLevel_eq_zero_of_reach hp _ (h := h) (fun a ha ha' => ?_) hv c
    exact levelPoly_eq_zero_of_gt (by rw [← hsh.hh]; exact ha) ha'
  have hZsub : ∀ v c, sLevel Z v c = sLevel (indOp S₁ S₁ S₂) v c - sLevel (indOp S₃ S₁ S₂) v c := by
    intro v c; rw [hZ, redMat_eq, sLevel_sub]
  have hcsub : ∀ v c, sLevel (compSum S₁ S₂ S₃ S₄) v c =
      sLevel (indOp S₁ S₁ S₂) v c + sLevel (indOp S₂ S₁ S₂) v c - sLevel (indOp S₃ S₁ S₂) v c -
        sLevel (indOp S₄ S₁ S₂) v c := by
    intro v c; unfold compSum; rw [sLevel_sub, sLevel_sub, sLevel_add]
  have hZ'eq : ∀ v : ℤ, v ≤ N → ∀ c, sLevel (indOp S₄ S₁ S₂ - indOp S₂ S₁ S₂) v c = sLevel Z v c := by
    intro v hv c
    have := hcs v c hv
    rw [hcsub] at this
    rw [sLevel_sub, hZsub]
    linear_combination -this
  have hZ'0 : ∀ v : ℤ, v < -(h : ℤ) → ∀ y : ℕ, sLevel (indOp S₄ S₁ S₂ - indOp S₂ S₁ S₂) v y = 0 :=
    fun v hv y => by rw [hZ'eq v (by omega)]; exact hZ0 v hv y
  have hA := ordered_reading_A_zero hp S₁ S₂ S₃ (h := h) (T := T) hj hm (by omega) (by omega)
    hZ0 D hD
  have hB := ordered_reading_B_zero hp hw S₁ S₂ S₃ S₄ hPS (h := h) (T := T) hj hm hmj (by omega)
    hZ'0 D hD
  have hL : D (sLevel (indOp S₄ S₁ S₂ - indOp S₂ S₁ S₂) ((m : ℤ) - j) j) =
      D (sLevel Z ((m : ℤ) - j) j) := by rw [hZ'eq _ hmj]
  have hL2 : sLevel (indOp S₄ S₁ S₂ - indOp S₂ S₁ S₂) ((m : ℤ) - j) j =
      sLevel Z ((m : ℤ) - j) j := hZ'eq _ hmj _
  rw [hL, hL2, lamZeroB_eq hp S₁ S₂ S₃ S₄ hPS] at hB
  -- the reaches above `U`
  have hvan : ∀ t : ℤ, (indU S₁ S₂ S₃ S₄ : ℤ) < t → ∀ y,
      Lv p (indOp S₁ S₁ S₂) t y = 0 ∧ Lv p (indOp S₂ S₁ S₂) t y = 0 ∧
        Lv p (indOp S₃ S₁ S₂) t y = 0 ∧ Lv p (indOp S₄ S₁ S₂) t y = 0 := by
    intro t ht y
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      exact Lv_zero_of_indU hp S₁ S₂ S₃ S₄ (by simp [fourOps]) ht y
  have hpt : ∀ s ∈ Finset.Icc (-((m : ℤ) + p)) (h : ℤ),
      sixTerm p Z (indOp S₁ S₁ S₂) (indOp S₃ S₁ S₂) (indOp S₂ S₁ S₂) s ((h : ℤ) + T - s) 0 j +
        sixTerm p (indOp S₄ S₁ S₂ - indOp S₂ S₁ S₂) (indOp S₄ S₁ S₂) (indOp S₂ S₁ S₂)
          (indOp S₃ S₁ S₂) s ((h : ℤ) + T - s) 0 j =
      sixTerm p Z (indOp S₁ S₁ S₂ + indOp S₂ S₁ S₂) (indOp S₁ S₁ S₂ + indOp S₂ S₁ S₂)
        (indOp S₁ S₁ S₂ + indOp S₂ S₁ S₂) s ((h : ℤ) + T - s) 0 j +
        Qf p Z s ((h : ℤ) + T - s) 0 j := by
    intro s hs
    rw [Finset.mem_Icc] at hs
    by_cases hlow : s < -N
    · have hv := hvan ((h : ℤ) + T - s) (by omega)
      have v1 := fun y => (hv y).1
      have v2 := fun y => (hv y).2.1
      have v3 := fun y => (hv y).2.2.1
      have v4 := fun y => (hv y).2.2.2
      have vZ : ∀ y, Lv p Z ((h : ℤ) + T - s) y = 0 := fun y => by
        show Lv p (redMat S₁ S₂ S₃) _ y = 0
        rw [redMat_eq, Lv_sub, v1 y, v3 y, sub_zero]
      have vS : ∀ y, Lv p (indOp S₁ S₁ S₂ + indOp S₂ S₁ S₂) ((h : ℤ) + T - s) y = 0 := fun y => by
        rw [Lv_add, v1 y, v2 y, add_zero]
      simp [sixTerm, Qf, v1, v2, v3, v4, vZ, vS]
    · have hs' : -N ≤ s := not_lt.mp hlow
      refine sixTerm_pair s _ 0 j ?_ ?_ ?_ ?_
      · intro y
        unfold Lv sZ
        exact hZ'eq (-s) (by omega) _
      · intro y
        unfold Lv sZ
        rw [hZsub]
        ring
      · intro y
        unfold Lv sZ
        have := hZ'eq (-((h : ℤ) + T - s)) (by omega) ((y % (p : ℤ)).toNat)
        rw [sLevel_sub] at this
        linear_combination this
      · intro y
        exact Lv_add _ _ _ _
  have hZvan : ∀ t : ℤ, (h : ℤ) < t → ∀ y, Lv p Z t y = 0 := fun t ht y => by
    unfold Lv sZ; exact hZ0 (-t) (by omega) _
  have hQ0 := sum_Qf_zero Z (h := h) (T := T) (lo := -((m : ℤ) + p)) 0 j hZvan (by omega)
  have hsum := Finset.sum_congr rfl hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  linear_combination hA + hB + hsum + hQ0

/-- **`eq:midpoint` at the pulse zero**: the `S` test in the form of the paper, with the scalar. -/
theorem sTest_midpoint_zero (hThm : ThmPitch) {p r w q h b : ℕ} {PF PH : Profile (r + 1)}
    {χ χ' : Chart} {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : ShiftContext p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄)
    {j m : ℕ} {T : ℤ} (hj : j < p)
    (hm : (m : ℤ) + h + T = j + 0) (hmj : (m : ℤ) - j ≤ (p : ℤ) + w + 1)
    (hTp : -(p : ℤ) ≤ T) (hUT : (indU S₁ S₂ S₃ S₄ : ℤ) ≤ T + h + ((p : ℤ) + w + 1))
    (D : SkewRestorationClock.Ribbon.DerOn LambdaField)
    (hD : IsVariation D (3 * p) jtSeries (posInv (normW S₁ S₂))) :
    2 * D (sLevel (redMat S₁ S₂ S₃) ((m : ℤ) - j) j) +
        2 * lamZero S₁ S₂ * sLevel (redMat S₁ S₂ S₃) ((m : ℤ) - j) j =
      ∑ s ∈ Finset.Icc (-((m : ℤ) + p)) (h : ℤ),
        (Lv p (redMat S₁ S₂ S₃) s 0 *
            (Lv p (sSum S₁ S₂) ((h : ℤ) + T - s) j - Lv p (sSum S₁ S₂) ((h : ℤ) + T - s) ((w : ℤ) - m)) +
          Lv p (redMat S₁ S₂ S₃) s j *
            (Lv p (sSum S₁ S₂) ((h : ℤ) + T - s) 0 - Lv p (sSum S₁ S₂) ((h : ℤ) + T - s) ((w : ℤ) - m)) -
          Lv p (redMat S₁ S₂ S₃) s ((w : ℤ) - m) *
            (Lv p (sSum S₁ S₂) ((h : ℤ) + T - s) 0 - Lv p (sSum S₁ S₂) ((h : ℤ) + T - s) j)) := by
  have hp : 0 < p := by have := ctx.setting.hp; omega
  have hmain := sTest_equation_zero hThm ctx hj hm hmj hTp hUT D hD
  rw [hmain]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mem_Icc] at hs
  simp only [sSum]
  have hsk := (levelSkewHorizon_ofW hThm lastHeadGeometryS p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx).1
  have hsy := levelSymmHorizon_of hThm p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx
  by_cases hlow : s < -((p : ℤ) + w + 1)
  · have hv : ∀ y, Lv p (indOp S₁ S₁ S₂) ((h : ℤ) + T - s) y = 0 ∧
        Lv p (indOp S₂ S₁ S₂) ((h : ℤ) + T - s) y = 0 := fun y =>
      ⟨Lv_zero_of_indU hp S₁ S₂ S₃ S₄ (by simp [fourOps]) (by omega) y,
        Lv_zero_of_indU hp S₁ S₂ S₃ S₄ (by simp [fourOps]) (by omega) y⟩
    have vS : ∀ y, Lv p (indOp S₁ S₁ S₂ + indOp S₂ S₁ S₂) ((h : ℤ) + T - s) y = 0 := fun y => by
      rw [Lv_add, (hv y).1, (hv y).2, add_zero]
    simp [sixTerm, vS]
  · have hs' : -((p : ℤ) + w + 1) ≤ s := not_lt.mp hlow
    have hz : Lv p (redMat S₁ S₂ S₃) s ((j : ℤ) + 0 - ((h : ℤ) + T - s)) =
        - Lv p (redMat S₁ S₂ S₃) s ((w : ℤ) - m) := by
      apply Lv_skew_of hp hsk (by omega)
      have : (j : ℤ) + 0 - ((h : ℤ) + T - s) + ((w : ℤ) - m) = w + s := by omega
      rw [this]
    have hy : Lv p (indOp S₁ S₁ S₂ + indOp S₂ S₁ S₂) ((h : ℤ) + T - s) ((j : ℤ) + 0 - s) =
        Lv p (indOp S₁ S₁ S₂ + indOp S₂ S₁ S₂) ((h : ℤ) + T - s) ((w : ℤ) - m) := by
      apply Lv_symm_of hp hsy (by omega)
      have : (j : ℤ) + 0 - s + ((w : ℤ) - m) = w + ((h : ℤ) + T - s) := by omega
      rw [this]
    unfold sixTerm
    rw [hz, hy]
    ring

end SkewRestorationClock.Domino
