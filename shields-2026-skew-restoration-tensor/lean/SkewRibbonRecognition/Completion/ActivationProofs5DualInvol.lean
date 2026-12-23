-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs5DualInvol.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs5DualInvol.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs5DualInvol.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActivationProofs5DualSeries

/-!
# The Hall involution on series: involutivity and orders of products

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:structured-dual` (`app:endpoints`).

`lambdaInvol` and `invol lambdaInvol` are involutions, `invol` fixes the constants up to `ι`, and
the coefficient of a product at the order of one factor is the product of the constant term of the
other with the leading coefficient (`coeff_mul_of_order`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

theorem lambdaInvol_invol (x : FL) : lambdaInvol (lambdaInvol x) = x := by
  have h : (lambdaInvol.comp lambdaInvol) = RingHom.id FL :=
    IsLocalization.ringHom_ext (nonZeroDivisors Lambda) (RingHom.ext fun f => by
      show lambdaInvol (lambdaInvol (algebraMap Lambda FL f)) = algebraMap Lambda FL f
      rw [lambdaInvol_algebraMap, lambdaInvol_algebraMap, schurInvolution_involutive])
  exact congrArg (fun g : FL →+* FL => g x) h

theorem lambdaInvol_neg_one : lambdaInvol (-1 : FL) = -1 := by simp

theorem invol_invol (f : PowerSeries FL) : invol lambdaInvol (invol lambdaInvol f) = f := by
  ext m
  rw [coeff_invol, coeff_invol, map_mul, map_pow, lambdaInvol_neg_one, lambdaInvol_invol]
  have : ((-1 : FL) ^ m * (-1) ^ m) = 1 := by rw [← mul_pow]; simp
  rw [← mul_assoc, this, one_mul]

theorem invol_C (a : FL) : invol lambdaInvol (PowerSeries.C a) = PowerSeries.C (lambdaInvol a) := by
  ext m
  rw [coeff_invol, PowerSeries.coeff_C, PowerSeries.coeff_C]
  by_cases h : m = 0
  · subst h; simp
  · simp [h]

theorem coeff_mul_of_order (f g : PowerSeries FL) (N : ℕ)
    (hg : ∀ j < N, PowerSeries.coeff j g = 0) :
    PowerSeries.coeff N (f * g) = PowerSeries.coeff 0 f * PowerSeries.coeff N g := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, N)]
  · intro p hp hne
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have : p.2 < N := by
      rcases p with ⟨a, b⟩
      simp only at hp' ⊢
      by_contra hc
      apply hne
      have : a = 0 := by omega
      have : b = N := by omega
      simp [*]
    rw [hg _ this, mul_zero]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)) h

theorem coeff_mul_lt_of_orders (f g : PowerSeries FL) (N : ℕ)
    (hf : ∀ j < N, PowerSeries.coeff j f = 0) (hg : ∀ j < N, PowerSeries.coeff j g = 0)
    (m : ℕ) (hm : m < N + N) : PowerSeries.coeff m (f * g) = 0 := by
  obtain ⟨f', rfl⟩ := (PowerSeries.X_pow_dvd_iff).mpr hf
  obtain ⟨g', rfl⟩ := (PowerSeries.X_pow_dvd_iff).mpr hg
  have : PowerSeries.X ^ (N + N) ∣ PowerSeries.X ^ N * f' * (PowerSeries.X ^ N * g') :=
    ⟨f' * g', by ring⟩
  exact (PowerSeries.X_pow_dvd_iff.mp this) m hm

end SkewRibbonRecognition
