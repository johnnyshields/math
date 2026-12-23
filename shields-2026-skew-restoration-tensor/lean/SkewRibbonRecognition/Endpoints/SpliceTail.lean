-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/SpliceTail.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/SpliceTail.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/SpliceTail.lean (dependency closure of the cell admission)
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Algebra.Polynomial.Basic

/-!
# The discarded tails of the endpoint scalar identity

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `app:endpoints`, `ph:endpoint-splice`: "Using
only `P' = [HG']_{<N}` and `P^{*'} = [HG^{*'}]_{<N}`, expand the exact discarded tails."

For a series `H` and polynomials `G`, `G'` with numerators `P = [HG]_{<N}`, `P' = [HG']_{<N}`, the
coefficient of `z^{N+δ}` in `P G' - G P'` is the coefficient of `z^{N+δ}` in
`H (G' G_{≤δ} - G G'_{≤δ})` (`coeff_numerator_cross`).  No degree bound on `G` or `G'` is used: the
tail `HG - P` lives in degrees `≥ N`, so against `G'` it only sees the coefficients of `G'` of
degree at most `δ`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open PowerSeries Finset

variable {R : Type*} [CommRing R]

/-- The coefficient of `z^{N+δ}` of `(U - [U]_{<N}) B` is that of `U [B]_{<δ+1}`. -/
theorem coeff_tail_mul (U B : PowerSeries R) (N δ : ℕ) :
    coeff (N + δ) ((U - (trunc N U : PowerSeries R)) * B) =
      coeff (N + δ) (U * (trunc (δ + 1) B : PowerSeries R)) := by
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun p hp => ?_
  have hp' := mem_antidiagonal.mp hp
  obtain ⟨i, j⟩ := p
  simp only at hp' ⊢
  simp only [Polynomial.coeff_coe, map_sub]
  by_cases h : N ≤ i
  · have hj : j < δ + 1 := by omega
    rw [coeff_trunc, coeff_trunc]
    simp only [show ¬ i < N by omega, hj, ite_false, ite_true]
    ring
  · have hj : ¬ j < δ + 1 := by omega
    rw [coeff_trunc, coeff_trunc]
    simp only [show i < N by omega, hj, ite_false, ite_true]
    ring

/-- **The cross-multiplied numerators.**  With `P = [HG]_{<N}` and `P' = [HG']_{<N}`,
`[z^{N+δ}] (P G' - G P') = [z^{N+δ}] H (G' [G]_{<δ+1} - G [G']_{<δ+1})`. -/
theorem coeff_numerator_cross (H G G' : PowerSeries R) (N δ : ℕ) :
    coeff (N + δ) ((trunc N (H * G) : PowerSeries R) * G' -
        G * (trunc N (H * G') : PowerSeries R)) =
      coeff (N + δ) (H * (G' * (trunc (δ + 1) G : PowerSeries R) -
        G * (trunc (δ + 1) G' : PowerSeries R))) := by
  have h1 := coeff_tail_mul (H * G) G' N δ
  have h2 := coeff_tail_mul (H * G') G N δ
  have e : (trunc N (H * G) : PowerSeries R) * G' - G * (trunc N (H * G') : PowerSeries R) =
      (-((H * G - (trunc N (H * G) : PowerSeries R)) * G')) +
        (H * G' - (trunc N (H * G') : PowerSeries R)) * G := by ring
  have e2 : H * (G' * (trunc (δ + 1) G : PowerSeries R) - G * (trunc (δ + 1) G' : PowerSeries R)) =
      H * G' * (trunc (δ + 1) G : PowerSeries R) - H * G * (trunc (δ + 1) G' : PowerSeries R) := by
    ring
  rw [e, e2, map_add, map_neg, map_sub, h1, h2]
  ring

end SkewRibbonRecognition.Endpoints
