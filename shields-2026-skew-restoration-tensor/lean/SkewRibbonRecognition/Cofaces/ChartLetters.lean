-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ChartLetters.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ChartLetters.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ChartLetters.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ReturnedAlphabet

/-!
# The letters of a chart are polynomials in its coordinates

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:source-chart`): the alphabet `H = P_full / G_full` of a
chart whose denominator has a unit constant term has letters in the coordinate ring, and they
specialize with the coordinates.

* `polyLetter P G u n`: the `n`-th coefficient of `P · G^{-1}` over a commutative ring, with
  `G^{-1}` the formal inverse of a series whose constant term is the unit `u`.
* `map_polyLetter`: a ring map `g` into a field sends it to the `n`-th coefficient of
  `P^g / G^g`.
* `coeff_div_of_trunc`: if `P ≡ G H` modulo `z^m` and `G(0) ≠ 0`, then `P / G ≡ H` modulo `z^m`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial

variable {A : Type*} [CommRing A]

/-- The `n`-th letter of `P / G`, for `G` whose constant term is the unit `u`. -/
noncomputable def polyLetter (P G : A[X]) (u : Aˣ) (n : ℤ) : A :=
  if n < 0 then 0 else
    PowerSeries.coeff n.toNat ((P : PowerSeries A) * PowerSeries.invOfUnit (G : PowerSeries A) u)

theorem map_polyLetter {F : Type*} [Field F] (g : A →+* F) (P G : A[X]) (u : Aˣ)
    (hG : G.coeff 0 = u) (n : ℤ) : g (polyLetter P G u n) = if n < 0 then 0 else
      PowerSeries.coeff n.toNat (((P.map g : F[X]) : PowerSeries F) *
        ((G.map g : F[X]) : PowerSeries F)⁻¹) := by
  unfold polyLetter
  split_ifs
  · exact map_zero g
  have hc : PowerSeries.constantCoeff (G : PowerSeries A) = (u : A) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, hG]
  have hinv : PowerSeries.map g (PowerSeries.invOfUnit (G : PowerSeries A) u) =
      ((G.map g : F[X]) : PowerSeries F)⁻¹ := by
    rw [eq_comm, PowerSeries.inv_eq_iff_mul_eq_one]
    · rw [Polynomial.polynomial_map_coe, ← map_mul, mul_comm,
        PowerSeries.mul_invOfUnit _ _ hc, map_one]
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
        Polynomial.coeff_map, hG]
      exact (u.isUnit.map g).ne_zero
  rw [← PowerSeries.coeff_map, map_mul, hinv, Polynomial.polynomial_map_coe,
    Polynomial.polynomial_map_coe]

/-- **Truncation of a quotient.** -/
theorem coeff_div_of_trunc {F : Type*} [Field F] {P G H : PowerSeries F} {m : ℕ}
    (hG : PowerSeries.constantCoeff G ≠ 0)
    (h : ∀ e < m, PowerSeries.coeff e P = PowerSeries.coeff e (G * H)) {n : ℕ} (hn : n < m) :
    PowerSeries.coeff n (P * G⁻¹) = PowerSeries.coeff n H := by
  have hGH : P * G⁻¹ = H + (P - G * H) * G⁻¹ := by
    have hG1 : G * G⁻¹ = 1 := PowerSeries.mul_inv_cancel G hG
    linear_combination H * hG1
  rw [hGH, map_add, add_eq_left, PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hp1 : p.1 ≤ n := by
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; omega
  have e : PowerSeries.coeff p.1 (P - G * H) = 0 := by
    rw [show PowerSeries.coeff p.1 (P - G * H) =
        PowerSeries.coeff p.1 P - PowerSeries.coeff p.1 (G * H) from map_sub _ _ _,
      h p.1 (by omega), sub_self]
  rw [e, zero_mul]

end SkewRibbonRecognition
