-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/LetterDenominator.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/LetterDenominator.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/LetterDenominator.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ChartLetters
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# A fixed-block determinant of chart letters has an explicit denominator

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:source-chart`, `ph:zero-matrix`): the letters of
`P / G` with `G(0) = u` are polynomial in the coefficients over a power of `u`, so the determinant
of any matrix of letters is a polynomial over a power of `u`, uniformly over every ring in which
`u` is a unit.

* `map_polyLetter_ring`: a ring map carries `polyLetter` to `polyLetter` of the mapped series.
* `exists_letterDet_den`: for a family of letter indices there are `x` and `n` with
  `det(letters) * u^n = x` in every ring map into which `u` becomes a unit.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial

variable {A : Type*} [CommRing A]

/-- **A ring map carries `polyLetter` to `polyLetter`.** -/
theorem map_polyLetter_ring {B : Type*} [CommRing B] (ψ : A →+* B) (P G : A[X]) (U : Aˣ)
    (U' : Bˣ) (hU : (U' : B) = ψ U) (hG : G.coeff 0 = U) (n : ℤ) :
    ψ (polyLetter P G U n) = polyLetter (P.map ψ) (G.map ψ) U' n := by
  unfold polyLetter
  split_ifs
  · exact map_zero ψ
  have hc : PowerSeries.constantCoeff (G : PowerSeries A) = (U : A) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, hG]
  have hc' : PowerSeries.constantCoeff ((G.map ψ : B[X]) : PowerSeries B) = (U' : B) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      Polynomial.coeff_map, hG, hU]
  have hinv : PowerSeries.map ψ (PowerSeries.invOfUnit (G : PowerSeries A) U) =
      PowerSeries.invOfUnit ((G.map ψ : B[X]) : PowerSeries B) U' := by
    have h1 : ((G.map ψ : B[X]) : PowerSeries B) *
        PowerSeries.map ψ (PowerSeries.invOfUnit (G : PowerSeries A) U) = 1 := by
      rw [Polynomial.polynomial_map_coe, ← map_mul, PowerSeries.mul_invOfUnit _ _ hc, map_one]
    have h2 := PowerSeries.mul_invOfUnit ((G.map ψ : B[X]) : PowerSeries B) U' hc'
    calc _ = PowerSeries.map ψ (PowerSeries.invOfUnit (G : PowerSeries A) U) *
          (((G.map ψ : B[X]) : PowerSeries B) *
            PowerSeries.invOfUnit ((G.map ψ : B[X]) : PowerSeries B) U') := by rw [h2, mul_one]
      _ = _ := by
        rw [← mul_assoc, mul_comm _ ((G.map ψ : B[X]) : PowerSeries B), h1, one_mul]
  rw [← PowerSeries.coeff_map, map_mul, hinv, Polynomial.polynomial_map_coe,
    Polynomial.polynomial_map_coe]

/-- The determinant of the matrix of letters of `P / G` over `A`, formed in the localization at
`u`, where `u` is a unit. -/
noncomputable def letterDetLoc {k : ℕ} (P G : A[X]) (u : A) (hG : G.coeff 0 = u)
    (B C : Fin k → ℤ) : Localization.Away u :=
  (Matrix.of fun i j => polyLetter (P.map (algebraMap A (Localization.Away u)))
    (G.map (algebraMap A (Localization.Away u)))
    (IsLocalization.Away.algebraMap_isUnit u).unit (B i - C j)).det

/-- **The determinant of a matrix of letters is polynomial over a power of `u`**, in every ring
`R'` of any universe into which `u` maps to a unit, once it is so in the localization at `u`. -/
theorem letterDet_den_of_loc {k : ℕ} (P G : A[X]) (u : A) (hG : G.coeff 0 = u)
    (B C : Fin k → ℤ) (x : A) (n : ℕ)
    (hx : letterDetLoc P G u hG B C * algebraMap A (Localization.Away u) u ^ n =
      algebraMap A (Localization.Away u) x)
    {R' : Type*} [CommRing R'] (ψ : A →+* R') (U' : R'ˣ) (hU : (U' : R') = ψ u) :
    (Matrix.of fun i j => polyLetter (P.map ψ) (G.map ψ) U' (B i - C j)).det *
        (ψ u) ^ n = ψ x := by
  classical
  set Rp := Localization.Away u
  set ι : A →+* Rp := algebraMap A Rp
  have hu : IsUnit (ι u) := IsLocalization.Away.algebraMap_isUnit u
  set Up : Rpˣ := hu.unit
  have hGp : (G.map ι).coeff 0 = Up := by
    rw [Polynomial.coeff_map, hG]; rfl
  have hψ : IsUnit (ψ u) := by rw [← hU]; exact U'.isUnit
  set ψ' : Rp →+* R' := IsLocalization.Away.lift u hψ
  have hψι : ψ'.comp ι = ψ := IsLocalization.Away.lift_comp u hψ
  have hψU : ψ' (Up : Rp) = ψ u := by
    rw [show (Up : Rp) = ι u from rfl]
    exact congrArg (fun f => f u) hψι
  have hlet : ∀ m : ℤ, ψ' (polyLetter (P.map ι) (G.map ι) Up m) =
      polyLetter (P.map ψ) (G.map ψ) U' m := by
    intro m
    rw [map_polyLetter_ring ψ' _ _ Up U' (by rw [hU, hψU]) hGp, Polynomial.map_map,
      Polynomial.map_map, hψι]
  have hmat : ψ'.mapMatrix (Matrix.of fun i j => polyLetter (P.map ι) (G.map ι) Up (B i - C j)) =
      Matrix.of fun i j => polyLetter (P.map ψ) (G.map ψ) U' (B i - C j) := by
    ext i j
    simp [hlet]
  have hι : ∀ a : A, ψ' (ι a) = ψ a := fun a => congrArg (fun f => f a) hψι
  have := congrArg ψ' hx
  unfold letterDetLoc at this
  rw [map_mul, map_pow, RingHom.map_det, hmat] at this
  have h1 : ψ' (algebraMap A Rp u) = ψ u := hι u
  have h2 : ψ' (algebraMap A Rp x) = ψ x := hι x
  rw [h1, h2] at this
  exact this

/-- **Existence of the numerator `x` and the exponent `n`** in the localization at `u`. -/
theorem exists_letterDet_loc {k : ℕ} (P G : A[X]) (u : A) (hG : G.coeff 0 = u)
    (B C : Fin k → ℤ) :
    ∃ (x : A) (n : ℕ), letterDetLoc P G u hG B C * algebraMap A (Localization.Away u) u ^ n =
      algebraMap A (Localization.Away u) x := by
  obtain ⟨n, x, hx⟩ := IsLocalization.Away.surj (S := Localization.Away u) (x := u)
    (letterDetLoc P G u hG B C)
  exact ⟨x, n, hx⟩

end SkewRibbonRecognition
