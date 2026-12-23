-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepMixedMonoRat.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepMixedMonoRat.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepMixedMonoRat.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ToepMixedHhom
import SkewRibbonRecognition.Cofaces.ToepEulerInt

/-!
# A clock-rational element with an integer-weight Euler relation is a rational clock monomial

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers`: if `x = P(ϑ)/Q(ϑ)` with
`P, Q ∈ ℚ[X]` and `ρ ϑ ∂_ϑ x = w x` with `ρ > 0`, `w ∈ ℤ`, then `x = 0` or `x = c ϑ^m` with
`c ∈ ℚ`, `m ∈ ℤ`, `ρ m = w`.

* `euler_poly_of_clock_int`, `monomial_of_clock_euler_rat`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewRibbonRecognition Polynomial

noncomputable local instance (priority := 2000) oreAlgMMR {ι : Type*} :
    Algebra ℚ (CoordField ι) := OreLocalization.instAlgebra

section Clock

variable {ι : Type*} [DecidableEq ι]

/-- **The Euler relation of a clock-rational element, as a polynomial identity.** -/
theorem euler_poly_of_clock_int (c₀ : ι) (x : CoordField ι) (P Q : ℚ[X])
    (hQe : Q.eval₂ (Rat.castHom (CoordField ι)) (coordElt c₀) ≠ 0)
    (hPQ : x * Q.eval₂ (Rat.castHom (CoordField ι)) (coordElt c₀) =
      P.eval₂ (Rat.castHom (CoordField ι)) (coordElt c₀))
    {ρ : ℕ} {w : ℤ}
    (hE : (ρ : CoordField ι) * (coordElt c₀ * partialField c₀ x) = ((w : ℤ) : CoordField ι) * x) :
    C (ρ : ℚ) * (theta P * Q - P * theta Q) = C ((w : ℤ) : ℚ) * (P * Q) := by
  classical
  set Qe := Q.eval₂ (Rat.castHom (CoordField ι)) (coordElt c₀) with hQedef
  set Pe := P.eval₂ (Rat.castHom (CoordField ι)) (coordElt c₀) with hPedef
  have hQ' := partialField_eval₂_clock c₀ Q
  have hP' := partialField_eval₂_clock c₀ P
  have h1 := congrArg (partialField c₀) hPQ
  rw [Derivation.leibniz, hQ', hP'] at h1
  simp only [smul_eq_mul] at h1
  apply eval₂_coordElt_injective c₀
  show Polynomial.eval₂ _ _ _ = Polynomial.eval₂ _ _ _
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_C, theta,
    Polynomial.eval₂_X]
  rw [← hQedef, ← hPedef]
  have e2 : Polynomial.eval₂ (Rat.castHom (CoordField ι)) (coordElt c₀) (derivative P) =
      partialField c₀ x * Qe + x * Polynomial.eval₂ (Rat.castHom (CoordField ι)) (coordElt c₀)
        (derivative Q) := by
    rw [← h1]; ring
  rw [e2, ← hPQ]
  simp only [eq_ratCast (Rat.castHom (CoordField ι)), Rat.cast_natCast, Rat.cast_intCast, RingHom.coe_comp]
  linear_combination Qe ^ 2 * hE


theorem monomial_of_clock_euler_rat (c₀ : ι) (x : CoordField ι) (P Q : ℚ[X]) (hQ : Q ≠ 0)
    (hQe : Q.eval₂ (Rat.castHom (CoordField ι)) (coordElt c₀) ≠ 0)
    (hPQ : x * Q.eval₂ (Rat.castHom (CoordField ι)) (coordElt c₀) =
      P.eval₂ (Rat.castHom (CoordField ι)) (coordElt c₀))
    {ρ : ℕ} {w : ℤ} (hρ : 0 < ρ)
    (hE : (ρ : CoordField ι) * (coordElt c₀ * partialField c₀ x) = ((w : ℤ) : CoordField ι) * x) :
    x = 0 ∨ ∃ (c : ℚ) (m : ℤ), (ρ : ℤ) * m = w ∧ x = (c : CoordField ι) * coordElt c₀ ^ m := by
  classical
  haveI : CharZero (CoordField ι) := charZero_coordField ι
  have hθ : coordElt c₀ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2
    (MvPolynomial.X_ne_zero _)
  by_cases hP : P = 0
  · left
    subst hP
    have : x * Q.eval₂ (Rat.castHom (CoordField ι)) (coordElt c₀) = 0 := by simpa using hPQ
    simpa [hQe] using this
  · right
    obtain ⟨c, m, hm, hpoly⟩ := monomial_of_euler_int hP hQ hρ
      (euler_poly_of_clock_int c₀ x P Q hQe hPQ hE)
    refine ⟨c, m, hm, ?_⟩
    have h1 := congrArg (Polynomial.eval₂ (Rat.castHom (CoordField ι)) (coordElt c₀)) hpoly
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_X] at h1
    rw [← hPQ] at h1
    have h2 : x * coordElt c₀ ^ (-m).toNat = (c : CoordField ι) * coordElt c₀ ^ m.toNat := by
      apply mul_right_cancel₀ hQe
      simpa [eq_ratCast (Rat.castHom (CoordField ι)), mul_assoc, mul_comm, mul_left_comm] using h1
    have e1 : coordElt c₀ ^ m = coordElt c₀ ^ m.toNat * (coordElt c₀ ^ (-m).toNat)⁻¹ := by
      have hm' : m = (m.toNat : ℤ) - ((-m).toNat : ℤ) := by omega
      conv_lhs => rw [hm']
      rw [zpow_sub₀ hθ, zpow_natCast, zpow_natCast, div_eq_mul_inv]
    rw [e1, ← mul_assoc, ← h2]
    field_simp

end Clock

end SkewRibbonRecognition.Comparison
