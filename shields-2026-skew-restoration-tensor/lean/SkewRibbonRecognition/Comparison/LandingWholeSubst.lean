-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingWholeSubst.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingWholeSubst.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingWholeSubst.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingWholeTwist
import SkewRibbonRecognition.Comparison.LandingCurrents
import SkewRibbonRecognition.Comparison.SubstitutionChain

/-!
# The substitution `R_0 ↦ R(u)` on the fine field

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `app:first-responses`, `ph:gradient`:
"Replacing `R_0` by `R(u)` in the whole rational compiler is exact through `M`."

The fine coordinates are the landing coordinates other than the positive returns `R_1, …, R_M`.
The substitution `wholeTwistMap L s` sends the fine field into the series ring over the chart
field: every fine coordinate goes to its image in the chart field, except the coordinate
`R_0 = P'_s`, which goes to `R(u) = R_0 + ∑_{ℓ=1}^{M} R_ℓ u^ℓ`.  It is the extension to the rational
field (`wholeSubst`) of an algebra map out of the coordinate polynomials, and it commutes with every
partial derivation along a fine coordinate other than the clock (`derivation_wholeSubst_single`).

* `derivation_aeval_single`, `derivation_wholeSubst_single`: the chain rule through a substitution
  along one coordinate, for an index set that need not be finite.
* `wholeCoord`, `wholeTwistMap`, `wholeTwistMap_coordElt`: the substitution.
* `wholeTwistMap_serDer`: the variation along an outside input.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open MvPolynomial

section Chain

variable {ι : Type*} [DecidableEq ι]

/-- **The chain rule along one coordinate**, for an arbitrary index set. -/
theorem derivation_aeval_single {A : Type*} [CommRing A] [Algebra ℚ A] (D : Derivation ℚ A A)
    (f : ι → A) (k : ι) (hf : ∀ c, D (f c) = if c = k then 1 else 0) (p : MvPolynomial ι ℚ) :
    D (aeval f p) = aeval f (pderiv k p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, Derivation.map_algebraMap]
    simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, pderiv_mul, pderiv_X]
    simp only [smul_eq_mul, map_add, map_mul, aeval_X, hf, Pi.single_apply]
    by_cases h : j = k
    · subst h; simp; ring
    · simp [h, Ne.symm h]; ring

/-- **The chain rule through the whole substitution, along one coordinate.** -/
theorem derivation_wholeSubst_single {T : Type*} [CommRing T] [Algebra ℚ T] (f : ι → T)
    (hf : ∀ s ∈ nonZeroDivisors (MvPolynomial ι ℚ), IsUnit (aeval f s)) (D : Derivation ℚ T T)
    (k : ι) (hD : ∀ c, D (f c) = if c = k then 1 else 0) (x : CoordField ι) :
    D (wholeSubst (aeval f) hf x) = wholeSubst (aeval f) hf (partialField k x) := by
  letI : Algebra ℚ (CoordField ι) := OreLocalization.instAlgebra
  set w := wholeSubst (aeval f) hf with hw
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial ι ℚ) x
  set ι' := algebraMap (MvPolynomial ι ℚ) (CoordField ι) with hι
  set x := ι' a / ι' b with hx
  have hbne : ι' b ≠ 0 := by
    have : b ≠ 0 := nonZeroDivisors.ne_zero hb
    exact (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial ι ℚ) (CoordField ι))).mpr this
  have hxb : x * ι' b = ι' a := by rw [hx]; field_simp
  have hpoly : ∀ p : MvPolynomial ι ℚ, D (w (ι' p)) = w (partialField k (ι' p)) := by
    intro p
    rw [hw, wholeSubst_algebraMap, derivation_aeval_single D f k hD, partialField_algebraMap,
      wholeSubst_algebraMap]
  have hu : IsUnit (w (ι' b)) := by
    rw [hw, wholeSubst_algebraMap]; exact hf _ hb
  have h3 : partialField k (ι' a)
      = x * partialField k (ι' b) + ι' b * partialField k x := by
    have := congrArg (partialField k) hxb
    rw [Derivation.leibniz] at this
    simp only [smul_eq_mul] at this
    linear_combination (-1 : CoordField ι) * this
  have key : w (ι' b) * (D (w x) - w (partialField k x)) = 0 := by
    have e1 : D (w (ι' a)) = D (w x * w (ι' b)) := by rw [← hxb, map_mul]
    rw [Derivation.leibniz, hpoly a, hpoly b] at e1
    simp only [smul_eq_mul] at e1
    rw [h3, map_add, map_mul, map_mul] at e1
    linear_combination (-1 : T) * e1
  obtain ⟨u, hu'⟩ := hu
  have := congrArg (fun y => (↑u⁻¹ : T) * y) key
  simp only [mul_zero] at this
  rw [← hu', ← mul_assoc] at this
  exact sub_eq_zero.mp (by simpa using this)

end Chain

section Subst

variable (L : LandingData)

/-- The returned tail `∑_{ℓ=1}^{M} R_ℓ u^ℓ`. -/
noncomputable def returnedTail : PowerSeries (CoordField (LandingCoords L)) :=
  ∑ ℓ ∈ Finset.Icc 1 L.M, PowerSeries.C (landingR L ℓ) * PowerSeries.X ^ ℓ

/-- The fine coordinate `R_0 = P'_s`. -/
def clockCoord (s : ℕ) : FineCoords L := .inr (.inr (.inl s))

theorem fineEmb_clockCoord (s : ℕ) :
    fineEmb L (clockCoord L s) = .inr (.inr (.inl (.inl s))) := rfl

open Classical in
/-- The substitution on the fine coordinates: every coordinate goes to its image in the chart
field, except the clock `R_0 = P'_s`, which goes to `R_0 + ∑_{ℓ=1}^M R_ℓ u^ℓ`. -/
noncomputable def wholeCoord (s : ℕ) : FineCoords L → PowerSeries (CoordField (LandingCoords L)) :=
  fun c => PowerSeries.C (coordElt (fineEmb L c)) + if c = clockCoord L s then returnedTail L else 0

theorem constantCoeff_returnedTail : PowerSeries.constantCoeff (returnedTail L) = 0 := by
  unfold returnedTail
  rw [map_sum]
  refine Finset.sum_eq_zero fun ℓ hℓ => ?_
  have : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
  rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), mul_zero]

open Classical in
theorem constantCoeff_wholeCoord (s : ℕ) (c : FineCoords L) :
    PowerSeries.constantCoeff (wholeCoord L s c) = coordElt (fineEmb L c) := by
  unfold wholeCoord
  split_ifs
  · rw [map_add, constantCoeff_returnedTail, add_zero, PowerSeries.constantCoeff_C]
  · rw [map_add, map_zero, add_zero, PowerSeries.constantCoeff_C]

theorem constantCoeff_aeval_wholeCoord (s : ℕ) (p : MvPolynomial (FineCoords L) ℚ) :
    PowerSeries.constantCoeff (aeval (wholeCoord L s) p)
      = coordPolyMap (fineEmb L) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, coordPolyMap, AlgHom.comp_apply, rename_C]
    simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, aeval_X, hp, constantCoeff_wholeCoord]
    simp [coordPolyMap, coordElt]

theorem wholeCoord_unit (s : ℕ) :
    ∀ p ∈ nonZeroDivisors (MvPolynomial (FineCoords L) ℚ),
      IsUnit (aeval (wholeCoord L s) p) := by
  intro p hp
  rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero,
    constantCoeff_aeval_wholeCoord]
  intro h
  exact nonZeroDivisors.ne_zero hp
    ((coordPolyMap_injective (fineEmb L) (fineEmb_injective L)) (by rw [h, map_zero]))

/-- **The substitution `R_0 ↦ R(u)` of the fine field into series over the chart field.** -/
noncomputable def wholeTwistMap (s : ℕ) :
    CoordField (FineCoords L) →+* PowerSeries (CoordField (LandingCoords L)) :=
  wholeSubst (aeval (wholeCoord L s)) (wholeCoord_unit L s)

theorem wholeTwistMap_coordElt (s : ℕ) (c : FineCoords L) :
    wholeTwistMap L s (coordElt c) = wholeCoord L s c := by
  unfold wholeTwistMap coordElt
  rw [wholeSubst_algebraMap, aeval_X]

end Subst

end SkewRibbonRecognition.Comparison
