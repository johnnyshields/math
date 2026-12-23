-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/MixedLetterAlgebra.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/MixedLetterAlgebra.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/MixedLetterAlgebra.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.MovingHom
import SkewRibbonRecognition.Comparison.CoarseIndependence

/-!
# The coherent letters inside an enlarged chart field

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet` ("the positive coarse
letters are independent over the neutral fine field"; "`𝓡` sends `ϑ` to `H`"): the chart field of
a mixed landing is enlarged by fresh coordinates `ℕ`, so that all the coherent letters
`cohLetters i` have images.  The map sends `ϑ = cohLetters 0 ↦ R₀ = -G'_s`, `cohLetters i ↦ R_i`
for `1 ≤ i ≤ M`, and `cohLetters i ↦` a fresh coordinate for `i > M`.

* `letterCoord`, `letterSign`, `letterAlg`: the signed renaming and the induced field map.
* `letterAlg_apply`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial SkewGluing SkewRibbonRecognition.Comparison SkewCoframeRigidity.Coframe

variable (L : LandingData) (s : ℕ)

/-- The enlarged coordinate set. -/
abbrev BigCoords (L : LandingData) := LandingCoords L ⊕ ℕ

/-- The coordinate carrying the coherent letter `i`. -/
def letterCoord : ℕ → BigCoords L := fun i =>
  if i = 0 then .inl (fineEmb L (clockG L s))
  else if i ≤ L.M then .inl (.inr (.inr (.inr i))) else .inr i

theorem letterCoord_injective : Function.Injective (letterCoord L s) := by
  intro i j h
  unfold letterCoord at h
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · omega
  · by_cases hj' : j ≤ L.M <;> simp [hi, hj, hj', clockG, fineEmb] at h
  · by_cases hi' : i ≤ L.M <;> simp [hi, hj, hi', clockG, fineEmb] at h
  · by_cases hi' : i ≤ L.M <;> by_cases hj' : j ≤ L.M <;> simp [hi, hj, hi', hj'] at h <;> omega

/-- The sign of the letter: `ϑ = R₀ = -G'_s`, and `H_i = R_i`. -/
def letterSign : ℕ → ℚ := fun i => if i = 0 then -1 else 1

theorem letterSign_sq (i : ℕ) : letterSign i * letterSign i = 1 := by
  unfold letterSign; split_ifs <;> norm_num

/-- The sign-flip substitution of the coherent polynomial ring. -/
noncomputable def signFlip : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPolynomial ℕ ℚ :=
  aeval fun i => C (letterSign i) * X i

theorem signFlip_involutive (p : MvPolynomial ℕ ℚ) : signFlip (signFlip p) = p := by
  have : (signFlip.comp signFlip) = AlgHom.id ℚ _ := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [AlgHom.comp_apply, signFlip, aeval_X, map_mul, aeval_C, algebraMap_eq,
      AlgHom.id_apply]
    rw [← mul_assoc, ← C_mul, letterSign_sq, C_1, one_mul]
  exact congrArg (fun g => g p) this

theorem signFlip_injective : Function.Injective signFlip :=
  fun a b h => by rw [← signFlip_involutive a, h, signFlip_involutive]

/-- The coherent polynomial ring in the enlarged chart field, by the signed renaming. -/
noncomputable def letterPoly : MvPolynomial ℕ ℚ →ₐ[ℚ] CoordField (BigCoords L) :=
  (coordPolyMap (letterCoord L s)).comp signFlip

theorem letterPoly_injective : Function.Injective (letterPoly L s) :=
  (coordPolyMap_injective _ (letterCoord_injective L s)).comp signFlip_injective

/-- **The coherent field in the enlarged chart field.** -/
noncomputable def letterAlg : CohField →ₐ[ℚ] CoordField (BigCoords L) :=
  IsFractionRing.liftAlgHom (letterPoly_injective L s)

theorem letterAlg_cohLetters (i : ℕ) :
    letterAlg L s (cohLetters i) = (letterSign i : CoordField (BigCoords L)) *
      coordElt (letterCoord L s i) := by
  unfold letterAlg cohLetters
  rw [IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap]
  unfold coordElt
  have h1 : signFlip (X i : MvPolynomial ℕ ℚ) = C (letterSign i) * X i := by
    simp [signFlip]
  have h2 : letterPoly L s (X i) = algebraMap ℚ (CoordField (BigCoords L)) (letterSign i) *
      algebraMap (MvPolynomial (BigCoords L) ℚ) (CoordField (BigCoords L))
        (X (letterCoord L s i)) := by
    show (IsScalarTower.toAlgHom ℚ (MvPolynomial (BigCoords L) ℚ) (CoordField (BigCoords L)))
      (rename (letterCoord L s) (signFlip (X i))) = _
    rw [h1, map_mul, rename_C, rename_X, map_mul]
    congr 1
    rw [← MvPolynomial.algebraMap_eq]
    exact (IsScalarTower.algebraMap_apply ℚ (MvPolynomial (BigCoords L) ℚ)
      (CoordField (BigCoords L)) _).symm
  show (letterPoly L s) (X i) = _
  rw [h2]
  simp

/-- Algebraic independence transfers along an isomorphism of the base fields compatible with the
structure maps. -/
theorem algebraicIndependent_of_equiv {A F E ι : Type*} [Field A] [Field F] [Field E]
    [Algebra A E] [Algebra F E] (e : F ≃+* A)
    (he : ∀ c : F, algebraMap A E (e c) = algebraMap F E c) {x : ι → E}
    (h : AlgebraicIndependent A x) : AlgebraicIndependent F x := by
  have key : ∀ p : MvPolynomial ι F, (MvPolynomial.aeval x : MvPolynomial ι F →ₐ[F] E) p =
      (MvPolynomial.aeval x : MvPolynomial ι A →ₐ[A] E)
        (MvPolynomial.map (e : F →+* A) p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => simp [he]
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p j hp => rw [map_mul, map_mul, map_mul, hp]; simp
  change Function.Injective (MvPolynomial.aeval x : MvPolynomial ι F →ₐ[F] E)
  intro p q hpq
  have := h (by rw [← key, ← key]; exact hpq : (MvPolynomial.aeval x :
    MvPolynomial ι A →ₐ[A] E) (MvPolynomial.map (e : F →+* A) p) =
    (MvPolynomial.aeval x : MvPolynomial ι A →ₐ[A] E) (MvPolynomial.map (e : F →+* A) q))
  exact MvPolynomial.map_injective _ e.injective this

end SkewRibbonRecognition
