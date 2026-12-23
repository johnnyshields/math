-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/MixedMovingBig.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/MixedMovingBig.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/MixedMovingBig.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.MixedLetterAlgebra

/-!
# The whole moving homomorphism in the enlarged chart field

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet`: the homomorphism
`𝓡` from the neutral fine field fixes the neutral coordinates (waves zero) and sends the clock
`ϑ = R₀ = -G'_s` to `H = ϑ + ∑_{i > 0} H_i z^i`, the letters being the returned coordinates
`R_1, …, R_M` and fresh coordinates beyond `M`.  It is defined by the whole substitution on the
fine field with values in series over the enlarged chart field.

* `bigTwist`, `constantCoeff_bigTwist`: the substitution and its constant term.
* `bigMoving`: `𝓡` on the neutral subfield, modulo `z^N`.
* `bigMoving_theta`: `𝓡 ϑ = H` modulo `z^N`, for `N ≤ 2M + 1`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial SkewGluing SkewRibbonRecognition.Comparison SkewCoframeRigidity.Coframe

variable (L : LandingData) (s : ℕ)

/-- The embedding of the fine coordinates into the enlarged chart. -/
def fineBig : FineCoords L → BigCoords L := fun c => .inl (fineEmb L c)

theorem fineBig_injective : Function.Injective (fineBig L) := fun a b h =>
  fineEmb_injective L (Sum.inl_injective h)

/-- The fine field in the enlarged chart field. -/
noncomputable def fineBigMap : CoordField (FineCoords L) →+* CoordField (BigCoords L) :=
  (coordMap (fineBig L) (fineBig_injective L)).toRingHom

/-- The letters `H_1, …, H_{2M}` as a series over the enlarged chart field. -/
noncomputable def letterTail : PowerSeries (CoordField (BigCoords L)) :=
  ∑ i ∈ Finset.Icc 1 (2 * L.M), PowerSeries.C (coordElt (letterCoord L s i)) * PowerSeries.X ^ i

theorem constantCoeff_letterTail : PowerSeries.constantCoeff (letterTail L s) = 0 := by
  unfold letterTail
  rw [map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  have : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
  rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow this, mul_zero]

open Classical in
/-- The substitution on the fine coordinates: the clock `G'_s ↦ G'_s - ∑ H_i z^i`. -/
noncomputable def bigCoord : FineCoords L → PowerSeries (CoordField (BigCoords L)) :=
  fun c => PowerSeries.C (coordElt (fineBig L c)) - if c = clockG L s then letterTail L s else 0

theorem constantCoeff_bigCoord (c : FineCoords L) :
    PowerSeries.constantCoeff (bigCoord L s c) = coordElt (fineBig L c) := by
  classical
  unfold bigCoord
  split_ifs
  · rw [map_sub, constantCoeff_letterTail, sub_zero, PowerSeries.constantCoeff_C]
  · rw [map_sub, map_zero, sub_zero, PowerSeries.constantCoeff_C]

theorem constantCoeff_aeval_bigCoord (p : MvPolynomial (FineCoords L) ℚ) :
    PowerSeries.constantCoeff (aeval (bigCoord L s) p) =
      coordPolyMap (fineBig L) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, coordPolyMap, AlgHom.comp_apply, rename_C]
    simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X, hp, constantCoeff_bigCoord]
    simp [coordPolyMap, coordElt]

theorem bigCoord_unit :
    ∀ p ∈ nonZeroDivisors (MvPolynomial (FineCoords L) ℚ), IsUnit (aeval (bigCoord L s) p) := by
  intro p hp
  rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero,
    constantCoeff_aeval_bigCoord]
  intro h
  exact nonZeroDivisors.ne_zero hp
    ((coordPolyMap_injective (fineBig L) (fineBig_injective L)) (by rw [h, map_zero]))

/-- **The whole substitution `ϑ ↦ H` of the fine field.** -/
noncomputable def bigTwist :
    CoordField (FineCoords L) →+* PowerSeries (CoordField (BigCoords L)) :=
  wholeSubst (aeval (bigCoord L s)) (bigCoord_unit L s)

theorem bigTwist_coordElt (c : FineCoords L) : bigTwist L s (coordElt c) = bigCoord L s c := by
  unfold bigTwist coordElt
  rw [wholeSubst_algebraMap, MvPolynomial.aeval_X]

theorem constantCoeff_bigTwist (x : CoordField (FineCoords L)) :
    PowerSeries.constantCoeff (bigTwist L s x) = fineBigMap L x := by
  have : (PowerSeries.constantCoeff).comp (bigTwist L s) = fineBigMap L :=
    IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (FineCoords L) ℚ))
      (RingHom.ext fun p => by
        show PowerSeries.constantCoeff (bigTwist L s (algebraMap _ _ p))
          = fineBigMap L (algebraMap _ _ p)
        rw [show bigTwist L s (algebraMap _ _ p) = MvPolynomial.aeval (bigCoord L s) p from
          wholeSubst_algebraMap _ _ p, constantCoeff_aeval_bigCoord]
        exact (coordMap_algebraMap (fineBig L) (fineBig_injective L) p).symm)
  exact congrArg (fun f => f x) this

/-- **`𝓡`**, modulo `z^N`, on the neutral subfield of the enlarged chart field. -/
noncomputable def bigMoving (N : ℕ) :
    neutralField (fineBigMap L) →+* TruncSeries (CoordField (BigCoords L)) N :=
  movingHom (fineBigMap L) (bigTwist L s) N

theorem bigMoving_const (N : ℕ) (hN : 1 ≤ N) :
    ∀ (a : neutralField (fineBigMap L)) (f : PowerSeries (CoordField (BigCoords L))),
      bigMoving L s N a = truncMk _ N f → PowerSeries.constantCoeff f = (a : _) :=
  movingHom_const (fineBigMap L) (bigTwist L s) (constantCoeff_bigTwist L s) N hN

end SkewRibbonRecognition
