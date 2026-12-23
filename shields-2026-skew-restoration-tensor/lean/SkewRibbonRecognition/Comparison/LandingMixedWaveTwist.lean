-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingMixedWaveTwist.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingMixedWaveTwist.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingMixedWaveTwist.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingWaveFirst
import SkewRibbonRecognition.Comparison.LandingMixed5Whole

/-!
# The substitution of the waves and the clock on the mixed fine field

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation` ("its native
substitution is `ϑ ↦ ϑ + R₁u + R₂u²`, `x ↦ x + uα`"), at a mixed landing, where the clock is the
denominator coordinate `G'_s = -R₀` and enters with the opposite sign.

* `mixedWaveCoord`, `mixedWaveTwistMap`: every outside coordinate moves by its wave tail and the
  clock `G'_s` by `-∑ R_ℓ u^ℓ`.
* `constantCoeff_mixedWaveTwistMap`, `coeff_one_mixedWaveTwistMap`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open MvPolynomial Polynomial SkewGluing

variable {L : LandingData}

open Classical in
noncomputable def mixedWaveCoord (L : LandingData) (s : ℕ) :
    FineCoords L → PowerSeries (CoordField (LandingCoords L)) :=
  fun c => mixedCoord L s c + Sum.elim (fun o => waveTail L o) (fun _ => 0) c

theorem constantCoeff_mixedWaveCoord (s : ℕ) (c : FineCoords L) :
    PowerSeries.constantCoeff (mixedWaveCoord L s c) = coordElt (fineEmb L c) := by
  unfold mixedWaveCoord
  rw [map_add, constantCoeff_mixedCoord]
  rcases c with o | c
  · simp [constantCoeff_waveTail]
  · simp

theorem constantCoeff_aeval_mixedWaveCoord (s : ℕ) (p : MvPolynomial (FineCoords L) ℚ) :
    PowerSeries.constantCoeff (aeval (mixedWaveCoord L s) p) = coordPolyMap (fineEmb L) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, coordPolyMap, AlgHom.comp_apply, rename_C]
    simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X, hp, constantCoeff_mixedWaveCoord]
    simp [coordPolyMap, coordElt]

theorem mixedWaveCoord_unit (s : ℕ) :
    ∀ p ∈ nonZeroDivisors (MvPolynomial (FineCoords L) ℚ),
      IsUnit (aeval (mixedWaveCoord L s) p) := by
  intro p hp
  rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero,
    constantCoeff_aeval_mixedWaveCoord]
  intro h
  exact nonZeroDivisors.ne_zero hp
    ((coordPolyMap_injective (fineEmb L) (fineEmb_injective L)) (by rw [h, map_zero]))

/-- **The substitution of the clock and the waves on the mixed fine field.** -/
noncomputable def mixedWaveTwistMap (L : LandingData) (s : ℕ) :
    CoordField (FineCoords L) →+* PowerSeries (CoordField (LandingCoords L)) :=
  wholeSubst (aeval (mixedWaveCoord L s)) (mixedWaveCoord_unit s)

theorem mixedWaveTwistMap_coordElt (s : ℕ) (c : FineCoords L) :
    mixedWaveTwistMap L s (coordElt c) = mixedWaveCoord L s c := by
  unfold mixedWaveTwistMap coordElt
  rw [wholeSubst_algebraMap, MvPolynomial.aeval_X]

theorem constantCoeff_mixedWaveTwistMap (s : ℕ) (x : CoordField (FineCoords L)) :
    PowerSeries.constantCoeff (mixedWaveTwistMap L s x) = fineMap L x := by
  have : (PowerSeries.constantCoeff).comp (mixedWaveTwistMap L s) = fineMap L :=
    IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (FineCoords L) ℚ))
      (RingHom.ext fun p => by
        show PowerSeries.constantCoeff (mixedWaveTwistMap L s (algebraMap _ _ p))
          = fineMap L (algebraMap _ _ p)
        rw [show mixedWaveTwistMap L s (algebraMap _ _ p) = MvPolynomial.aeval (mixedWaveCoord L s) p
          from wholeSubst_algebraMap _ _ p, constantCoeff_aeval_mixedWaveCoord]
        exact (coordMap_algebraMap (fineEmb L) (fineEmb_injective L) p).symm)
  exact congrArg (fun f => f x) this

/-- The finite set of fine coordinates moved by the mixed substitution. -/
noncomputable def movedMixed (L : LandingData) (s : ℕ) : Finset (FineCoords L) :=
  open Classical in insert (clockG L s) (Finset.univ.image (inFine L))

/-- **The first-order coefficient of the mixed wave substitution.** -/
theorem coeff_one_mixedWaveTwistMap (s : ℕ) (x : CoordField (FineCoords L)) :
    PowerSeries.coeff 1 (mixedWaveTwistMap L s x)
      = ∑ o : OutIn L, fineMap L (partialField (inFine L o) x) *
            PowerSeries.coeff 1 (waveTail L o) -
          fineMap L (partialField (clockG L s) x) *
            PowerSeries.coeff 1 (returnedTail L) := by
  classical
  set K := CoordField (LandingCoords L) with hK
  let D : PowerSeries K → PowerSeries K := fun f => PowerSeries.derivative (R := K) f
  have hadd : ∀ a b, D (a + b) = D a + D b := fun a b => map_add _ a b
  have hleib : ∀ a b, D (a * b) = a * D b + b * D a := fun a b => by
    have := (PowerSeries.derivative (R := K)).leibniz a b
    simpa [D, smul_eq_mul] using this
  have hconst : ∀ q : ℚ, D (algebraMap ℚ (PowerSeries K) q) = 0 := fun q => by
    have : algebraMap ℚ (PowerSeries K) q = PowerSeries.C (algebraMap ℚ K q) :=
      PowerSeries.algebraMap_apply
    simp [D, this]
  have hD : ∀ f : PowerSeries K, PowerSeries.constantCoeff (D f) = PowerSeries.coeff 1 f := by
    intro f
    show PowerSeries.constantCoeff (PowerSeries.derivative (R := K) f) = _
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative]
    simp
  have hS : ∀ c, c ∉ movedMixed L s → D (mixedWaveCoord L s c) = 0 := by
    intro c hc
    have hc1 : c ≠ clockG L s := fun h => hc (by simp [movedMixed, h])
    have hc2 : ∀ o, c ≠ inFine L o := fun o h => hc (by simp [movedMixed, h])
    have : mixedWaveCoord L s c = PowerSeries.C (coordElt (fineEmb L c)) := by
      unfold mixedWaveCoord mixedCoord
      rw [if_neg hc1]
      rcases c with c | c
      · exfalso
        exact hc2 c (by cases c <;> rfl)
      · simp
    rw [this]
    simp [D]
  have h := derivation_wholeSubst_fin_fun D hadd hleib hconst (mixedWaveCoord L s)
    (mixedWaveCoord_unit s) (movedMixed L s) hS x
  have h' := congrArg PowerSeries.constantCoeff h
  rw [hD, map_sum] at h'
  rw [mixedWaveTwistMap]
  rw [h']
  have hterm : ∀ c, PowerSeries.constantCoeff
      ((wholeSubst (MvPolynomial.aeval (mixedWaveCoord L s)) (mixedWaveCoord_unit s))
        (partialField c x) * D (mixedWaveCoord L s c))
      = fineMap L (partialField c x) * PowerSeries.coeff 1 (mixedWaveCoord L s c) := by
    intro c
    have h0 := constantCoeff_mixedWaveTwistMap s (partialField c x)
    unfold mixedWaveTwistMap at h0
    rw [map_mul, hD, h0]
  simp only [hterm]
  have hnot : clockG L s ∉ Finset.univ.image (inFine L) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun o h => inFine_ne_clockG L s o h
  unfold movedMixed
  rw [Finset.sum_insert hnot, Finset.sum_image (fun a _ b _ h => inFine_injective h)]
  have e1 : ∀ o : OutIn L, PowerSeries.coeff 1 (mixedWaveCoord L s (inFine L o))
      = PowerSeries.coeff 1 (waveTail L o) := by
    intro o
    unfold mixedWaveCoord
    rw [map_add, mixedCoord, if_neg (inFine_ne_clockG L s o)]
    have : inFine L o = Sum.inl o := by cases o <;> rfl
    rw [this]
    simp
  have e2 : PowerSeries.coeff 1 (mixedWaveCoord L s (clockG L s))
      = -PowerSeries.coeff 1 (returnedTail L) := by
    unfold mixedWaveCoord
    rw [map_add, mixedCoord, if_pos rfl]
    simp [clockG]
  simp only [e1, e2]
  ring

end SkewRibbonRecognition.Comparison
