-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingWaveFirst.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingWaveFirst.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingWaveFirst.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingWaveResponse
import SkewRibbonRecognition.Comparison.SubstitutionChainFin
import SkewRibbonRecognition.Comparison.LandingWholeFirst

/-!
# The first-order Taylor coefficient of the wave substitution

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy` ("the chain rule on
the first matrix"): for a fine rational function `x`, the constant coefficient of `ψ_w x` is its
image in the chart field, and the coefficient of `u¹` is the first-order Taylor term
`∑_o ∂_o x · w_{M-1,o} + ∂_{R₀} x · R_1`.

* `constantCoeff_waveTwistMap`, `coeff_one_waveTwistMap`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open MvPolynomial Polynomial SkewGluing

variable {L : LandingData}

theorem constantCoeff_waveTwistMap (s : ℕ) (x : CoordField (FineCoords L)) :
    PowerSeries.constantCoeff (waveTwistMap L s x) = fineMap L x := by
  have : (PowerSeries.constantCoeff).comp (waveTwistMap L s) = fineMap L :=
    IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (FineCoords L) ℚ))
      (RingHom.ext fun p => by
        show PowerSeries.constantCoeff (waveTwistMap L s (algebraMap _ _ p))
          = fineMap L (algebraMap _ _ p)
        rw [show waveTwistMap L s (algebraMap _ _ p) = MvPolynomial.aeval (waveCoord L s) p from
          wholeSubst_algebraMap _ _ p, constantCoeff_aeval_waveCoord]
        exact (coordMap_algebraMap (fineEmb L) (fineEmb_injective L) p).symm)
  exact congrArg (fun f => f x) this

/-- The finite set of fine coordinates moved by the substitution. -/
noncomputable def moved (L : LandingData) (s : ℕ) : Finset (FineCoords L) :=
  open Classical in insert (clockCoord L s) (Finset.univ.image (inFine L))

/-- **The first-order coefficient of the wave substitution.** -/
theorem coeff_one_waveTwistMap (s : ℕ) (x : CoordField (FineCoords L)) :
    PowerSeries.coeff 1 (waveTwistMap L s x)
      = ∑ o : OutIn L, fineMap L (partialField (inFine L o) x) *
            PowerSeries.coeff 1 (waveTail L o) +
          fineMap L (partialField (clockCoord L s) x) *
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
  have hS : ∀ c, c ∉ moved L s → D (waveCoord L s c) = 0 := by
    intro c hc
    have hc1 : c ≠ clockCoord L s := fun h => hc (by simp [moved, h])
    have hc2 : ∀ o, c ≠ inFine L o := fun o h => hc (by simp [moved, h])
    have : waveCoord L s c = PowerSeries.C (coordElt (fineEmb L c)) := by
      unfold waveCoord wholeCoord
      rw [if_neg hc1]
      rcases c with c | c
      · exfalso
        exact hc2 c (by cases c <;> rfl)
      · simp
    rw [this]
    simp [D]
  have h := derivation_wholeSubst_fin_fun D hadd hleib hconst (waveCoord L s)
    (waveCoord_unit L s) (moved L s) hS x
  have h' := congrArg PowerSeries.constantCoeff h
  rw [hD, map_sum] at h'
  rw [waveTwistMap]
  rw [h']
  have hterm : ∀ c, PowerSeries.constantCoeff
      ((wholeSubst (MvPolynomial.aeval (waveCoord L s)) (waveCoord_unit L s))
        (partialField c x) * D (waveCoord L s c))
      = fineMap L (partialField c x) * PowerSeries.coeff 1 (waveCoord L s c) := by
    intro c
    have h0 := constantCoeff_waveTwistMap s (partialField c x)
    unfold waveTwistMap at h0
    rw [map_mul, hD, h0]
  simp only [hterm]
  have hnot : clockCoord L s ∉ Finset.univ.image (inFine L) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun o h => inFine_ne_clock s o h
  unfold moved
  rw [Finset.sum_insert hnot, Finset.sum_image (fun a _ b _ h => inFine_injective h)]
  have e1 : ∀ o : OutIn L, PowerSeries.coeff 1 (waveCoord L s (inFine L o))
      = PowerSeries.coeff 1 (waveTail L o) := by
    intro o
    unfold waveCoord
    rw [map_add, wholeCoord, if_neg (inFine_ne_clock s o)]
    have : inFine L o = Sum.inl o := by cases o <;> rfl
    rw [this]
    simp
  have e2 : PowerSeries.coeff 1 (waveCoord L s (clockCoord L s))
      = PowerSeries.coeff 1 (returnedTail L) := by
    unfold waveCoord
    rw [map_add, wholeCoord, if_pos rfl]
    simp [clockCoord]
  simp only [e1, e2]
  ring

end SkewRibbonRecognition.Comparison
