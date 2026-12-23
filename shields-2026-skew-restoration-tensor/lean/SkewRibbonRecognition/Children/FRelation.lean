-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/FRelation.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/FRelation.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/FRelation.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.PsiZero
import SkewCoframeRigidity.Stationary.PositivePowerFinal

/-!
# A clock-rational fine element moves to the rational series of the letters

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet` ("the response `f`
is rational in the true returned clock before any integer-power extraction"): if a fine element
`F` satisfies `F · Q(ϑ) = P(ϑ)` in the fine field, `ϑ = -coordElt (clockG L s)` the clock, with
`Q(ϑ) ≠ 0`, then the whole moving substitution of `F` is the series `P(H)/Q(H)`, `H` the letter
series, through `z^{2M}`: `[z^p] bigTwist F = [z^p] (ratSeries P Q letterSeries).map letterAlg`.

* `bigTwist_clock_theta`, `coeff_ratSeries_eq_bigTwist`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial SkewGluing SkewRibbonRecognition.Comparison SkewCoframeRigidity.Coframe
  SkewCoframeRigidity Polynomial

variable (L : LandingData) (s : ℕ)

local notation "EE" => CoordField (BigCoords L)

/-- The unique ring map `ℚ → EE⟦z⟧`. -/
noncomputable def qC : ℚ →+* PowerSeries EE := (PowerSeries.C (R := EE)).comp (Rat.castHom EE)

/-- The letter series of the enlarged field. -/
noncomputable def thetaSeries : PowerSeries EE :=
  PowerSeries.map (letterAlg L s : CohField →+* EE) letterSeries

theorem trunc_bigTwist_theta (N : ℕ) (hN : N ≤ 2 * L.M + 1) :
    truncMk EE N (bigTwist L s (-coordElt (clockG L s))) = truncMk EE N (thetaSeries L s) := by
  have h1 := bigMoving_neutralPoint L s N (-coordElt (clockG L s))
  have h2 := bigMoving_theta L s N hN
  have : neutralPoint L (-coordElt (clockG L s)) = ⟨_, theta_mem L s⟩ :=
    Subtype.ext (letterAlg_theta L s).symm
  rw [this] at h1
  exact h1.symm.trans h2

theorem map_ratSeries (P Q : ℚ[X]) (hQ : Q.eval₂ (Rat.castHom CohField)
      (PowerSeries.constantCoeff letterSeries) ≠ 0) :
    PowerSeries.map (letterAlg L s : CohField →+* EE) (ratSeries P Q letterSeries) =
      P.eval₂ (qC L) (thetaSeries L s) *
        (Q.eval₂ (qC L) (thetaSeries L s))⁻¹ := by
  set φ : PowerSeries CohField →+* PowerSeries EE := PowerSeries.map (letterAlg L s : CohField →+* EE)
  have hc : ∀ R : ℚ[X], φ (Polynomial.aeval letterSeries R) =
      R.eval₂ (qC L) (thetaSeries L s) := fun R => by
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
    have : φ.comp (algebraMap ℚ (PowerSeries CohField)) = qC L :=
      RingHom.ext_rat _ _
    rw [this]; rfl
  unfold ratSeries
  rw [map_mul, hc]
  congr 1
  have hq0 : PowerSeries.constantCoeff (Polynomial.aeval letterSeries Q) ≠ 0 := by
    have : PowerSeries.constantCoeff (Polynomial.aeval letterSeries Q) =
        Q.eval₂ (Rat.castHom CohField) (PowerSeries.constantCoeff letterSeries) := by
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
      have : (PowerSeries.constantCoeff (R := CohField)).comp
          (algebraMap ℚ (PowerSeries CohField)) = Rat.castHom CohField := RingHom.ext_rat _ _
      rw [this]
    rw [this]; exact hQ
  rw [map_inv_of_constantCoeff_ne_zero (letterAlg L s : CohField →+* EE) _ hq0]
  exact congrArg _ (hc Q)

theorem eval₂_castHom_fineBig (R : ℚ[X]) (x : CoordField (FineCoords L)) :
    fineBigMap L (R.eval₂ (Rat.castHom (CoordField (FineCoords L))) x) =
      R.eval₂ (Rat.castHom EE) (fineBigMap L x) := by
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext_rat _ _

theorem constantCoeff_thetaSeries : PowerSeries.constantCoeff (thetaSeries L s) =
    fineBigMap L (-coordElt (clockG L s)) := by
  unfold thetaSeries
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]
  simp only [letterSeries, seriesOf, PowerSeries.coeff_mk]
  exact letterAlg_theta L s

/-- **A clock-rational fine element moves to the rational series of the letters.** -/
theorem coeff_ratSeries_eq_bigTwist (P Q : ℚ[X]) (F2 : CoordField (FineCoords L))
    (hQ : Q.eval₂ (Rat.castHom (CoordField (FineCoords L))) (-coordElt (clockG L s)) ≠ 0)
    (hrel : F2 * Q.eval₂ (Rat.castHom (CoordField (FineCoords L))) (-coordElt (clockG L s)) =
      P.eval₂ (Rat.castHom (CoordField (FineCoords L))) (-coordElt (clockG L s)))
    (p : ℕ) (hp : p < 2 * L.M + 1) :
    PowerSeries.coeff p (PowerSeries.map (letterAlg L s : CohField →+* EE)
      (ratSeries P Q letterSeries)) = PowerSeries.coeff p (bigTwist L s F2) := by
  classical
  set N := 2 * L.M + 1 with hN
  set Ψ : CoordField (FineCoords L) →+* TruncSeries EE N :=
    (truncMk EE N).comp (bigTwist L s) with hΨ
  have hΨθ : Ψ (-coordElt (clockG L s)) = truncMk EE N (thetaSeries L s) :=
    trunc_bigTwist_theta L s N le_rfl
  have hev : ∀ R : ℚ[X], Ψ (R.eval₂ (Rat.castHom (CoordField (FineCoords L)))
      (-coordElt (clockG L s))) = truncMk EE N (R.eval₂ (qC L) (thetaSeries L s)) := fun R => by
    rw [Polynomial.hom_eval₂, hΨθ, Polynomial.hom_eval₂]
    have : Ψ.comp (Rat.castHom (CoordField (FineCoords L))) = (truncMk EE N).comp (qC L) :=
      RingHom.ext_rat _ _
    rw [this]
  have hQc : PowerSeries.constantCoeff (Q.eval₂ (qC L) (thetaSeries L s)) ≠ 0 := by
    have : PowerSeries.constantCoeff (Q.eval₂ (qC L) (thetaSeries L s)) =
        Q.eval₂ (Rat.castHom EE) (fineBigMap L (-coordElt (clockG L s))) := by
      rw [Polynomial.hom_eval₂, constantCoeff_thetaSeries]
      have : (PowerSeries.constantCoeff (R := EE)).comp (qC L) = Rat.castHom EE :=
        RingHom.ext_rat _ _
      rw [this]
    rw [this, ← eval₂_castHom_fineBig]
    exact (map_ne_zero_iff _ (fineBigMap L).injective).mpr hQ
  have hmul := congrArg Ψ hrel
  rw [map_mul, hev, hev] at hmul
  have hinv : truncMk EE N (Q.eval₂ (qC L) (thetaSeries L s)) *
      truncMk EE N (Q.eval₂ (qC L) (thetaSeries L s))⁻¹ = 1 := by
    rw [← map_mul, PowerSeries.mul_inv_cancel _ hQc, map_one]
  have hF : Ψ F2 = truncMk EE N (P.eval₂ (qC L) (thetaSeries L s) *
      (Q.eval₂ (qC L) (thetaSeries L s))⁻¹) := by
    calc Ψ F2 = Ψ F2 * (truncMk EE N (Q.eval₂ (qC L) (thetaSeries L s)) *
          truncMk EE N (Q.eval₂ (qC L) (thetaSeries L s))⁻¹) := by rw [hinv, mul_one]
      _ = _ := by rw [← mul_assoc, hmul, ← map_mul]
  have hQ' : Q.eval₂ (Rat.castHom CohField) (PowerSeries.constantCoeff letterSeries) ≠ 0 := by
    intro h0
    apply hQc
    have : letterAlg L s (Q.eval₂ (Rat.castHom CohField) (PowerSeries.constantCoeff letterSeries))
        = PowerSeries.constantCoeff (Q.eval₂ (qC L) (thetaSeries L s)) := by
      have e1 : (letterAlg L s : CohField →+* EE).comp (Rat.castHom CohField) = Rat.castHom EE :=
        RingHom.ext_rat _ _
      have e2 : (PowerSeries.constantCoeff (R := EE)).comp (qC L) = Rat.castHom EE :=
        RingHom.ext_rat _ _
      have k1 := Polynomial.hom_eval₂ Q (Rat.castHom CohField)
        (letterAlg L s : CohField →+* EE)
        (PowerSeries.constantCoeff (R := CohField) letterSeries)
      have k2 := Polynomial.hom_eval₂ Q (qC L)
        (PowerSeries.constantCoeff (R := EE)) (thetaSeries L s)
      show (letterAlg L s : CohField →+* EE) _ = PowerSeries.constantCoeff (R := EE) _
      rw [k1, k2, e1, e2]
      congr 1
    rw [← this, h0, map_zero]
  rw [map_ratSeries L s P Q hQ']
  have h1 : truncMk EE N (P.eval₂ (qC L) (thetaSeries L s) *
      (Q.eval₂ (qC L) (thetaSeries L s))⁻¹ - bigTwist L s F2) = 0 := by
    rw [map_sub, ← hF]
    simp only [hΨ, RingHom.comp_apply, sub_self]
  have := (truncMk_eq_zero_iff.mp h1) p hp
  rw [map_sub, sub_eq_zero] at this
  exact this

end SkewRibbonRecognition
