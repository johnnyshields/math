-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/HeqVanishing.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/HeqVanishing.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/HeqVanishing.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.HeqAssemble
import SkewRibbonRecognition.Children.StationaryVanishing
import SkewRibbonRecognition.Children.MixedMovingTheta
import SkewRibbonRecognition.Children.PsiZero

/-!
# Vanishing of the second response of the mixed packet

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:vanishing` applied to the neutral
stationary identity `heq_neutral`: the second response `F₂`, rational in the clock with a
homogeneous weight `w > 2ρ`, vanishes when the second cutoffs vanish.

* `second_response_zero`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewCoframeRigidity.Coframe
  SkewCoframeRigidity Polynomial

variable {L : LandingData} (s : ℕ)

local notation "EE" => CoordField (BigCoords L)

theorem comp_negX_hhom (P Q : ℚ[X]) (a : ℚ)
    {b : ℚ} (h : P.comp (Polynomial.C a * X) * Q = Polynomial.C b * P * Q.comp (Polynomial.C a * X)) :
    (P.comp (-X)).comp (Polynomial.C a * X) * Q.comp (-X) =
      Polynomial.C b * P.comp (-X) * (Q.comp (-X)).comp (Polynomial.C a * X) := by
  have h2 := congrArg (fun R : ℚ[X] => R.comp (-X)) h
  simp only [mul_comp, C_comp, comp_assoc, X_comp, comp_X, neg_comp] at h2 ⊢
  simpa [mul_neg] using h2

theorem second_response_zero (hM : 1 ≤ L.M) (hHT : HalfTurnPair L) (t : EE)
    (hdet : (fullMatrixOf (Function.update (hL L s) L.M t)
      (betaDiagramOf (cellProfile L.V).2)).det = 0)
    (hne : betaDiagramOf (cellProfile L.V).2 ≠ betaDiagramOf (cellProfile L.V).2.rotate)
    (τ : ℕ) (hτ : τ ≤ 1) (Ff dT : ℕ → CoordField (FineCoords L))
    (hc : ∀ a : ℕ, 1 ≤ a → a ≤ L.M - 1 → secondCutoffPiece L s a τ Ff dT (2 + τ) = 0)
    (ht : secondCutoffPiece L s L.M τ (fun _ => 0) dT (2 + τ) = 0)
    (P Q : ℚ[X]) (hQ0 : Q ≠ 0)
    (hQ : Q.eval₂ (Rat.castHom (CoordField (FineCoords L))) (coordElt (clockG L s)) ≠ 0)
    (hrel : Ff 2 * Q.eval₂ (Rat.castHom (CoordField (FineCoords L))) (coordElt (clockG L s)) =
      P.eval₂ (Rat.castHom (CoordField (FineCoords L))) (coordElt (clockG L s)))
    {ρ w : ℕ} (hw : 2 * ρ < w)
    (hhom : P.comp (Polynomial.C ((2 : ℚ) ^ ρ) * X) * Q =
      Polynomial.C ((2 : ℚ) ^ w) * P * Q.comp (Polynomial.C ((2 : ℚ) ^ ρ) * X)) :
    Ff 2 = 0 := by
  classical
  have hev : ∀ R : ℚ[X], (R.comp (-X)).eval₂ (Rat.castHom (CoordField (FineCoords L)))
      (-coordElt (clockG L s)) = R.eval₂ (Rat.castHom (CoordField (FineCoords L)))
      (coordElt (clockG L s)) := fun R => by
    rw [eval₂_comp]; simp
  have hQ' : (Q.comp (-X)).eval₂ (Rat.castHom (CoordField (FineCoords L)))
      (-coordElt (clockG L s)) ≠ 0 := by rw [hev]; exact hQ
  have hrel' : Ff 2 * (Q.comp (-X)).eval₂ (Rat.castHom (CoordField (FineCoords L)))
      (-coordElt (clockG L s)) = (P.comp (-X)).eval₂ (Rat.castHom (CoordField (FineCoords L)))
      (-coordElt (clockG L s)) := by rw [hev, hev]; exact hrel
  have hheq := heq_neutral s hM hHT t hdet τ hτ Ff dT hc ht (P.comp (-X)) (Q.comp (-X)) hQ' hrel'
  have hQc : Q.comp (-X) ≠ 0 := by
    intro h0
    apply hQ0
    have := congrArg (fun R : ℚ[X] => R.comp (-X)) h0
    simpa [comp_assoc] using this
  letI : Algebra CohField EE := (letterAlg L s : CohField →+* EE).toAlgebra
  have hspA : span (betaDiagramOf (cellProfile L.V).2) = L.M := by
    rw [span_betaDiagramOf, (span_profile_xi L), Int.toNat_natCast]
  have hP0 : P.comp (-X) = 0 := by
    refine stationary_vanishing (E := EE) (A := betaDiagramOf (cellProfile L.V).2)
      (B := betaDiagramOf (cellProfile L.V).2.rotate)
      (Endpoints.betaDiagramOf_connected (cellProfile L.V).2)
      (cellProfile L.V).2.zeta_last (cellProfile L.V).2.rotate.zeta_last
      (Endpoints.betaSchur_eq_of_schur_eq (Profile.schur_rotate _).symm) hne (neutralField (fineBigMap L))
      (theta_mem L s) (letters_independent L s _ (by omega))
      (bigMoving L s (2 * span (betaDiagramOf (cellProfile L.V).2)))
      (bigMoving_const L s _ (by omega)) (bigMoving_theta L s _ (by omega)) (P.comp (-X)) (Q.comp (-X)) hQc
      hw (comp_negX_hhom P Q _ hhom) (neutralPoint L (-(dT (2 + τ)))) hheq
  have : P = 0 := by
    have := congrArg (fun R : ℚ[X] => R.comp (-X)) hP0
    simpa [comp_assoc] using this
  subst this
  have : Ff 2 * Q.eval₂ (Rat.castHom (CoordField (FineCoords L))) (coordElt (clockG L s)) = 0 := by
    rw [hrel]; simp
  exact (mul_eq_zero.mp this).resolve_right hQ

end SkewRibbonRecognition
