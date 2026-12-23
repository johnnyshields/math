-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingWave2Const.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingWave2Const.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingWave2Const.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingWave2Cutoff

/-!
# The weights of the cutoff equation are outside constant

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `app:first-responses`, `ph:gradient`: in
`∑_D C_{a,D} F_{D+a,i} + ∂_{x_i} S_a = 0` the weights `C_{a,D}` and the Jacobi currents `J_b` are
evaluations of coherent constants at the returned coordinates, so every outside variation kills
them: `partialField_landingArray`, `partialField_landingR`, `partialField_landingJacobi`.  The
currents `J_1 = 0` and `J_M = 0` hold at a landing (`landingJacobi_one`, `landingJacobi_span`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints

variable {L : LandingData}

/-- A coordinate that is not a returned coordinate does not move the evaluation of the coherent
letters. -/
theorem partialField_landingEv (s : ℕ) (c : LandingCoords L)
    (hc : ∀ x, c ≠ landingEvCoord L s x) (q : CoordRing) :
    partialField c (landingEv L s q) = 0 := by
  classical
  unfold landingEv
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [partialField_algebraMap]
  have : MvPolynomial.pderiv c (MvPolynomial.rename (landingEvCoord L s) q) = 0 := by
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p x hp =>
      rw [map_mul, MvPolynomial.rename_X, Derivation.leibniz, hp, MvPolynomial.pderiv_X,
        Pi.single_apply, if_neg (fun h => hc x h.symm)]
      simp
  rw [this, map_zero]

theorem partialField_evalOne (s : ℕ) (c : LandingCoords L)
    (hc : ∀ x, c ≠ landingEvCoord L s x) (x : GradedRing) :
    partialField c (evalOne (landingEv L s) x) = 0 := by
  classical
  induction x using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | monomial n a =>
    have h : evalOne (landingEv L s) (Polynomial.monomial n a) = landingEv L s a := by
      simp [evalOne, Polynomial.eval₂_monomial]
    rw [h, partialField_landingEv s c hc]

/-- Every outside coordinate is distinct from the returned coordinates. -/
theorem inCoord_ne_landingEvCoord (s : ℕ) (o : OutIn L) :
    ∀ x, inCoord L o ≠ landingEvCoord L s x := by
  intro x
  rcases o with p | g <;> cases x <;> simp [inCoord, landingPC, landingGC, landingEvCoord]

/-- **The difference array of a landing is outside constant.** -/
theorem partialField_landingArray (s : ℕ) (o : OutIn L) (j k : ℕ) :
    partialField (inCoord L o) (landingArray L s j k) = 0 :=
  partialField_evalOne s _ (inCoord_ne_landingEvCoord s o) _

/-- **The returned coefficients are outside constant.** -/
theorem partialField_landingR (o : OutIn L) (ℓ : ℕ) :
    partialField (inCoord L o) (landingR L ℓ) = 0 := by
  classical
  unfold landingR
  rw [partialField_landingX, ite_eq_right]
  rcases o with p | g <;> simp [inCoord, landingPC, landingGC]

/-- **The Jacobi currents of a landing are outside constant.** -/
theorem partialField_landingJacobi (s : ℕ) (o : OutIn L) (b : ℕ) :
    partialField (inCoord L o) (jacobiForm (landingArray L s)
      (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M b) = 0 := by
  classical
  letI : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  unfold jacobiForm
  simp only [map_sum]
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
  have hR : ∀ l : ℤ, partialField (inCoord L o) (if 1 ≤ l then landingR L l.toNat else 0) = 0 :=
    fun l => by
      split_ifs
      · exact partialField_landingR o _
      · exact map_zero _
  have hc : partialField (inCoord L o) (((if k < b then 1 else 0)
      - (if (L.M : ℤ) - b < j then 1 else 0) : CoordField (LandingCoords L))) = 0 := by
    split_ifs <;> simp
  rw [Derivation.leibniz, partialField_landingArray, Derivation.leibniz, hc, hR]
  simp

/-- **`J_1 = 0` at a landing**: the column-zero and top-row duplicate determinants. -/
theorem landingJacobi_one (L : LandingData) (s : ℕ) (hM : 1 ≤ L.M) :
    jacobiForm (landingArray L s) (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M 1
      = 0 := by
  have hV := L.connV
  have hV' := L.connV'
  have hs : (cellProfile L.V).2.schur = (cellProfile L.V').2.schur := by
    have := L.schur_eq
    rwa [cellSchur_of_isConnectedSkew hV, cellSchur_of_isConnectedSkew hV'] at this
  obtain ⟨hcol, hrow⟩ := dup_relations_of_coequal (evalOne (landingEv L s)) (cellProfile L.V).2
    (cellProfile L.V').2 hs L.M (span_profile_xi L) (span_profile_xi' L) (landingR L)
    (fun ℓ hℓ => evalOne_coherentLetter_landing L s ℓ hℓ)
  exact jacobiForm_one _ _ L.M hM (hcol 0 (by omega))
    (hrow L.M (Finset.mem_Icc.mpr ⟨hM, le_rfl⟩))

end SkewRibbonRecognition.Comparison
