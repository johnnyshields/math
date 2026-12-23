-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepMixedWeight.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepMixedWeight.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepMixedWeight.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.FineWeight
import SkewRibbonRecognition.Comparison.LandingMixed3Fine

/-!
# The weight grading of the mixed fine response and of its first matrix

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:finite-block`, `ph:two-copy-equation`
("its actual weight `n r + s + δ - i`"), on the fine series of a mixed landing.  The mixed row
record `ℓ = e_σᵀ D⁻¹`, `σ` the contact column of `s`, has weight `s - B₀ b`, the mixed residual
`Θ_d` has weight `s - d`, and therefore `F_{n, o}` has weight `s - (i_o - δ) + n r` and the first
matrix entry `A_{o j}` has weight `s + r + δ + t - i_o - i_j` for the position weight scaling
`fineWeight`.

* `serDerW_mixedEll`, `serDerW_mixedTheta`, `serDerW_mixedKindF`.
* `fineWeight_fineMixedF`, `fineWeight_fineMixedA`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

section Weight

variable {K : Type*} [Field K] [Algebra ℚ K] {k : ℕ}

/-- **The mixed row record has weight `s - B₀ b`**, `s` the value of the contact column. -/
theorem serDerW_mixedEll (d : Derivation ℚ K K) (h : ℤ → K) (hE : ∀ m, d (h m) = (m : K) * h m)
    (r : ℕ) (B₀ C₀ : Fin k → ℤ) (hD : IsUnit (fixedBlock h r B₀ C₀).det) (σ : Fin k) (s : ℤ)
    (hσ : C₀ σ = s) (b : Fin k) :
    serDerW d r (mixedEll h r B₀ C₀ σ b)
      = PowerSeries.C ((s - B₀ b : ℤ) : K) * mixedEll h r B₀ C₀ σ b := by
  set D := fixedBlock h r B₀ C₀ with hDdef
  set Bm : Matrix (Fin k) (Fin k) K⟦X⟧ := Matrix.diagonal (fun b => PowerSeries.C ((B₀ b : ℤ) : K))
  set Cm : Matrix (Fin k) (Fin k) K⟦X⟧ := Matrix.diagonal (fun c => PowerSeries.C ((C₀ c : ℤ) : K))
  have hinv : derMatrix (serDerW d r) D⁻¹ = -(D⁻¹ * Bm) + Cm * D⁻¹ := by
    rw [derivation_inv _ D hD, derMatrix_fixedBlock_weight d h hE r B₀ C₀]
    have h1 : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D hD
    have h2 : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D hD
    have : D⁻¹ * (Bm * D - D * Cm) * D⁻¹ = D⁻¹ * Bm - Cm * D⁻¹ := by
      calc D⁻¹ * (Bm * D - D * Cm) * D⁻¹
          = D⁻¹ * Bm * (D * D⁻¹) - (D⁻¹ * D) * Cm * D⁻¹ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = D⁻¹ * Bm - Cm * D⁻¹ := by rw [h1, h2]; simp
    rw [this]; abel
  have := congrFun (congrFun hinv σ) b
  simp only [derMatrix, Matrix.map_apply, Matrix.add_apply, Matrix.neg_apply, Cm, Bm,
    Matrix.mul_diagonal, Matrix.diagonal_mul] at this
  unfold mixedEll
  rw [← hDdef, this, hσ]
  push_cast
  rw [map_sub]
  ring

/-- **The mixed residual `Θ_x` has weight `s - x`.** -/
theorem serDerW_mixedTheta (d : Derivation ℚ K K) (h : ℤ → K) (hE : ∀ m, d (h m) = (m : K) * h m)
    (r : ℕ) (B₀ C₀ : Fin k → ℤ) (hD : IsUnit (fixedBlock h r B₀ C₀).det) (σ : Fin k) (s : ℤ)
    (hσ : C₀ σ = s) (x : ℤ) :
    serDerW d r (mixedTheta h r B₀ C₀ σ x)
      = PowerSeries.C ((s - x : ℤ) : K) * mixedTheta h r B₀ C₀ σ x := by
  unfold mixedTheta
  simp only [map_sum, Derivation.leibniz, smul_eq_mul,
    serDerW_mixedEll d h hE r B₀ C₀ hD σ s hσ, serDerW_respSeries d h hE]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have : ((s - x : ℤ) : K) = ((B₀ b - x : ℤ) : K) + ((s - B₀ b : ℤ) : K) := by
    push_cast; ring
  rw [this, map_add]; ring

/-- **The mixed response of either kind has weight `s - (i - δ)`.** -/
theorem serDerW_mixedKindF (d : Derivation ℚ K K) (h : ℤ → K) (hE : ∀ m, d (h m) = (m : K) * h m)
    (κ : Bool) (r : ℕ) (B₀ C₀ : Fin k → ℤ) (hD : IsUnit (fixedBlock h r B₀ C₀).det) (σ : Fin k)
    (s : ℤ) (hσ : C₀ σ = s) (δ i : ℤ) :
    serDerW d r (mixedKindF κ h r B₀ C₀ σ δ i)
      = PowerSeries.C ((s - (i - δ) : ℤ) : K) * mixedKindF κ h r B₀ C₀ σ δ i := by
  cases κ
  · simp only [mixedKindF, Bool.false_eq_true, ite_false, mixedFG, map_neg, mul_neg]
    rw [serDerW_mixedTheta d h hE r B₀ C₀ hD σ s hσ]
  · simp only [mixedKindF, ite_true, mixedFP]
    by_cases hb : ∃ b, B₀ b = i - δ
    · rw [dite_eq_left hb]
      have := serDerW_mixedEll d h hE r B₀ C₀ hD σ s hσ hb.choose
      rw [this, hb.choose_spec]
    · rw [dite_eq_right hb]; simp

end Weight

section Fine

variable {L : LandingData} {k : ℕ}

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgMW {ι : Type*} :
    Algebra ℚ (CoordField ι) := OreLocalization.instAlgebra

/-- **The fine mixed response has weight `s - (i_o - δ) + n r`.** -/
theorem fineWeight_fineMixedF (t r : ℕ) (δ : ℤ) (B₀ C₀ : Fin k → ℤ)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) r B₀ C₀).det) (σ : Fin k) (s : ℤ)
    (hσ : C₀ σ = s) (n : ℤ) (o : OutIn L) :
    fineWeight L t (fineMixedF L t r δ B₀ C₀ σ n o)
      = ((s - ((inPos L o : ℤ) - δ) + r * n : ℤ) : CoordField (FineCoords L)) *
          fineMixedF L t r δ B₀ C₀ σ n o := by
  unfold fineMixedF
  exact der_coeffZ_of_weight _ r _ _
    (serDerW_mixedKindF _ _ (fineWeight_alphabet_fineH t) _ r B₀ C₀ hD σ s hσ δ _) n

/-- **The first mixed matrix entry** `∂_{j} F_{1, o}` has weight `s + r + δ + t - i_o - i_j`. -/
theorem fineWeight_partial_fineMixedF (t r : ℕ) (δ : ℤ) (B₀ C₀ : Fin k → ℤ)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) r B₀ C₀).det) (σ : Fin k) (s : ℤ)
    (hσ : C₀ σ = s) (o j : OutIn L) :
    fineWeight L t (partialField (inFine L j) (fineMixedF L t r δ B₀ C₀ σ 1 o))
      = ((s + r + δ + t - (inPos L o : ℤ) - (inPos L j : ℤ) : ℤ) : CoordField (FineCoords L)) *
          partialField (inFine L j) (fineMixedF L t r δ B₀ C₀ σ 1 o) := by
  have h := partialField_fineWeight t (inFine L j) (fineMixedF L t r δ B₀ C₀ σ 1 o)
  rw [fineWeight_fineMixedF t r δ B₀ C₀ hD σ s hσ] at h
  have hm : inFine L j ∈ weightSet L t := by
    cases j
    · exact outPC_mem_weightSet _
    · exact outGC_mem_weightSet _
  have hw : fineCoordWeight L t (inFine L j) = (inPos L j : ℤ) - t := by
    cases j <;> simp [fineCoordWeight, inFine, inPos]
  rw [if_pos hm, hw] at h
  have hc : partialField (inFine L j) (((s - ((inPos L o : ℤ) - δ) + r * 1 : ℤ) :
      CoordField (FineCoords L)) * fineMixedF L t r δ B₀ C₀ σ 1 o)
      = ((s - ((inPos L o : ℤ) - δ) + r * 1 : ℤ) : CoordField (FineCoords L)) *
        partialField (inFine L j) (fineMixedF L t r δ B₀ C₀ σ 1 o) := by
    have : ((s - ((inPos L o : ℤ) - δ) + r * 1 : ℤ) : CoordField (FineCoords L))
        = algebraMap ℚ _ ((s - ((inPos L o : ℤ) - δ) + r * 1 : ℤ) : ℚ) := by simp
    rw [Derivation.leibniz, this, (partialField (inFine L j)).map_algebraMap]
    simp only [smul_eq_mul, mul_zero, add_zero]
  rw [hc] at h
  push_cast at h ⊢
  linear_combination (-1 : CoordField (FineCoords L)) * h

end Fine

end SkewRibbonRecognition.Comparison
