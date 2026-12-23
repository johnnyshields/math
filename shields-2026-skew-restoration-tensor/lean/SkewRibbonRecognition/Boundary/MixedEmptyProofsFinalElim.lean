-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsFinalElim.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsFinalElim.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsFinalElim.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.MixedEmptyProofsFinalSubst
import SkewRibbonRecognition.Boundary.MixedEmptyProofsStepConst

/-!
# The fixed-block data depend on the short letters only

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "An empty upper over a mixed
inner" (`app:mixed-empty`, `rt:mixed-empty`), the sentence that the lawful substitution leaves all
short data unchanged.

* `constMat_schurOf`: the constant coefficient of a Schur complement is the Schur complement of the
  constant coefficients.
* `constMat_elimSchur_congr`: letters that agree below the period give Schur complements with the
  same constant coefficients.
* `elimSchur_delay`: the delay `d` multiplies the second row of the Schur complement by `u^d`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries Matrix Finset

section Elim

variable {K : Type*} [Field K] {q : ℕ}

theorem constMat_schurOf (D : Matrix (Fin q) (Fin q) K⟦X⟧) (Xm : Matrix (Fin q) (Fin 2) K⟦X⟧)
    (Ym : Matrix (Fin 2) (Fin q) K⟦X⟧) (Zm : Matrix (Fin 2) (Fin 2) K⟦X⟧)
    (hu : IsUnit (constMat D).det) :
    constMat (schurOf D Xm Ym Zm) = constMat Zm - constMat Ym * (constMat D)⁻¹ * constMat Xm := by
  have hinv : constMat D⁻¹ = (constMat D)⁻¹ := by
    symm
    refine Matrix.inv_eq_left_inv ?_
    have h3 := Matrix.nonsing_inv_mul D (isUnit_det_of_constMat D hu)
    have h4 := congrArg (fun A => constMat A) h3
    simp only [constMat, Matrix.map_mul] at h4 ⊢
    rw [h4]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  rw [← hinv]
  simp only [schurOf, constMat]
  rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul]

theorem constMat_Lmat {p w : ℕ} (h : ℤ → K) (r : ℤ) (rp : Fin p → ℤ) (dd : Fin p → ℕ)
    (cp : Fin w → ℤ) (i : Fin p) (j : Fin w) :
    constMat (Lmat h r rp dd cp) i j = if dd i = 0 then h (rp i - cp j) else 0 := by
  simp only [constMat, Matrix.map_apply, ← coeff_zero_eq_constantCoeff, coeff_Lmat]
  by_cases hd : dd i = 0
  · simp [hd]
  · simp [hd]

/-- **Letters agreeing below the period give the same constants.** -/
theorem constMat_elimBlocks_congr (h h' : ℤ → K) (r : ℤ) (bph cph : Fin q → ℤ) (v t0 s0 β : ℤ)
    (d : ℕ) (hagree : ∀ j, j < r → h' j = h j) (hb : ∀ i, bph i < r) (hc : ∀ i, 0 ≤ cph i)
    (hv : v < r) (hβ : β < r) (ht : 0 ≤ t0) (hs : 0 ≤ s0) :
    constMat (elimBlocks h' r bph cph v t0 s0 β d).1 = constMat (elimBlocks h r bph cph v t0 s0 β d).1 ∧
    constMat (elimBlocks h' r bph cph v t0 s0 β d).2.1 =
      constMat (elimBlocks h r bph cph v t0 s0 β d).2.1 ∧
    constMat (elimBlocks h' r bph cph v t0 s0 β d).2.2.1 =
      constMat (elimBlocks h r bph cph v t0 s0 β d).2.2.1 ∧
    constMat (elimBlocks h' r bph cph v t0 s0 β d).2.2.2 =
      constMat (elimBlocks h r bph cph v t0 s0 β d).2.2.2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;>
    simp only [elimBlocks, constMat_Lmat] <;> split_ifs <;> try rfl
  · exact hagree _ (by have := hb i; have := hc j; omega)
  · have : (![t0, s0] : Fin 2 → ℤ) j ≥ 0 := by fin_cases j <;> simpa
    exact hagree _ (by have := hb i; omega)
  · have : (![v, β] : Fin 2 → ℤ) i < r := by fin_cases i <;> simpa
    exact hagree _ (by have := hc j; omega)
  · have h1 : (![v, β] : Fin 2 → ℤ) i < r := by fin_cases i <;> simpa
    have h2 : (![t0, s0] : Fin 2 → ℤ) j ≥ 0 := by fin_cases j <;> simpa
    exact hagree _ (by omega)

/-- **The delay multiplies the second row by `u^d`.** -/
theorem elimSchur_delay (h : ℤ → K) (r : ℤ) (bph cph : Fin q → ℤ) (v t0 s0 β : ℤ) (d : ℕ) :
    elimSchur h r bph cph v t0 s0 β d =
      Matrix.diagonal ![1, (X : K⟦X⟧) ^ d] * elimSchur h r bph cph v t0 s0 β 0 := by
  have hY : Lmat h r ![v, β] ![0, d] cph =
      Matrix.diagonal ![1, (X : K⟦X⟧) ^ d] * Lmat h r ![v, β] ![0, 0] cph := by
    ext i j; fin_cases i <;> simp [Lmat, Matrix.diagonal_mul]
  have hZ : Lmat h r ![v, β] ![0, d] ![t0, s0] =
      Matrix.diagonal ![1, (X : K⟦X⟧) ^ d] * Lmat h r ![v, β] ![0, 0] ![t0, s0] := by
    ext i j; fin_cases i <;> simp [Lmat, Matrix.diagonal_mul]
  simp only [elimSchur, schurOf, elimBlocks]
  rw [hY, hZ]
  simp only [Matrix.mul_sub, Matrix.mul_assoc]

/-- **Letters agreeing below the period give the same constants of the Schur complement.** -/
theorem constMat_elimSchur_congr (h h' : ℤ → K) (r : ℤ) (bph cph : Fin q → ℤ) (v t0 s0 β : ℤ)
    (d : ℕ) (hagree : ∀ j, j < r → h' j = h j) (hb : ∀ i, bph i < r) (hc : ∀ i, 0 ≤ cph i)
    (hv : v < r) (hβ : β < r) (ht : 0 ≤ t0) (hs : 0 ≤ s0)
    (hD : (constBlock h bph cph).det ≠ 0) :
    constMat (elimSchur h' r bph cph v t0 s0 β d) = constMat (elimSchur h r bph cph v t0 s0 β d) := by
  obtain ⟨e1, e2, e3, e4⟩ := constMat_elimBlocks_congr h h' r bph cph v t0 s0 β d hagree hb hc hv hβ
    ht hs
  have hu : IsUnit (constMat (elimBlocks h r bph cph v t0 s0 β d).1).det := by
    rw [constMat_elim]; exact IsUnit.mk0 _ hD
  unfold elimSchur
  rw [constMat_schurOf _ _ _ _ (by rw [e1]; exact hu), constMat_schurOf _ _ _ _ hu, e1, e2, e3, e4]

end Elim

end SkewRibbonRecognition
