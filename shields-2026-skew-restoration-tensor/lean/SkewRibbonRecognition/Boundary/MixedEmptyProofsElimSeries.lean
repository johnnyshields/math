-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsElimSeries.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsElimSeries.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsElimSeries.lean (dependency closure of the cell admission)
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Block Toeplitz truncations of causal series matrices

Formalizes the algebra behind `shields-2026-skew-ribbon-recognition.tex`, appendix "An empty upper
over a mixed inner" (`app:mixed-empty`, `rt:mixed-empty`), paragraph "Complete fixed-block
elimination": the causal symbols `L_{bc}(u)` act on the copies of a periodic matrix by block lower
triangular Toeplitz matrices, and the inverse of a finite truncation is the truncation of the
causal inverse.

* `toep k A`: the `k`-copy truncation of a matrix of power series, with entry
  `[u^{a - b}] A_{ij}` at the copies `b ≤ a` and zero above the diagonal.
* `toep_mul`: the truncation is multiplicative, for rectangular matrices.
* `toep_inv`: the inverse of a truncated block whose constant coefficient is invertible is the
  truncation of the causal inverse.
* `toep_schur`: the Schur complement of a truncated fixed block inside truncated matrices is the
  truncation of the series Schur complement.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries Matrix Finset

section Toep

variable {R : Type*} [CommRing R]

/-- The `k`-copy block lower triangular Toeplitz truncation of a matrix of power series. -/
noncomputable def toep {ι κ : Type*} (k : ℕ) (A : Matrix ι κ R⟦X⟧) :
    Matrix (ι × Fin k) (κ × Fin k) R :=
  Matrix.of fun p q => if q.2 ≤ p.2 then coeff ((p.2 : ℕ) - q.2) (A p.1 q.1) else 0

/-- A convolution over the copies of a truncation. -/
theorem sum_fin_conv {k : ℕ} (a b : Fin k) (f g : ℕ → R) :
    ∑ c : Fin k, (if c ≤ a then f ((a : ℕ) - c) else 0) * (if b ≤ c then g ((c : ℕ) - b) else 0)
      = if b ≤ a then ∑ p ∈ antidiagonal ((a : ℕ) - b), f p.1 * g p.2 else 0 := by
  classical
  by_cases hba : b ≤ a
  · simp only [hba, ↓reduceIte]
    have hba' : (b : ℕ) ≤ a := hba
    let F : ℕ → R := fun c => (if c ≤ (a : ℕ) then f ((a : ℕ) - c) else 0) *
      (if (b : ℕ) ≤ c then g (c - b) else 0)
    have h1 : ∑ c : Fin k, (if c ≤ a then f ((a : ℕ) - c) else 0) *
        (if b ≤ c then g ((c : ℕ) - b) else 0) = ∑ c : Fin k, F c := rfl
    rw [h1, Fin.sum_univ_eq_sum_range F k]
    have h2 : ∑ c ∈ range k, F c = ∑ c ∈ Icc (b : ℕ) a, F c := by
      symm
      refine Finset.sum_subset (fun c hc => ?_) (fun c _ hc => ?_)
      · simp only [mem_Icc, mem_range] at hc ⊢
        have := a.isLt; omega
      · simp only [mem_Icc, not_and, not_le] at hc
        by_cases h3 : (b : ℕ) ≤ c
        · have := hc h3
          simp only [F, not_le.2 this, ↓reduceIte, zero_mul]
        · simp only [F, h3, ↓reduceIte, mul_zero]
    rw [h2, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => f x * g y)]
    refine Finset.sum_nbij' (fun c => (a : ℕ) - c) (fun x => (a : ℕ) - x) ?_ ?_ ?_ ?_ ?_
    · intro c hc; simp only [mem_Icc, mem_range] at hc ⊢; omega
    · intro x hx; simp only [mem_Icc, mem_range] at hx ⊢; omega
    · intro c hc; simp only [mem_Icc] at hc; omega
    · intro x hx; simp only [mem_range] at hx; omega
    · intro c hc
      simp only [mem_Icc] at hc
      simp only [F, hc.2, hc.1, ↓reduceIte]
      congr 2; omega
  · simp only [hba, ↓reduceIte]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases h1 : c ≤ a
    · by_cases h2 : b ≤ c
      · exact absurd (h2.trans h1) hba
      · simp [h2]
    · simp [h1]

variable {ι κ ν : Type*}

theorem toep_apply (k : ℕ) (A : Matrix ι κ R⟦X⟧) (i : ι) (a : Fin k) (j : κ) (b : Fin k) :
    toep k A (i, a) (j, b) = if b ≤ a then coeff ((a : ℕ) - b) (A i j) else 0 := rfl

/-- **The truncation is multiplicative.** -/
theorem toep_mul [Fintype κ] (k : ℕ) (A : Matrix ι κ R⟦X⟧) (B : Matrix κ ν R⟦X⟧) :
    toep k (A * B) = toep k A * toep k B := by
  classical
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, toep_apply]
  simp only [toep_apply, Matrix.mul_apply, map_sum, coeff_mul]
  rw [Finset.sum_comm]
  have : ∀ m : κ, ∑ c : Fin k, (if c ≤ a then coeff ((a : ℕ) - c) (A i m) else 0) *
      (if b ≤ c then coeff ((c : ℕ) - b) (B m j) else 0) =
      if b ≤ a then ∑ p ∈ antidiagonal ((a : ℕ) - b),
        coeff p.1 (A i m) * coeff p.2 (B m j) else 0 := fun m =>
    sum_fin_conv a b (fun n => coeff n (A i m)) (fun n => coeff n (B m j))
  simp only [this]
  by_cases hba : b ≤ a
  · simp only [hba, ↓reduceIte]
    exact Finset.sum_comm
  · simp [hba]

theorem toep_one [DecidableEq ι] (k : ℕ) : toep k (1 : Matrix ι ι R⟦X⟧) = 1 := by
  classical
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [toep_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hab : a = b
    · subst hab; simp
    · by_cases hle : b ≤ a
      · have : (a : ℕ) - b ≠ 0 := by
          have h1 := Fin.le_def.mp hle
          have h2 : (a : ℕ) ≠ b := fun h => hab (Fin.ext h)
          omega
        simp [hle, hab, coeff_one, this]
      · simp [hle, hab]
  · simp [hij]

theorem toep_add (k : ℕ) (A B : Matrix ι κ R⟦X⟧) : toep k (A + B) = toep k A + toep k B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [toep_apply, Matrix.add_apply, map_add]
  split_ifs <;> simp

theorem toep_neg (k : ℕ) (A : Matrix ι κ R⟦X⟧) : toep k (-A) = -toep k A := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [toep_apply, Matrix.neg_apply, map_neg]
  split_ifs <;> simp

theorem toep_sub (k : ℕ) (A B : Matrix ι κ R⟦X⟧) : toep k (A - B) = toep k A - toep k B := by
  rw [sub_eq_add_neg, toep_add, toep_neg, ← sub_eq_add_neg]

/-- The constant coefficient of a matrix of series. -/
noncomputable def constMat (A : Matrix ι κ R⟦X⟧) : Matrix ι κ R := A.map (constantCoeff)

/-- A square matrix of series with invertible constant coefficient has a causal inverse. -/
theorem isUnit_det_of_constMat [Fintype ι] [DecidableEq ι] (D : Matrix ι ι R⟦X⟧)
    (h : IsUnit (constMat D).det) : IsUnit D.det := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have : constantCoeff D.det = (constMat D).det := by
    rw [constMat, RingHom.map_det]; rfl
  rwa [this]

/-- **The inverse of a truncation is the truncation of the causal inverse.** -/
theorem toep_inv [Fintype ι] [DecidableEq ι] (k : ℕ) (D : Matrix ι ι R⟦X⟧)
    (h : IsUnit (constMat D).det) : (toep k D)⁻¹ = toep k D⁻¹ := by
  have hu := isUnit_det_of_constMat D h
  refine Matrix.inv_eq_right_inv ?_
  rw [← toep_mul, Matrix.mul_nonsing_inv D hu, toep_one]

theorem toep_det_ne [Fintype ι] [DecidableEq ι] (k : ℕ) (D : Matrix ι ι R⟦X⟧)
    (h : IsUnit (constMat D).det) : IsUnit (toep k D).det := by
  have hu := isUnit_det_of_constMat D h
  have h1 : toep k D * toep k D⁻¹ = 1 := by
    rw [← toep_mul, Matrix.mul_nonsing_inv D hu, toep_one]
  have := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_one] at this
  exact IsUnit.of_mul_eq_one _ this

/-- **The Schur complement of a truncated fixed block** is the truncation of the series Schur
complement. -/
theorem toep_schur [Fintype ι] [DecidableEq ι] [Fintype κ] (k : ℕ) (D : Matrix ι ι R⟦X⟧)
    (h : IsUnit (constMat D).det) (X : Matrix ι ν R⟦X⟧) (Y : Matrix κ ι R⟦X⟧)
    (Z : Matrix κ ν R⟦X⟧) :
    toep k Z - toep k Y * (toep k D)⁻¹ * toep k X = toep k (Z - Y * D⁻¹ * X) := by
  rw [toep_inv k D h, toep_sub, toep_mul, toep_mul]

/-- **The elimination of a truncated fixed block.**  A matrix whose fixed block is the truncation
of `D`, and whose remaining rows and columns select copies of truncated series matrices, has the
determinant of the fixed block times that of the selected copies of the series Schur complement. -/
theorem det_toep_schur [Fintype ι] [DecidableEq ι] {p w O : Type*} [Fintype p] [Fintype w]
    [Fintype O] [DecidableEq O] (k : ℕ) (D : Matrix ι ι R⟦X⟧) (h : IsUnit (constMat D).det)
    (X : Matrix ι w R⟦X⟧) (Y : Matrix p ι R⟦X⟧) (Z : Matrix p w R⟦X⟧)
    (e : O → p × Fin k) (f : O → w × Fin k) :
    (Matrix.fromBlocks (toep k D) ((toep k X).submatrix id f) ((toep k Y).submatrix e id)
        ((toep k Z).submatrix e f)).det =
      (toep k D).det * ((toep k (Z - Y * D⁻¹ * X)).submatrix e f).det := by
  classical
  letI : Invertible (toep k D) := Matrix.invertibleOfIsUnitDet _ (toep_det_ne k D h)
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
  congr 2
  rw [← toep_schur k D h X Y Z]
  ext i j
  simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rfl

end Toep

end SkewRibbonRecognition
