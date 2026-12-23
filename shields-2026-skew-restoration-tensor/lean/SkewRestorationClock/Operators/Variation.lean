/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Variation.lean (proper square)
import Mathlib.RingTheory.Derivation.Basic
import SkewRestorationClock.Operators.Projection

/-!
# Variation of the coefficients

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`, `lem:paired`; the proof's `∂_f L = -L M_{H f} L`).

A variation `∂_f` of the letters is a derivation `D` of the coefficient field `K`.  It acts on
series coefficientwise (`serD`) and on matrices entrywise (`Matrix.map D`).  Leibniz rules:
`serD_mul`, `serD_inv`, `matD_mul`, `matD_mulVec`, `matD_mulMat`.

Main results: `IsPaddedInverse.matD_eq`: if `L` is the padded inverse of the submatrix `M[I, C]`
then `D L = -L (D M) L` for any derivation `D`; `mul_mul_congr`: only the entries of `D M` on
`I × C` enter `L (D M) L`; `IsPaddedInverse.matD_eq_of_agree` combines the two.  This is the
formula `∂_f L = -L M_{H f} L` of the paper, the entries of `∂_f M_H` on the proper rows being
those of `M_{H f}`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix Finset

section Matrices

variable {R : Type*} [CommRing R] (D : Derivation ℤ R R) {n : Type*}

/-- Entrywise application of a derivation. -/
def matD (A : Matrix n n R) : Matrix n n R := A.map D

theorem matD_apply (A : Matrix n n R) (i j : n) : matD D A i j = D (A i j) := rfl

theorem matD_add (A B : Matrix n n R) : matD D (A + B) = matD D A + matD D B := by
  ext i j; simp [matD_apply]

theorem matD_neg (A : Matrix n n R) : matD D (-A) = -matD D A := by
  ext i j; simp [matD_apply]

theorem matD_sub (A B : Matrix n n R) : matD D (A - B) = matD D A - matD D B := by
  ext i j; simp [matD_apply]

/-- Leibniz rule for matrix products. -/
theorem matD_mul [Fintype n] (A B : Matrix n n R) :
    matD D (A * B) = matD D A * B + A * matD D B := by
  ext i j
  simp only [matD_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- Leibniz rule for the action on a vector. -/
theorem matD_mulVec [Fintype n] (A : Matrix n n R) (v : n → R) :
    (fun i => D ((A *ᵥ v) i)) = matD D A *ᵥ v + A *ᵥ fun i => D (v i) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, map_sum, Derivation.leibniz, smul_eq_mul,
    matD_apply, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem matD_one [DecidableEq n] : matD D (1 : Matrix n n R) = 0 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [matD_apply]
  · simp [matD_apply, h]

theorem matD_diagonal [DecidableEq n] (d : n → R) (hd : ∀ i, D (d i) = 0) :
    matD D (Matrix.diagonal d) = 0 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [matD_apply, hd]
  · simp [matD_apply, h]

end Matrices

section PaddedDerivative

variable {R : Type*} [CommRing R] (D : Derivation ℤ R R) {n : Type*} [Fintype n] [DecidableEq n]
  {M L : Matrix n n R} {C I : Finset n}

/-- The diagonal indicator of a finset. -/
def indicator (S : Finset n) : Matrix n n R := Matrix.diagonal fun i => if i ∈ S then 1 else 0

omit [Fintype n] in
theorem matD_indicator (S : Finset n) : matD D (indicator (R := R) S) = 0 := by
  apply matD_diagonal
  intro i
  by_cases h : i ∈ S <;> simp [h]

theorem IsPaddedInverse.indicator_mul (h : IsPaddedInverse M L C I) :
    indicator (R := R) C * L = L := by
  ext c i
  rw [indicator, Matrix.diagonal_mul]
  by_cases hc : c ∈ C
  · simp [hc]
  · simp [hc, h.row_eq_zero c hc i]

theorem IsPaddedInverse.mul_indicator (h : IsPaddedInverse M L C I) :
    L * indicator (R := R) I = L := by
  ext c i
  rw [indicator, Matrix.mul_diagonal]
  by_cases hi : i ∈ I
  · simp [hi]
  · simp [hi, h.col_eq_zero c i hi]

theorem IsPaddedInverse.mul_mul_indicator (h : IsPaddedInverse M L C I) :
    L * M * indicator (R := R) C = indicator C := by
  ext c c'
  rw [indicator, Matrix.mul_diagonal, h.mul_apply_left]
  by_cases hc' : c' ∈ C
  · by_cases hc : c ∈ C
    · simp [hc, hc', h.left c hc c' hc', Matrix.diagonal_apply]
    · simp [hc, hc', Matrix.diagonal_apply, h.row_eq_zero c hc]
  · by_cases hcc : c = c'
    · subst hcc; simp [hc']
    · simp [hc', hcc]

theorem IsPaddedInverse.indicator_mul_mul (h : IsPaddedInverse M L C I) :
    indicator (R := R) I * M * L = indicator I := by
  rw [Matrix.mul_assoc]
  ext i i'
  rw [indicator, Matrix.diagonal_mul, h.mul_apply_right]
  by_cases hi : i ∈ I
  · by_cases hi' : i' ∈ I
    · simp [hi, h.right i hi i' hi', Matrix.diagonal_apply]
    · by_cases hii : i = i'
      · subst hii; exact absurd hi hi'
      · simp [hi, h.col_eq_zero _ i' hi', hii]
  · simp [hi, Matrix.diagonal_apply]

/-- **`D L = -L (D M) L`** for the padded inverse of a submatrix `M[I, C]`. -/
theorem IsPaddedInverse.matD_eq (h : IsPaddedInverse M L C I) :
    matD D L = -(L * matD D M * L) := by
  have e1 : matD D L * M * indicator (R := R) C + L * matD D M * indicator C = 0 := by
    have := congrArg (matD D) h.mul_mul_indicator
    rw [matD_mul D (L * M) _, matD_mul D L M, matD_indicator, mul_zero, add_zero,
      Matrix.add_mul] at this
    exact this
  have e2 : matD D L * indicator (R := R) I = matD D L := by
    have := congrArg (matD D) h.mul_indicator
    rw [matD_mul, matD_indicator, mul_zero, add_zero] at this
    exact this
  have e3 : matD D L * M * L + L * matD D M * L = 0 := by
    have := congrArg (· * L) e1
    simp only [Matrix.add_mul, zero_mul, Matrix.mul_assoc, h.indicator_mul] at this ⊢
    exact this
  have e4 : matD D L * M * L = matD D L := by
    calc matD D L * M * L = matD D L * indicator (R := R) I * M * L := by rw [e2]
      _ = matD D L * (indicator (R := R) I * M * L) := by simp only [Matrix.mul_assoc]
      _ = matD D L := by rw [h.indicator_mul_mul, e2]
  rw [e4] at e3
  exact eq_neg_of_add_eq_zero_left e3

omit [DecidableEq n] in
/-- A matrix supported on the input seats `I` only reads the rows `I` of its right factor. -/
theorem mul_eq_of_rows {L X Y : Matrix n n R} {I : Finset n} (hL : ∀ c, ∀ i ∉ I, L c i = 0)
    (h : ∀ i ∈ I, ∀ j, X i j = Y i j) : L * X = L * Y := by
  ext c j
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ I
  · rw [h i hi j]
  · rw [hL c i hi, zero_mul, zero_mul]

omit [DecidableEq n] in
/-- A matrix supported on the input seats `I` only reads the entries `I` of a vector. -/
theorem mulVec_congr_of_rows {L : Matrix n n R} {I : Finset n} (hL : ∀ c, ∀ i ∉ I, L c i = 0)
    {w w' : n → R} (h : ∀ i ∈ I, w i = w' i) : L *ᵥ w = L *ᵥ w' := by
  ext c
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ I
  · rw [h i hi]
  · rw [hL c i hi, zero_mul, zero_mul]

omit [DecidableEq n] in
/-- `L X L` reads only the entries of `X` on `I × C`, for `L` supported on `C × I`. -/
theorem mul_mul_congr {L X Y : Matrix n n R} {C I : Finset n} (hr : ∀ c ∉ C, ∀ i, L c i = 0)
    (hc : ∀ c, ∀ i ∉ I, L c i = 0) (h : ∀ i ∈ I, ∀ c ∈ C, X i c = Y i c) :
    L * X * L = L * Y * L := by
  ext c i'
  simp only [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ I
  · by_cases hj : j ∈ C
    · rw [h i hi j hj]
    · rw [hr j hj i', mul_zero, mul_zero]
  · rw [hc c i hi, zero_mul, zero_mul, zero_mul, zero_mul]

/-- **`D L = -L M' L`** whenever `D M` and `M'` agree on the selected rows and columns. -/
theorem IsPaddedInverse.matD_eq_of_agree (h : IsPaddedInverse M L C I) {M' : Matrix n n R}
    (hM : ∀ i ∈ I, ∀ c ∈ C, matD D M i c = M' i c) : matD D L = -(L * M' * L) := by
  rw [h.matD_eq D, mul_mul_congr h.row_eq_zero h.col_eq_zero hM]

end PaddedDerivative

section Series

variable {R : Type*} [CommRing R] (D : Derivation ℤ R R) {m : ℕ}

/-- Coefficientwise application of a derivation to a series. -/
noncomputable def serD (g : R⟦X⟧) : R⟦X⟧ := PowerSeries.mk fun n => D (coeff n g)

@[simp]
theorem coeff_serD (g : R⟦X⟧) (n : ℕ) : coeff n (serD D g) = D (coeff n g) := coeff_mk _ _

theorem serD_add (f g : R⟦X⟧) : serD D (f + g) = serD D f + serD D g := by
  ext n; simp

theorem serD_neg (g : R⟦X⟧) : serD D (-g) = -serD D g := by
  ext n; simp

theorem serD_sub (f g : R⟦X⟧) : serD D (f - g) = serD D f - serD D g := by
  ext n; simp

@[simp]
theorem serD_one : serD D (1 : R⟦X⟧) = 0 := by
  ext n
  rw [coeff_serD, coeff_one]
  split_ifs
  · exact Derivation.map_one_eq_zero D
  · simp

/-- Leibniz rule for series. -/
theorem serD_mul (f g : R⟦X⟧) : serD D (f * g) = serD D f * g + f * serD D g := by
  ext n
  simp only [coeff_serD, coeff_mul, map_add, map_sum, Derivation.leibniz, smul_eq_mul,
    Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

theorem serD_ofVec (v : Fin (m + 1) → R) :
    serD D (ofVec m v) = ofVec m fun i => D (v i) := by
  ext n
  rw [coeff_serD]
  by_cases h : n < m + 1
  · rw [coeff_ofVec_of_lt _ h, coeff_ofVec_of_lt _ h]
  · rw [coeff_ofVec_of_not_lt _ h, coeff_ofVec_of_not_lt _ h]
    exact map_zero D

theorem coeffVec_serD (g : R⟦X⟧) : coeffVec m (serD D g) = fun i => D (coeffVec m g i) := by
  ext i; simp [coeffVec]

/-- `D M_g = M_{D g}`. -/
theorem matD_mulMat (g : R⟦X⟧) : matD D (mulMat m g) = mulMat m (serD D g) := by
  ext i j
  rw [matD_apply, mulMat_apply, mulMat_apply]
  split_ifs
  · rw [coeff_serD]
  · exact map_zero D

end Series

section FieldSeries

variable {K : Type*} [Field K] (D : Derivation ℤ K K)

/-- `D (g⁻¹) = -g⁻¹ g⁻¹ D g`. -/
theorem serD_inv {g : K⟦X⟧} (hg : constantCoeff g ≠ 0) :
    serD D g⁻¹ = -(g⁻¹ * g⁻¹ * serD D g) := by
  have h1 : serD D (g * g⁻¹) = 0 := by rw [PowerSeries.mul_inv_cancel g hg, serD_one]
  rw [serD_mul] at h1
  have h2 : g⁻¹ * g = 1 := PowerSeries.inv_mul_cancel g hg
  linear_combination (g⁻¹) * h1 - (serD D g⁻¹) * h2

end FieldSeries

end SkewRestorationClock.Operators
