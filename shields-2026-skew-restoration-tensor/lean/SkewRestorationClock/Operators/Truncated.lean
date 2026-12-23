/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Truncated.lean (proper square)
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Truncated multiplication operators

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`, `eq:operators`).

For a series `g` over a commutative ring `A`, `mulMat m g` is the matrix of multiplication by `g`
on series modulo `z^(m+1)`, in the monomial basis `1, z, …, z^m`: the lower triangular Toeplitz
matrix `(i, j) ↦ g_{i-j}`.  It reads only the coefficients of `g` in degrees `0, …, m`.  A vector
of coefficients in degrees `0, …, m` is a function `Fin (m+1) → A`; `coeffVec` and `ofVec` pass
between vectors and series.

Main results: `mulMat_mul` (`M_{fg} = M_f M_g`), `mulMat_comm`, `mulMat_mulVec`
(`M_g` applied to the vector of `f` is the vector of `g f`), `mulMat_congr` (only the first
`m+1` coefficients matter), and invertibility of `M_g` when `g` has unit constant term
(`mulMat_inv_mul`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix Finset

variable {A : Type*} [CommRing A] {m : ℕ}

/-- The coefficients of a series in degrees `0, …, m`, as a vector. -/
noncomputable def coeffVec (m : ℕ) (g : A⟦X⟧) : Fin (m + 1) → A := fun i => coeff (i : ℕ) g

/-- The polynomial series with the given coefficients in degrees `0, …, m`. -/
noncomputable def ofVec (m : ℕ) (v : Fin (m + 1) → A) : A⟦X⟧ :=
  PowerSeries.mk fun n => if h : n < m + 1 then v ⟨n, h⟩ else 0

/-- The matrix `M_g` of multiplication by `g` on series modulo `z^(m+1)`: entry `(i, j)` is the
coefficient `g_{i-j}` for `j ≤ i` and zero otherwise. -/
noncomputable def mulMat (m : ℕ) (g : A⟦X⟧) : Matrix (Fin (m + 1)) (Fin (m + 1)) A :=
  Matrix.of fun i j => if (j : ℕ) ≤ i then coeff ((i : ℕ) - j) g else 0

@[simp]
theorem coeffVec_apply (g : A⟦X⟧) (i : Fin (m + 1)) : coeffVec m g i = coeff (i : ℕ) g := rfl

@[simp]
theorem coeff_ofVec_of_lt (v : Fin (m + 1) → A) {n : ℕ} (h : n < m + 1) :
    coeff n (ofVec m v) = v ⟨n, h⟩ := by
  simp only [ofVec, coeff_mk, h, ↓reduceDIte]

theorem coeff_ofVec_of_not_lt (v : Fin (m + 1) → A) {n : ℕ} (h : ¬ n < m + 1) :
    coeff n (ofVec m v) = 0 := by
  rw [ofVec, coeff_mk, dite_eq_right_iff]
  intro h'
  exact absurd h' h

@[simp]
theorem coeff_ofVec_fin (v : Fin (m + 1) → A) (i : Fin (m + 1)) :
    coeff (i : ℕ) (ofVec m v) = v i := by
  simp [coeff_ofVec_of_lt v i.2]

@[simp]
theorem coeffVec_ofVec (v : Fin (m + 1) → A) : coeffVec m (ofVec m v) = v := by
  ext i; simp

theorem ofVec_coeffVec (g : A⟦X⟧) {n : ℕ} (hn : n ≤ m) :
    coeff n (ofVec m (coeffVec m g)) = coeff n g := by
  rw [coeff_ofVec_of_lt _ (by omega)]
  rfl

theorem coeffVec_ext {f g : A⟦X⟧} (h : ∀ n ≤ m, coeff n f = coeff n g) :
    coeffVec m f = coeffVec m g := by
  ext i; exact h i (by omega)

@[simp]
theorem mulMat_apply (g : A⟦X⟧) (i j : Fin (m + 1)) :
    mulMat m g i j = if (j : ℕ) ≤ i then coeff ((i : ℕ) - j) g else 0 := rfl

/-- Only the coefficients of degree at most `m` enter `M_g`. -/
theorem mulMat_congr {f g : A⟦X⟧} (h : ∀ n ≤ m, coeff n f = coeff n g) :
    mulMat m f = mulMat m g := by
  ext i j
  simp only [mulMat_apply]
  split_ifs
  · exact h _ (by omega)
  · rfl

@[simp]
theorem mulMat_one : mulMat m (1 : A⟦X⟧) = 1 := by
  ext i j
  simp only [mulMat_apply, coeff_one, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have h1 : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    by_cases hle : (j : ℕ) ≤ i
    · simp [hle, hij, show (i : ℕ) - j ≠ 0 by omega]
    · simp [hle, hij]

theorem mulMat_add (f g : A⟦X⟧) : mulMat m (f + g) = mulMat m f + mulMat m g := by
  ext i j
  simp only [mulMat_apply, map_add, Matrix.add_apply]
  split_ifs <;> simp

theorem mulMat_neg (g : A⟦X⟧) : mulMat m (-g) = -mulMat m g := by
  ext i j
  simp only [mulMat_apply, map_neg, Matrix.neg_apply]
  split_ifs <;> simp

theorem mulMat_sub (f g : A⟦X⟧) : mulMat m (f - g) = mulMat m f - mulMat m g := by
  rw [sub_eq_add_neg, mulMat_add, mulMat_neg, sub_eq_add_neg]

/-- **`M_{fg} = M_f M_g`.** -/
theorem mulMat_mul (f g : A⟦X⟧) : mulMat m (f * g) = mulMat m f * mulMat m g := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [mulMat_apply]
  set F : ℕ → A := fun k =>
    (if k ≤ (i : ℕ) then coeff ((i : ℕ) - k) f else 0) *
      (if (j : ℕ) ≤ k then coeff (k - (j : ℕ)) g else 0) with hF
  have h1 : ∑ k : Fin (m + 1), (if (k : ℕ) ≤ (i : ℕ) then coeff ((i : ℕ) - k) f else 0) *
      (if (j : ℕ) ≤ k then coeff ((k : ℕ) - (j : ℕ)) g else 0) = ∑ k ∈ range (m + 1), F k :=
    Fin.sum_univ_eq_sum_range F (m + 1)
  rw [h1]
  by_cases hji : (j : ℕ) ≤ i
  · simp only [hji, ↓reduceIte, coeff_mul]
    have h2 : ∑ k ∈ Icc (j : ℕ) i, F k = ∑ k ∈ range (m + 1), F k := by
      apply Finset.sum_subset
      · intro k hk
        simp only [mem_Icc] at hk
        simp only [mem_range]
        have := i.2
        omega
      · intro k _ hk
        simp only [mem_Icc, not_and_or, not_le] at hk
        simp only [hF]
        rcases hk with hk | hk
        · simp [show ¬ (j : ℕ) ≤ k by omega]
        · simp [show ¬ k ≤ (i : ℕ) by omega]
    rw [← h2]
    refine (Finset.sum_nbij' (fun p : ℕ × ℕ => (j : ℕ) + p.2) (fun k => ((i : ℕ) - k, k - (j : ℕ)))
      ?_ ?_ ?_ ?_ ?_)
    · intro p hp
      simp only [mem_antidiagonal] at hp
      simp only [mem_Icc]; omega
    · intro k hk
      simp only [mem_Icc] at hk
      simp only [mem_antidiagonal]; omega
    · intro p hp
      simp only [mem_antidiagonal] at hp
      exact Prod.ext (by simp; omega) (by simp)
    · intro k hk
      simp only [mem_Icc] at hk
      simp; omega
    · intro p hp
      simp only [mem_antidiagonal] at hp
      simp only [hF]
      have e1 : (j : ℕ) + p.2 ≤ i := by omega
      have e2 : (j : ℕ) ≤ (j : ℕ) + p.2 := by omega
      have e3 : (i : ℕ) - ((j : ℕ) + p.2) = p.1 := by omega
      simp [e1, e2, e3]
  · simp only [hji, ↓reduceIte]
    refine (Finset.sum_eq_zero fun k _ => ?_).symm
    simp only [hF]
    by_cases h1 : k ≤ (i : ℕ)
    · simp [show ¬ (j : ℕ) ≤ k by omega]
    · simp [h1]

theorem mulMat_comm (f g : A⟦X⟧) : mulMat m f * mulMat m g = mulMat m g * mulMat m f := by
  rw [← mulMat_mul, ← mulMat_mul, mul_comm]

theorem mulMat_commute (f g : A⟦X⟧) : Commute (mulMat m f) (mulMat m g) := mulMat_comm f g

theorem mulMat_apply_zero (g : A⟦X⟧) (i : Fin (m + 1)) : mulMat m g i 0 = coeffVec m g i := by
  simp

/-- `M_g` applied to the coefficient vector of `f` is the coefficient vector of `g f`. -/
theorem mulMat_mulVec (g f : A⟦X⟧) : mulMat m g *ᵥ coeffVec m f = coeffVec m (g * f) := by
  ext i
  rw [← mulMat_apply_zero, mulMat_mul, Matrix.mul_apply]
  simp [Matrix.mulVec, dotProduct]

/-- `M_g` as a monoid homomorphism from the series ring. -/
noncomputable def mulMatHom (m : ℕ) : A⟦X⟧ →* Matrix (Fin (m + 1)) (Fin (m + 1)) A where
  toFun := mulMat m
  map_one' := mulMat_one
  map_mul' := mulMat_mul

/-- A series with unit constant term acts invertibly on series modulo `z^(m+1)`. -/
theorem isUnit_mulMat {g : A⟦X⟧} (hg : IsUnit (constantCoeff g)) : IsUnit (mulMat m g) :=
  ((PowerSeries.isUnit_iff_constantCoeff.mpr hg).map (mulMatHom m))

section Field

variable {K : Type*} [Field K]

/-- `M_{1/g} M_g = 1` for a series with nonzero constant term. -/
theorem mulMat_inv_mul {g : K⟦X⟧} (hg : constantCoeff g ≠ 0) :
    mulMat m g⁻¹ * mulMat m g = 1 := by
  rw [← mulMat_mul, PowerSeries.inv_mul_cancel g hg, mulMat_one]

/-- `M_g M_{1/g} = 1` for a series with nonzero constant term. -/
theorem mulMat_mul_inv {g : K⟦X⟧} (hg : constantCoeff g ≠ 0) :
    mulMat m g * mulMat m g⁻¹ = 1 := by
  rw [← mulMat_mul, PowerSeries.mul_inv_cancel g hg, mulMat_one]

end Field

end SkewRestorationClock.Operators
