/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonThickening.Profile
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Erosion by an odd letter

Formalizes `eq:erosion` in `shields-2026-skew-ribbon-thickening.tex` in
its split-alphabet form: adjoin a single odd letter and take the coefficient
of degree equal to the row count. The full Jacobi–Trudi board retains units
and zeros. Sorry-free.
-/

namespace SkewRibbonThickening

open SkewGluing
open scoped BigOperators

/-- Adjoin one odd letter `z`: the complete series is multiplied by `1 + zt`. -/
noncomputable def adjoinOddLetter : Lambda →ₐ[ℚ] Polynomial Lambda :=
  MvPolynomial.aeval fun k : ℕ+ =>
    Polynomial.C (hh k) + Polynomial.C (hh ((k : ℤ) - 1)) * Polynomial.X

private theorem adjoinOddLetter_hh (k : ℤ) :
    adjoinOddLetter (hh k) = Polynomial.C (hh k) + Polynomial.C (hh (k - 1)) * Polynomial.X := by
  rcases lt_trichotomy k 0 with h | rfl | h
  · rw [hh_of_neg h, hh_of_neg (by omega : k - 1 < 0)]
    simp
  · rw [hh_zero, hh_of_neg (by omega : (0 : ℤ) - 1 < 0)]
    simp
  · let j : ℕ+ := ⟨k.toNat, by omega⟩
    have hj : (j : ℤ) = k := by dsimp [j]; omega
    rw [← hj]
    conv_lhs => rw [hh_pnat]
    exact MvPolynomial.aeval_X _ _

private theorem adjoinOddLetter_hh_degree (k : ℤ) :
    (adjoinOddLetter (hh k)).natDegree ≤ 1 := by
  rw [adjoinOddLetter_hh]
  apply Polynomial.natDegree_add_le_of_degree_le
  · simp
  · exact Polynomial.natDegree_mul_le.trans (by simp)

private theorem adjoinOddLetter_hh_coeff (k : ℤ) :
    (adjoinOddLetter (hh k)).coeff 1 = hh (k - 1) := by
  rw [adjoinOddLetter_hh, Polynomial.coeff_add, Polynomial.coeff_C_mul_X]
  simp

/-- The elementary skewing operation in the split alphabet, at degree `q`. -/
noncomputable def elementarySkew (q : ℕ) (s : Lambda) : Lambda := (adjoinOddLetter s).coeff q

private theorem elementarySkew_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → ι → ℤ) :
    elementarySkew (Fintype.card ι) (Matrix.of fun i j => hh (e i j)).det =
      (Matrix.of fun i j => hh (e i j - 1)).det := by
  classical
  unfold elementarySkew
  rw [Matrix.det_apply', Matrix.det_apply', map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.of_apply, map_mul, map_intCast, Polynomial.coeff_intCast_mul]
  congr 1
  rw [map_prod]
  have h := Polynomial.coeff_prod_of_natDegree_le (s := Finset.univ)
    (fun i : ι => adjoinOddLetter (hh (e (σ i) i))) 1
    (fun i _ => adjoinOddLetter_hh_degree _)
  simpa only [Finset.card_univ, mul_one, adjoinOddLetter_hh_coeff] using h

variable {n : ℕ}

/-- The top possible odd-letter coefficient erases exactly one cell from every row. -/
theorem elementarySkew_thickening_succ (P : Profile n) (w : ℕ) :
    elementarySkew (n + 1) (thickening (w + 1) P).schur = (thickening w P).schur := by
  simp only [Profile.schur]
  have h := elementarySkew_det (fun i j => (thickening (w + 1) P).xi i -
    (thickening (w + 1) P).zeta j)
  rw [Fintype.card_fin] at h
  rw [h]
  congr 1
  ext i j
  simp only [Matrix.of_apply, (thickening_beta _ _).1, (thickening_beta _ _).2, Nat.cast_add,
    Nat.cast_one]
  ring_nf

/-- Iterated elementary skewing returns the actual profile at every earlier width. -/
theorem elementarySkew_iterate_thickening (P : Profile n) {v w : ℕ} (hvw : v ≤ w) :
    (elementarySkew (n + 1))^[w - v] (thickening w P).schur = (thickening v P).schur := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hvw
  rw [Nat.add_sub_cancel_left]
  clear hvw
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply, ← Nat.add_assoc, elementarySkew_thickening_succ]
    exact ih

end SkewRibbonThickening
