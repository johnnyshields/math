/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsPole.lean (private-count and pole-threshold route for the ribbon private words)
import Mathlib.RingTheory.LaurentSeries
import SkewRestorationClock.Operators.Projection

/-!
# Regular matrices at a pole

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:neighbors`): the bookkeeping of "all end matrices are regular at `χ = 0`".

For a field map `ι : K → LaurentSeries F` (the expansion at the pole coordinate `T`), an element is
regular if its image is a power series in `T`; `pv ι A` is the matrix of pole values, the constant
coefficients of the images.  On regular matrices `pv` is multiplicative and additive
(`pv_mul`, `pv_add`), and a regular product is regular (`RegMat.mul`).  The `T⁻¹` coefficient of
`T⁻¹ x` is the pole value of a regular `x` (`coeff_neg_one_t_mul`), and a regular element has no
`T⁻¹` coefficient (`IsReg.coeff_neg_one`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open HahnSeries Matrix

set_option linter.unusedSectionVars false

section Scalar

variable {F : Type*} [Field F]

/-- A Laurent series without negative powers. -/
def IsReg (x : LaurentSeries F) : Prop := ∃ r : PowerSeries F, x = ofPowerSeries ℤ F r

theorem isReg_ofPowerSeries (r : PowerSeries F) : IsReg (ofPowerSeries ℤ F r : LaurentSeries F) :=
  ⟨r, rfl⟩

theorem IsReg.zero : IsReg (0 : LaurentSeries F) := ⟨0, by simp⟩

theorem IsReg.one : IsReg (1 : LaurentSeries F) := ⟨1, by simp⟩

theorem IsReg.add {x y : LaurentSeries F} (hx : IsReg x) (hy : IsReg y) : IsReg (x + y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a + b, by simp⟩

theorem IsReg.neg {x : LaurentSeries F} (hx : IsReg x) : IsReg (-x) := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨-a, by simp⟩

theorem IsReg.sub {x y : LaurentSeries F} (hx : IsReg x) (hy : IsReg y) : IsReg (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem IsReg.mul {x y : LaurentSeries F} (hx : IsReg x) (hy : IsReg y) : IsReg (x * y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a * b, by simp⟩

theorem isReg_sum {α : Type*} (s : Finset α) (f : α → LaurentSeries F)
    (h : ∀ i ∈ s, IsReg (f i)) : IsReg (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsReg.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem coeff_ofPowerSeries_zero (r : PowerSeries F) :
    (ofPowerSeries ℤ F r : LaurentSeries F).coeff 0 = PowerSeries.constantCoeff r := by
  simpa using HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) r 0

/-- The constant coefficient is multiplicative on regular elements. -/
theorem coeff_zero_mul_of_isReg {x y : LaurentSeries F} (hx : IsReg x) (hy : IsReg y) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  rw [← map_mul, coeff_ofPowerSeries_zero, coeff_ofPowerSeries_zero, coeff_ofPowerSeries_zero,
    map_mul]

/-- A regular element has no `T⁻¹` term. -/
theorem IsReg.coeff_neg_one {x : LaurentSeries F} (hx : IsReg x) : x.coeff (-1) = 0 := by
  obtain ⟨a, rfl⟩ := hx
  rw [HahnSeries.ofPowerSeries_apply]
  refine HahnSeries.embDomain_of_notMem_range ?_
  rintro ⟨m, hm⟩
  have : (0 : ℤ) ≤ -1 := by rw [← hm]; exact Int.natCast_nonneg m
  omega

/-- `T⁻¹ x` has `T⁻¹` coefficient the constant coefficient of a regular `x`. -/
theorem coeff_neg_one_t_mul (x : LaurentSeries F) :
    (single (-1 : ℤ) (1 : F) * x).coeff (-1) = x.coeff 0 := by
  have h := HahnSeries.coeff_single_mul_add (r := (1 : F)) (b := (-1 : ℤ)) (x := x) (a := 0)
  rw [zero_add] at h
  rw [h, one_mul]

end Scalar

section Matrices

variable {F : Type*} [Field F] {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
  (ι : K →+* LaurentSeries F)

/-- Every entry of `A` is regular at the pole. -/
def RegMat (A : Matrix n n K) : Prop := ∀ i j, IsReg (ι (A i j))

/-- The matrix of pole values. -/
def pv (A : Matrix n n K) : Matrix n n F := Matrix.of fun i j => (ι (A i j)).coeff 0

variable {ι}

theorem RegMat.add {A B : Matrix n n K} (hA : RegMat ι A) (hB : RegMat ι B) : RegMat ι (A + B) :=
  fun i j => by simpa using (hA i j).add (hB i j)

theorem RegMat.sub {A B : Matrix n n K} (hA : RegMat ι A) (hB : RegMat ι B) : RegMat ι (A - B) :=
  fun i j => by simpa using (hA i j).sub (hB i j)

theorem RegMat.one : RegMat ι (1 : Matrix n n K) := fun i j => by
  by_cases h : i = j
  · subst h; simpa using (IsReg.one : IsReg (1 : LaurentSeries F))
  · simpa [Matrix.one_apply_ne h] using (IsReg.zero : IsReg (0 : LaurentSeries F))

theorem RegMat.mul {A B : Matrix n n K} (hA : RegMat ι A) (hB : RegMat ι B) : RegMat ι (A * B) :=
  fun i j => by
    simp only [Matrix.mul_apply, map_sum, map_mul]
    exact isReg_sum _ _ fun k _ => (hA i k).mul (hB k j)

theorem pv_add {A B : Matrix n n K} : pv ι (A + B) = pv ι A + pv ι B := by
  ext i j; simp [pv, HahnSeries.coeff_add]

theorem pv_sub {A B : Matrix n n K} : pv ι (A - B) = pv ι A - pv ι B := by
  ext i j; simp [pv, HahnSeries.coeff_sub]

theorem pv_one : pv ι (1 : Matrix n n K) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [pv]
  · simp [pv, Matrix.one_apply_ne h]

theorem pv_mul {A B : Matrix n n K} (hA : RegMat ι A) (hB : RegMat ι B) :
    pv ι (A * B) = pv ι A * pv ι B := by
  ext i j
  simp only [pv, Matrix.mul_apply, Matrix.of_apply, map_sum, map_mul, HahnSeries.coeff_sum]
  exact Finset.sum_congr rfl fun k _ => coeff_zero_mul_of_isReg (hA i k) (hB k j)

end Matrices

end SkewRestorationClock.Operators
