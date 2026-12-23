/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# Truncated power series and lower-triangular matrices

Algebraic substrate for `shields-2026-skew-ribbon-tensor.tex`, sections `sec:responses`,
`sec:pinned`, `sec:local` and `app:first-column`.

Over any commutative ring `A`, a truncated series modulo `t^m` is represented by its coefficient
vector `Trunc m A := Fin m → A`.  Multiplication `tMul` is Cauchy convolution below `m`, embedded
faithfully into `Matrix (Fin m) (Fin m) A` by the lower-triangular Toeplitz map `mulMat`.
Unit-constant series invert explicitly via `tInv`, and lower-triangular matrices with unit diagonal
invert explicitly via `invLowerTri` (specialized to `invUnitri` for lower-unitriangular matrices).
The leading-diagonal preservation lemmas (`vanishesBelow_mul_left_lower`,
`vanishesBelow_mul_right_lower`, `mul_self_eq_zero_of_vanishesBelow`) and the diagonal-Toeplitz
commutator identity (`diag_comm_mulMat`) support `lem:mask`, `prop:diagonal`, `lem:rank-windows`
and `thm:local`.  Sorry-free.
-/

open scoped Matrix

namespace SkewRibbonTensor

open Finset Matrix

/-- Truncated power series `A[t]/(t^m)`, represented by its coefficients `0 ≤ i < m`. -/
abbrev Trunc (m : ℕ) (A : Type*) := Fin m → A

section TruncAlgebra

variable {m : ℕ} {A : Type*} [CommRing A]

/-- The unit truncated series `1`. -/
def tOne : Trunc m A := fun i => if i.val = 0 then 1 else 0

/-- Cauchy convolution of truncated series modulo `t^m`. -/
def tMul (f g : Trunc m A) : Trunc m A := fun i =>
  ∑ j : Fin m, if h : j.val ≤ i.val then f ⟨i.val - j.val, by omega⟩ * g j else 0

/-- Lower-triangular Toeplitz multiplication matrix `M_f` of a truncated series `f`. -/
def mulMat (f : Trunc m A) : Matrix (Fin m) (Fin m) A :=
  Matrix.of fun i j => if h : j.val ≤ i.val then f ⟨i.val - j.val, by omega⟩ else 0

/-- Matrix commutator `[M, N] = M N - N M`. -/
def comm (M N : Matrix (Fin m) (Fin m) A) : Matrix (Fin m) (Fin m) A := M * N - N * M

@[simp]
theorem mulMat_apply (f : Trunc m A) (i j : Fin m) :
    mulMat f i j = if h : j.val ≤ i.val then f ⟨i.val - j.val, by omega⟩ else 0 := rfl

theorem mulMat_apply_of_le (f : Trunc m A) {i j : Fin m} (h : j.val ≤ i.val) :
    mulMat f i j = f ⟨i.val - j.val, by omega⟩ := dite_eq_left h

theorem mulMat_apply_of_lt (f : Trunc m A) {i j : Fin m} (h : i.val < j.val) :
    mulMat f i j = 0 := dite_eq_right (by omega)

theorem mulMat_diag (f : Trunc m A) (i : Fin m) (hm : 0 < m) :
    mulMat f i i = f ⟨0, hm⟩ := by
  rw [mulMat_apply_of_le f le_rfl]
  simp

theorem mulMat_mulVec (f g : Trunc m A) : mulMat f *ᵥ g = tMul f g := by
  ext i
  simp only [Matrix.mulVec, dotProduct, mulMat_apply, tMul]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem mulMat_zero : mulMat (0 : Trunc m A) = 0 := by
  ext i j
  simp [mulMat_apply]

theorem mulMat_one : mulMat (tOne : Trunc m A) = 1 := by
  ext i j
  simp only [mulMat_apply, tOne, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rw [ite_eq_right hij]
    by_cases hle : j.val ≤ i.val
    · rw [dite_eq_left hle]
      simp [show i.val - j.val ≠ 0 by omega]
    · exact dite_eq_right hle

theorem mulMat_add (f g : Trunc m A) : mulMat (f + g) = mulMat f + mulMat g := by
  ext i j
  simp only [mulMat_apply, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> simp

theorem mulMat_sub (f g : Trunc m A) : mulMat (f - g) = mulMat f - mulMat g := by
  ext i j
  simp only [mulMat_apply, Matrix.sub_apply, Pi.sub_apply]
  split_ifs <;> simp

theorem mulMat_neg (f : Trunc m A) : mulMat (-f) = -mulMat f := by
  ext i j
  simp only [mulMat_apply, Matrix.neg_apply, Pi.neg_apply]
  split_ifs <;> simp

theorem mulMat_smul (c : A) (f : Trunc m A) : mulMat (c • f) = c • mulMat f := by
  ext i j
  simp only [mulMat_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem mulMat_mul (f g : Trunc m A) : mulMat f * mulMat g = mulMat (tMul f g) := by
  ext i j
  simp only [Matrix.mul_apply, mulMat_apply, tMul]
  by_cases hji : j.val ≤ i.val
  · rw [dite_eq_left hji]
    trans ∑ k ∈ (Finset.Icc j.val i.val).attach,
        f ⟨i.val - k.1, by have := i.isLt; omega⟩ *
        g ⟨k.1 - j.val, by have := (Finset.mem_Icc.mp k.2).2; have := i.isLt; omega⟩
    · have hflt : ∑ k : Fin m,
            (if h : k.val ≤ i.val then f ⟨i.val - k.val, by omega⟩ else 0) *
            (if h : j.val ≤ k.val then g ⟨k.val - j.val, by omega⟩ else 0) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin m => j.val ≤ k.val ∧ k.val ≤ i.val),
            f ⟨i.val - k.val, by omega⟩ * g ⟨k.val - j.val, by omega⟩ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases h1 : k.val ≤ i.val <;> by_cases h2 : j.val ≤ k.val <;> simp [h1, h2]
      rw [hflt]
      refine Finset.sum_bij (fun k hk =>
        ⟨k.val, Finset.mem_Icc.mpr (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_attach _ _
      · intro k₁ _ k₂ _ h; exact Fin.ext (congrArg Subtype.val h)
      · intro k _
        have h' := Finset.mem_Icc.mp k.2
        refine ⟨⟨k.1, by omega⟩, ?_, Subtype.ext rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact h'
      · intro _ _; rfl
    · symm
      have hflt : ∑ a : Fin m,
            (if h : a.val ≤ i.val - j.val then
              f ⟨i.val - j.val - a.val, by omega⟩ * g a
            else 0) =
          ∑ a ∈ Finset.univ.filter (fun a : Fin m => a.val ≤ i.val - j.val),
            f ⟨i.val - j.val - a.val, by omega⟩ * g a := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : a.val ≤ i.val - j.val <;> simp [ha]
      rw [hflt]
      refine Finset.sum_bij (fun a ha =>
        ⟨j.val + a.val, Finset.mem_Icc.mpr ⟨by omega, by
          have := (Finset.mem_filter.mp ha).2; omega⟩⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_attach _ _
      · intro a₁ _ a₂ _ h
        have h' := congrArg Subtype.val h
        simp only at h'
        exact Fin.ext (by omega)
      · intro k _
        have h' := Finset.mem_Icc.mp k.2
        refine ⟨⟨k.1 - j.val, by omega⟩, ?_, Subtype.ext (by dsimp only; omega)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        have h1 : i.val - (j.val + a.val) = i.val - j.val - a.val := by omega
        have h2 : j.val + a.val - j.val = a.val := by omega
        congr 1
        · exact congrArg f (Fin.ext h1.symm)
        · exact congrArg g (Fin.ext h2.symm)
  · rw [dite_eq_right hji]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : k.val ≤ i.val
    · have h2 : ¬ j.val ≤ k.val := by omega
      simp [h1, h2]
    · simp [h1]

theorem tMul_comm (f g : Trunc m A) : tMul f g = tMul g f := by
  ext i
  simp only [tMul]
  have hL : ∑ j : Fin m,
        (if h : j.val ≤ i.val then f ⟨i.val - j.val, by omega⟩ * g j else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val ≤ i.val),
        f ⟨i.val - j.val, by omega⟩ * g j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : j.val ≤ i.val <;> simp [h]
  have hR : ∑ j : Fin m,
        (if h : j.val ≤ i.val then g ⟨i.val - j.val, by omega⟩ * f j else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val ≤ i.val),
        g ⟨i.val - j.val, by omega⟩ * f j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : j.val ≤ i.val <;> simp [h]
  rw [hL, hR]
  refine Finset.sum_bij (fun j hj =>
      (⟨i.val - j.val, by have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin m))
    ?_ ?_ ?_ ?_
  · intro j hj
    have := (Finset.mem_filter.mp hj).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro j₁ h₁ j₂ h₂ heq
    have := (Finset.mem_filter.mp h₁).2
    have := (Finset.mem_filter.mp h₂).2
    have hval := congrArg Fin.val heq
    simp only at hval
    exact Fin.ext (by omega)
  · intro j hj
    have := (Finset.mem_filter.mp hj).2
    refine ⟨⟨i.val - j.val, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro j hj
    have := (Finset.mem_filter.mp hj).2
    rw [mul_comm]
    congr 1
    exact congrArg g (Fin.ext (by simp; omega))

theorem mulMat_comm (f g : Trunc m A) : mulMat f * mulMat g = mulMat g * mulMat f := by
  rw [mulMat_mul, mulMat_mul, tMul_comm]

theorem tMul_assoc (f g h : Trunc m A) : tMul (tMul f g) h = tMul f (tMul g h) := by
  calc tMul (tMul f g) h = mulMat (tMul f g) *ᵥ h := (mulMat_mulVec _ _).symm
    _ = (mulMat f * mulMat g) *ᵥ h := by rw [mulMat_mul]
    _ = mulMat f *ᵥ (mulMat g *ᵥ h) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = tMul f (tMul g h) := by rw [mulMat_mulVec, mulMat_mulVec]

theorem one_tMul (f : Trunc m A) : tMul tOne f = f := by
  rw [← mulMat_mulVec, mulMat_one, Matrix.one_mulVec]

theorem tMul_one (f : Trunc m A) : tMul f tOne = f := by
  rw [tMul_comm, one_tMul]

theorem tMul_add (f g h : Trunc m A) : tMul f (g + h) = tMul f g + tMul f h := by
  rw [← mulMat_mulVec, ← mulMat_mulVec, ← mulMat_mulVec, Matrix.mulVec_add]

theorem add_tMul (f g h : Trunc m A) : tMul (f + g) h = tMul f h + tMul g h := by
  rw [tMul_comm, tMul_add, tMul_comm h f, tMul_comm h g]

theorem tMul_sub (f g h : Trunc m A) : tMul f (g - h) = tMul f g - tMul f h := by
  rw [← mulMat_mulVec, ← mulMat_mulVec, ← mulMat_mulVec, Matrix.mulVec_sub]

theorem sub_tMul (f g h : Trunc m A) : tMul (f - g) h = tMul f h - tMul g h := by
  rw [tMul_comm, tMul_sub, tMul_comm h f, tMul_comm h g]

theorem mulMat_injective (hm : 0 < m) : Function.Injective (mulMat (m := m) (A := A)) := by
  intro f g h
  ext i
  have h1 := congrFun (congrFun h i) ⟨0, hm⟩
  simpa [mulMat_apply] using h1

theorem tMul_zero_apply (hm : 0 < m) (f g : Trunc m A) :
    tMul f g ⟨0, hm⟩ = f ⟨0, hm⟩ * g ⟨0, hm⟩ := by
  simp only [tMul]
  rw [Finset.sum_eq_single ⟨0, hm⟩]
  · simp
  · intro j _ hj
    have hpos : ¬ j.val ≤ 0 := fun h => hj (Fin.ext (by simp; omega))
    simp [hpos]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Explicit inversion of truncated series with unit constant term -/

/-- Recursive coefficient helper for the inverse of a truncated series `f` with `inv0 * f 0 = 1`. -/
def tInvAux (f : Trunc m A) (inv0 : A) (k : ℕ) (hk : k < m) : A :=
  match k with
  | 0 => inv0
  | k + 1 =>
    -inv0 * ∑ j ∈ (Finset.range (k + 1)).attach,
      f ⟨k + 1 - j.1, by have := Finset.mem_range.mp j.2; omega⟩ *
      tInvAux f inv0 j.1 (by have := Finset.mem_range.mp j.2; omega)
termination_by k
decreasing_by
  have := Finset.mem_range.mp j.2
  omega

/-- The inverse of a truncated series `f` given an inverse `inv0` of `f 0`. -/
def tInv (f : Trunc m A) (inv0 : A) : Trunc m A := fun i => tInvAux f inv0 i.val i.isLt

theorem tInv_zero (hm : 0 < m) (f : Trunc m A) (inv0 : A) :
    tInv f inv0 ⟨0, hm⟩ = inv0 := by
  simp [tInv, tInvAux]

theorem tMul_tInv (f : Trunc m A) (inv0 : A)
    (hinv : ∀ hm : 0 < m, inv0 * f ⟨0, hm⟩ = 1) :
    tMul f (tInv f inv0) = tOne := by
  ext ⟨k, hk⟩
  have hm : 0 < m := by omega
  cases k with
  | zero =>
    rw [tMul_zero_apply hm, tInv_zero, mul_comm, hinv hm]
    simp [tOne]
  | succ k =>
    simp only [tOne, Nat.add_one_ne_zero, ite_false, tMul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k + 1, hk⟩ : Fin m))]
    simp only [le_rfl, dite_true, Nat.sub_self]
    have hrest : ∑ j ∈ Finset.univ.erase (⟨k + 1, hk⟩ : Fin m),
          (if h : j.val ≤ k + 1 then f ⟨k + 1 - j.val, by omega⟩ * tInv f inv0 j else 0) =
        ∑ j ∈ (Finset.range (k + 1)).attach,
          f ⟨k + 1 - j.1, by have := Finset.mem_range.mp j.2; omega⟩ *
          tInvAux f inv0 j.1 (by have := Finset.mem_range.mp j.2; omega) := by
      have h1 : ∑ j ∈ Finset.univ.erase (⟨k + 1, hk⟩ : Fin m),
            (if h : j.val ≤ k + 1 then f ⟨k + 1 - j.val, by omega⟩ * tInv f inv0 j else 0) =
          ∑ j ∈ (Finset.univ.filter fun j : Fin m => j.val < k + 1),
            f ⟨k + 1 - j.val, by omega⟩ * tInv f inv0 j := by
        rw [Finset.sum_filter]
        symm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k + 1, hk⟩ : Fin m))]
        simp only [lt_irrefl, ite_false, zero_add]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j ≠ ⟨k + 1, hk⟩ := (Finset.mem_erase.mp hj).1
        have hne' : j.val ≠ k + 1 := fun h => hne (Fin.ext h)
        by_cases hlt : j.val < k + 1
        · rw [ite_eq_left hlt, dite_eq_left (by omega)]
        · rw [ite_eq_right hlt, dite_eq_right (by omega)]
      rw [h1]
      symm
      refine Finset.sum_bij (fun j _ =>
          (⟨j.1, by have := Finset.mem_range.mp j.2; omega⟩ : Fin m))
        ?_ ?_ ?_ ?_
      · intro j _
        have hlt := Finset.mem_range.mp j.2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hlt
      · intro j₁ _ j₂ _ h
        exact Subtype.ext (congrArg Fin.val h)
      · intro j hj
        have hlt := (Finset.mem_filter.mp hj).2
        exact ⟨⟨j.val, Finset.mem_range.mpr hlt⟩, Finset.mem_attach _ _, Fin.ext rfl⟩
      · intro j _
        rfl
    rw [hrest]
    have hinv_step : tInv f inv0 ⟨k + 1, hk⟩ =
        -inv0 * ∑ j ∈ (Finset.range (k + 1)).attach,
          f ⟨k + 1 - j.1, by have := Finset.mem_range.mp j.2; omega⟩ *
          tInvAux f inv0 j.1 (by have := Finset.mem_range.mp j.2; omega) := by
      simp [tInv, tInvAux]
    rw [hinv_step]
    have h0 := hinv hm
    set S := ∑ j ∈ (Finset.range (k + 1)).attach,
      f ⟨k + 1 - j.1, by have := Finset.mem_range.mp j.2; omega⟩ *
      tInvAux f inv0 j.1 (by have := Finset.mem_range.mp j.2; omega)
    calc f ⟨0, hm⟩ * (-inv0 * S) + S
        = -(inv0 * f ⟨0, hm⟩) * S + S := by ring
      _ = -(1 : A) * S + S := by rw [h0]
      _ = 0 := by ring

theorem tInv_tMul (f : Trunc m A) (inv0 : A)
    (hinv : ∀ hm : 0 < m, inv0 * f ⟨0, hm⟩ = 1) :
    tMul (tInv f inv0) f = tOne := by
  rw [tMul_comm, tMul_tInv f inv0 hinv]

theorem mulMat_mul_tInv (f : Trunc m A) (inv0 : A)
    (hinv : ∀ hm : 0 < m, inv0 * f ⟨0, hm⟩ = 1) :
    mulMat f * mulMat (tInv f inv0) = 1 := by
  rw [mulMat_mul, tMul_tInv f inv0 hinv, mulMat_one]

theorem mulMat_tInv_mul (f : Trunc m A) (inv0 : A)
    (hinv : ∀ hm : 0 < m, inv0 * f ⟨0, hm⟩ = 1) :
    mulMat (tInv f inv0) * mulMat f = 1 := by
  rw [mulMat_mul, tInv_tMul f inv0 hinv, mulMat_one]

theorem tInv_unique (f g : Trunc m A) (inv0 : A)
    (hinv : ∀ hm : 0 < m, inv0 * f ⟨0, hm⟩ = 1)
    (hg : tMul f g = tOne) : g = tInv f inv0 := by
  calc g = tMul tOne g := (one_tMul g).symm
    _ = tMul (tMul (tInv f inv0) f) g := by rw [tInv_tMul f inv0 hinv]
    _ = tMul (tInv f inv0) (tMul f g) := tMul_assoc _ _ _
    _ = tMul (tInv f inv0) tOne := by rw [hg]
    _ = tInv f inv0 := tMul_one _

/-! ### Lower-triangular matrices and explicit inversion -/

/-- A matrix is lower triangular: entries strictly above the diagonal vanish. -/
def IsLowerTri (M : Matrix (Fin m) (Fin m) A) : Prop :=
  ∀ i j : Fin m, i.val < j.val → M i j = 0

/-- A matrix is lower unitriangular: lower triangular with diagonal entries equal to `1`. -/
def IsUnitri (M : Matrix (Fin m) (Fin m) A) : Prop :=
  IsLowerTri M ∧ ∀ i : Fin m, M i i = 1

theorem isLowerTri_mulMat (f : Trunc m A) : IsLowerTri (mulMat f) :=
  fun _ _ h => mulMat_apply_of_lt f h

theorem isUnitri_mulMat (f : Trunc m A) (h0 : ∀ hm : 0 < m, f ⟨0, hm⟩ = 1) :
    IsUnitri (mulMat f) :=
  ⟨isLowerTri_mulMat f, fun i => by
    have hm : 0 < m := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 i)
    rw [mulMat_diag f i hm, h0 hm]⟩

theorem isLowerTri_diagonal (d : Fin m → A) : IsLowerTri (Matrix.diagonal d) := by
  intro i j h
  rw [Matrix.diagonal_apply_ne _ (fun heq => by subst heq; omega)]

theorem isLowerTri_one : IsLowerTri (1 : Matrix (Fin m) (Fin m) A) := by
  intro i j h
  rw [Matrix.one_apply_ne (fun heq => by subst heq; omega)]

theorem isLowerTri_add {M N : Matrix (Fin m) (Fin m) A} (hM : IsLowerTri M) (hN : IsLowerTri N) :
    IsLowerTri (M + N) := fun i j h => by simp [hM i j h, hN i j h]

theorem isLowerTri_sub {M N : Matrix (Fin m) (Fin m) A} (hM : IsLowerTri M) (hN : IsLowerTri N) :
    IsLowerTri (M - N) := fun i j h => by simp [hM i j h, hN i j h]

theorem isLowerTri_mul {M N : Matrix (Fin m) (Fin m) A} (hM : IsLowerTri M) (hN : IsLowerTri N) :
    IsLowerTri (M * N) := by
  intro i j h
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hik : i.val < k.val
  · rw [hM i k hik, zero_mul]
  · rw [hN k j (by omega), mul_zero]

theorem mul_diag_of_isLowerTri {M N : Matrix (Fin m) (Fin m) A}
    (hM : IsLowerTri M) (hN : IsLowerTri N) (i : Fin m) :
    (M * N) i i = M i i * N i i := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single i ?_ (fun h => absurd (Finset.mem_univ _) h)
  intro k _ hki
  by_cases hik : i.val < k.val
  · rw [hM i k hik, zero_mul]
  · have hki' : k.val < i.val := by
      have : k.val ≠ i.val := fun h => hki (Fin.ext h)
      omega
    rw [hN k i hki', mul_zero]

/-- Recursive helper for the inverse of a lower-triangular matrix `M` with diagonal inverses `dinv`.
The parameter `d` is `i - j`. -/
def invLowerTriAux (M : Matrix (Fin m) (Fin m) A) (dinv : Fin m → A)
    (d : ℕ) (i j : Fin m) (hij : i.val = j.val + d) : A :=
  match d with
  | 0 => dinv i
  | d + 1 =>
    -dinv i * ∑ k ∈ (Finset.range (d + 1)).attach,
      M i ⟨j.val + k.1, by have := Finset.mem_range.mp k.2; omega⟩ *
      invLowerTriAux M dinv k.1 ⟨j.val + k.1, by have := Finset.mem_range.mp k.2; omega⟩ j rfl
termination_by d
decreasing_by
  have := Finset.mem_range.mp k.2
  omega

/-- Explicit inverse of a lower-triangular matrix `M` given diagonal inverses `dinv`. -/
def invLowerTri (M : Matrix (Fin m) (Fin m) A) (dinv : Fin m → A) : Matrix (Fin m) (Fin m) A :=
  Matrix.of fun i j =>
    if h : j.val ≤ i.val then invLowerTriAux M dinv (i.val - j.val) i j (by omega) else 0

/-- Explicit inverse of a lower-unitriangular matrix `M`. -/
def invUnitri (M : Matrix (Fin m) (Fin m) A) : Matrix (Fin m) (Fin m) A :=
  invLowerTri M (fun _ => 1)

theorem isLowerTri_invLowerTri (M : Matrix (Fin m) (Fin m) A) (dinv : Fin m → A) :
    IsLowerTri (invLowerTri M dinv) := by
  intro i j h
  simp only [invLowerTri, Matrix.of_apply]
  exact dite_eq_right (by omega)

theorem invLowerTri_diag (M : Matrix (Fin m) (Fin m) A) (dinv : Fin m → A) (i : Fin m) :
    invLowerTri M dinv i i = dinv i := by
  simp only [invLowerTri, Matrix.of_apply, le_rfl, dite_true, Nat.sub_self]
  rw [invLowerTriAux]

theorem isUnitri_invUnitri (M : Matrix (Fin m) (Fin m) A) : IsUnitri (invUnitri M) :=
  ⟨isLowerTri_invLowerTri M _, fun i => invLowerTri_diag M _ i⟩

theorem mul_invLowerTri {M : Matrix (Fin m) (Fin m) A} {dinv : Fin m → A}
    (hM : IsLowerTri M) (hd : ∀ i, dinv i * M i i = 1) :
    M * invLowerTri M dinv = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hji : j.val ≤ i.val
  · by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      have hdiag := mul_diag_of_isLowerTri hM (isLowerTri_invLowerTri M dinv) i
      rw [Matrix.mul_apply] at hdiag
      rw [hdiag, invLowerTri_diag, mul_comm, hd i]
    · rw [ite_eq_right hij]
      have hpos : 0 < i.val - j.val := by
        have : i.val ≠ j.val := fun h => hij (Fin.ext h)
        omega
      obtain ⟨d, hd_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hrest : ∑ k ∈ Finset.univ.erase i, M i k * invLowerTri M dinv k j =
          ∑ k ∈ (Finset.range (d + 1)).attach,
            M i ⟨j.val + k.1, by have := Finset.mem_range.mp k.2; omega⟩ *
            invLowerTriAux M dinv k.1
              ⟨j.val + k.1, by have := Finset.mem_range.mp k.2; omega⟩ j rfl := by
        have hflt : ∑ k ∈ Finset.univ.erase i, M i k * invLowerTri M dinv k j =
            ∑ k ∈ Finset.univ.filter (fun k : Fin m => j.val ≤ k.val ∧ k.val < i.val),
              M i k * invLowerTri M dinv k j := by
          symm
          refine Finset.sum_subset ?_ ?_
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ k⟩
            intro hki; subst hki; omega
          · intro k hk hnot
            have hne := (Finset.mem_erase.mp hk).1
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hnot
            by_cases hjk : j.val ≤ k.val
            · have hik : i.val < k.val := by
                have := hnot hjk
                have : k.val ≠ i.val := fun h => hne (Fin.ext h)
                omega
              rw [hM i k hik, zero_mul]
            · rw [isLowerTri_invLowerTri M dinv k j (by omega), mul_zero]
        rw [hflt]
        symm
        refine Finset.sum_bij (fun k _ =>
          (⟨j.val + k.1, by have := Finset.mem_range.mp k.2; omega⟩ : Fin m))
          ?_ ?_ ?_ ?_
        · intro k _
          have hlt := Finset.mem_range.mp k.2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · intro k₁ _ k₂ _ h
          have hval := congrArg Fin.val h
          simp only at hval
          exact Subtype.ext (by omega)
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          refine ⟨⟨k.val - j.val, Finset.mem_range.mpr (by omega)⟩,
            Finset.mem_attach _ _, Fin.ext (by dsimp only; omega)⟩
        · intro k _
          have hlt := Finset.mem_range.mp k.2
          simp only [invLowerTri, Matrix.of_apply, show j.val ≤ j.val + k.1 by omega, dite_true]
          have hsub : j.val + k.1 - j.val = k.1 := by omega
          have haux : ∀ (a b : ℕ) (h1 : a = b) (ha : j.val + k.1 = j.val + a)
              (hb : j.val + k.1 = j.val + b),
              invLowerTriAux M dinv a ⟨j.val + k.1, by omega⟩ j ha =
              invLowerTriAux M dinv b ⟨j.val + k.1, by omega⟩ j hb := by
            intro a b h1; subst h1; intro _ _; rfl
          rw [haux _ k.1 hsub _ rfl]
      rw [hrest]
      have hinv_ij : invLowerTri M dinv i j =
          -dinv i * ∑ k ∈ (Finset.range (d + 1)).attach,
            M i ⟨j.val + k.1, by have := Finset.mem_range.mp k.2; omega⟩ *
            invLowerTriAux M dinv k.1
              ⟨j.val + k.1, by have := Finset.mem_range.mp k.2; omega⟩ j rfl := by
        simp only [invLowerTri, Matrix.of_apply, hji, dite_true]
        have haux : ∀ (a b : ℕ) (h1 : a = b) (ha : i.val = j.val + a) (hb : i.val = j.val + b),
            invLowerTriAux M dinv a i j ha = invLowerTriAux M dinv b i j hb := by
          intro a b h1; subst h1; intro _ _; rfl
        rw [haux _ (d + 1) hd_eq _ (by omega), invLowerTriAux]
      rw [hinv_ij]
      set S := ∑ k ∈ (Finset.range (d + 1)).attach,
        M i ⟨j.val + k.1, by have := Finset.mem_range.mp k.2; omega⟩ *
        invLowerTriAux M dinv k.1
          ⟨j.val + k.1, by have := Finset.mem_range.mp k.2; omega⟩ j rfl
      calc M i i * (-dinv i * S) + S
          = -(dinv i * M i i) * S + S := by ring
        _ = -(1 : A) * S + S := by rw [hd i]
        _ = 0 := by ring
  · have hne : i ≠ j := fun h => by subst h; omega
    rw [ite_eq_right hne]
    have hlt : i.val < j.val := by omega
    have := isLowerTri_mul hM (isLowerTri_invLowerTri M dinv) i j hlt
    rwa [Matrix.mul_apply] at this

theorem invLowerTri_mul {M : Matrix (Fin m) (Fin m) A} {dinv : Fin m → A}
    (hM : IsLowerTri M) (hd : ∀ i, dinv i * M i i = 1) :
    invLowerTri M dinv * M = 1 := by
  have h1 := mul_invLowerTri hM hd
  have hL := isLowerTri_invLowerTri M dinv
  have hd2 : ∀ i, M i i * invLowerTri M dinv i i = 1 := fun i => by
    rw [invLowerTri_diag, mul_comm, hd i]
  have h2 := mul_invLowerTri hL hd2
  set L := invLowerTri M dinv
  set K := invLowerTri L (fun i => M i i)
  calc L * M = L * M * (L * K) := by rw [h2, Matrix.mul_one]
    _ = L * (M * L) * K := by simp only [Matrix.mul_assoc]
    _ = L * K := by rw [h1, Matrix.mul_one]
    _ = 1 := h2

theorem mul_invUnitri {M : Matrix (Fin m) (Fin m) A} (hM : IsUnitri M) :
    M * invUnitri M = 1 :=
  mul_invLowerTri hM.1 (fun i => by rw [hM.2 i, one_mul])

theorem invUnitri_mul {M : Matrix (Fin m) (Fin m) A} (hM : IsUnitri M) :
    invUnitri M * M = 1 :=
  invLowerTri_mul hM.1 (fun i => by rw [hM.2 i, one_mul])

/-! ### Leading diagonals and nilpotency -/

/-- All entries strictly above the `k`-th subdiagonal vanish (`M i j = 0` whenever `i < j + k`). -/
def VanishesBelow (M : Matrix (Fin m) (Fin m) A) (k : ℕ) : Prop :=
  ∀ i j : Fin m, i.val < j.val + k → M i j = 0

theorem vanishesBelow_mono {M : Matrix (Fin m) (Fin m) A} {k₁ k₂ : ℕ}
    (h : VanishesBelow M k₂) (hk : k₁ ≤ k₂) : VanishesBelow M k₁ :=
  fun i j hij => h i j (by omega)

theorem vanishesBelow_mul_left_lower {L T : Matrix (Fin m) (Fin m) A} {k : ℕ}
    (hL : IsLowerTri L) (hT : VanishesBelow T k) : VanishesBelow (L * T) k := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases hir : i.val < r.val
  · rw [hL i r hir, zero_mul]
  · rw [hT r j (by omega), mul_zero]

theorem vanishesBelow_mul_right_lower {T R : Matrix (Fin m) (Fin m) A} {k : ℕ}
    (hT : VanishesBelow T k) (hR : IsLowerTri R) : VanishesBelow (T * R) k := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases hrj : r.val < j.val
  · rw [hR r j hrj, mul_zero]
  · rw [hT i r (by omega), zero_mul]

theorem mul_left_lower_leadingDiag {L T : Matrix (Fin m) (Fin m) A} {k : ℕ}
    (hL : IsLowerTri L) (hT : VanishesBelow T k) {i j : Fin m} (hij : i.val = j.val + k) :
    (L * T) i j = L i i * T i j := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single i ?_ (fun h => absurd (Finset.mem_univ _) h)
  intro r _ hri
  by_cases hir : i.val < r.val
  · rw [hL i r hir, zero_mul]
  · have hri' : r.val < i.val := by
      have : r.val ≠ i.val := fun h => hri (Fin.ext h)
      omega
    rw [hT r j (by omega), mul_zero]

theorem mul_right_lower_leadingDiag {T R : Matrix (Fin m) (Fin m) A} {k : ℕ}
    (hT : VanishesBelow T k) (hR : IsLowerTri R) {i j : Fin m} (hij : i.val = j.val + k) :
    (T * R) i j = T i j * R j j := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single j ?_ (fun h => absurd (Finset.mem_univ _) h)
  intro r _ hrj
  by_cases hrj' : r.val < j.val
  · rw [hR r j hrj', mul_zero]
  · have hjr : j.val < r.val := by
      have : r.val ≠ j.val := fun h => hrj (Fin.ext h)
      omega
    rw [hT i r (by omega), zero_mul]

theorem mul_left_unitri_leadingDiag {L T : Matrix (Fin m) (Fin m) A} {k : ℕ}
    (hL : IsUnitri L) (hT : VanishesBelow T k) {i j : Fin m} (hij : i.val = j.val + k) :
    (L * T) i j = T i j := by
  rw [mul_left_lower_leadingDiag hL.1 hT hij, hL.2, one_mul]

theorem mul_right_unitri_leadingDiag {T R : Matrix (Fin m) (Fin m) A} {k : ℕ}
    (hT : VanishesBelow T k) (hR : IsUnitri R) {i j : Fin m} (hij : i.val = j.val + k) :
    (T * R) i j = T i j := by
  rw [mul_right_lower_leadingDiag hT hR.1 hij, hR.2, mul_one]

theorem mul_vanishesBelow {T₁ T₂ : Matrix (Fin m) (Fin m) A} {k₁ k₂ : ℕ}
    (h₁ : VanishesBelow T₁ k₁) (h₂ : VanishesBelow T₂ k₂) :
    VanishesBelow (T₁ * T₂) (k₁ + k₂) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases hr : r.val < j.val + k₂
  · rw [h₂ r j hr, mul_zero]
  · rw [h₁ i r (by omega), zero_mul]

theorem mul_self_eq_zero_of_vanishesBelow {T : Matrix (Fin m) (Fin m) A} {k : ℕ}
    (hT : VanishesBelow T k) (hk : m ≤ 2 * k) : T * T = 0 := by
  ext i j
  exact mul_vanishesBelow hT hT i j (by omega)

/-! ### Diagonal-Toeplitz commutators -/

/-- Entry formula for the commutator `[diag(C), M_f]` of a diagonal mask with a Toeplitz matrix. -/
theorem diag_comm_mulMat (C : Fin m → A) (f : Trunc m A) (i j : Fin m) :
    comm (Matrix.diagonal C) (mulMat f) i j =
      if h : j.val ≤ i.val then f ⟨i.val - j.val, by omega⟩ * (C i - C j) else 0 := by
  simp only [comm, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, mulMat_apply]
  split_ifs with h
  · ring
  · ring

theorem diag_comm_mulMat_diag (C : Fin m → A) (f : Trunc m A) {j k : ℕ}
    (hjk : j + k < m) :
    comm (Matrix.diagonal C) (mulMat f) ⟨j + k, hjk⟩ ⟨j, by omega⟩ =
      f ⟨k, by omega⟩ * (C ⟨j + k, hjk⟩ - C ⟨j, by omega⟩) := by
  rw [diag_comm_mulMat]
  have hle : j ≤ j + k := Nat.le_add_right j k
  rw [dite_eq_left hle]
  have hsub : j + k - j = k := by omega
  simp only [hsub]

end TruncAlgebra

end SkewRibbonTensor
