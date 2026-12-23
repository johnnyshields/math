/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Shields.LinearAlgebra.Matrix.DesnanotJacobi
import SkewRestorationBash.Exit.SingleRawAffine

/-!
# Desnanot--Jacobi at arbitrary rows and columns

The corner form of Desnanot--Jacobi applies to any reordering of the rows and columns of a matrix.
Reordering by permutations `σ`, `τ` multiplies the determinant by `sign σ * sign τ` and replaces
each minor by the minor of the correspondingly composed index maps, so for every pair of
permutations the identity holds for the minors read off the images of `0` and `last`.  Choosing
`σ`, `τ` with `σ 0 = i`, `σ last = j`, `τ 0 = k`, `τ last = l` gives the identity at rows `i, j` and
columns `k, l`.
-/

namespace SkewRestorationBash

namespace PeriodBand

open Matrix

variable {R : Type*} [CommRing R]

/-- Reordering a matrix by permutations scales the determinant by the product of the signs. -/
theorem det_submatrix_perm' {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (σ τ : Equiv.Perm (Fin n)) :
    (A.submatrix σ τ).det = (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) * A.det := by
  have h1 : (A.submatrix σ τ) = (A.submatrix σ id).submatrix id τ := rfl
  rw [h1, Matrix.det_permute' , Matrix.det_permute]
  ring

/-- Desnanot--Jacobi for any reordering of rows and columns. -/
theorem desnanot_jacobi_perm {m : ℕ} (A : Matrix (Fin (m + 2)) (Fin (m + 2)) R)
    (σ τ : Equiv.Perm (Fin (m + 2))) :
    ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ)) • A.det *
        (A.submatrix (fun i : Fin m => σ i.castSucc.succ)
          fun j : Fin m => τ j.castSucc.succ).det =
      (A.submatrix (fun i : Fin (m + 1) => σ i.succ) fun j : Fin (m + 1) => τ j.succ).det *
          (A.submatrix (fun i : Fin (m + 1) => σ i.castSucc)
            fun j : Fin (m + 1) => τ j.castSucc).det -
        (A.submatrix (fun i : Fin (m + 1) => σ i.succ)
            fun j : Fin (m + 1) => τ j.castSucc).det *
          (A.submatrix (fun i : Fin (m + 1) => σ i.castSucc)
            fun j : Fin (m + 1) => τ j.succ).det := by
  have h := Shields.desnanot_jacobi (A.submatrix σ τ)
  rw [det_submatrix_perm'] at h
  simpa [Matrix.submatrix_submatrix, mul_assoc, smul_eq_mul, Function.comp_def] using h

/-- The reordered Desnanot--Jacobi identity for boards: the minors are boards of the composed
enumerations. -/
theorem desnanot_jacobi_board_perm (h : ℤ → R) {m : ℕ} (r c : Fin (m + 2) → ℤ)
    (σ τ : Equiv.Perm (Fin (m + 2))) :
    ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ)) • (rawMatrix h r c).det *
        (rawMatrix h (fun i : Fin m => r (σ i.castSucc.succ))
          (fun j : Fin m => c (τ j.castSucc.succ))).det =
      (rawMatrix h (fun i : Fin (m + 1) => r (σ i.succ)) (fun j : Fin (m + 1) => c (τ j.succ))).det *
          (rawMatrix h (fun i : Fin (m + 1) => r (σ i.castSucc))
            (fun j : Fin (m + 1) => c (τ j.castSucc))).det -
        (rawMatrix h (fun i : Fin (m + 1) => r (σ i.succ))
            (fun j : Fin (m + 1) => c (τ j.castSucc))).det *
          (rawMatrix h (fun i : Fin (m + 1) => r (σ i.castSucc))
            (fun j : Fin (m + 1) => c (τ j.succ))).det :=
  desnanot_jacobi_perm (rawMatrix h r c) σ τ

theorem succAbove_castSucc_castPred {m : ℕ} (i : Fin (m + 2)) (hi : i ≠ Fin.last (m + 1))
    (j : Fin m) :
    i.succAbove j.castSucc = ((i.castPred hi).succAbove j).castSucc := by
  apply Fin.ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.coe_castSucc, Fin.coe_castPred]
  split_ifs <;> simp_all <;> omega

theorem cycleRange_symm_castSucc {m : ℕ} (i : Fin (m + 2)) (hi : i ≠ Fin.last (m + 1))
    (k : Fin (m + 1)) :
    i.cycleRange.symm k.castSucc = ((i.castPred hi).cycleRange.symm k).castSucc := by
  induction k using Fin.cases with
  | zero => simp
  | succ j =>
    rw [show (j.succ.castSucc : Fin (m + 2)) = j.castSucc.succ from rfl, Fin.cycleRange_symm_succ,
      Fin.cycleRange_symm_succ, succAbove_castSucc_castPred i hi]

/-- Desnanot--Jacobi with an arbitrary deleted row `i` (and the last row), and the first and last
columns. -/
theorem dodgson_row {m : ℕ} (A : Matrix (Fin (m + 2)) (Fin (m + 2)) R) (i : Fin (m + 2))
    (hi : i ≠ Fin.last (m + 1)) :
    A.det * (A.submatrix (fun a : Fin m => i.succAbove a.castSucc)
        (fun b : Fin m => b.castSucc.succ)).det =
      (A.submatrix (fun a : Fin (m + 1) => i.succAbove a) Fin.succ).det *
          (A.submatrix Fin.castSucc Fin.castSucc).det -
        (A.submatrix (fun a : Fin (m + 1) => i.succAbove a) Fin.castSucc).det *
          (A.submatrix Fin.castSucc Fin.succ).det := by
  set σ : Equiv.Perm (Fin (m + 2)) := i.cycleRange.symm with hσ
  set π : Equiv.Perm (Fin (m + 1)) := (i.castPred hi).cycleRange.symm with hπ
  have h := desnanot_jacobi_perm A σ (Equiv.refl _)
  have hs1 : ∀ a : Fin (m + 1), σ a.succ = i.succAbove a := fun a => Fin.cycleRange_symm_succ i a
  have hs2 : ∀ a : Fin (m + 1), σ a.castSucc = (π a).castSucc := fun a =>
    cycleRange_symm_castSucc i hi a
  have e1 : (fun a : Fin m => σ a.castSucc.succ) = fun a : Fin m => i.succAbove a.castSucc :=
    funext fun a => hs1 _
  have e2 : (fun a : Fin (m + 1) => σ a.succ) = fun a : Fin (m + 1) => i.succAbove a :=
    funext hs1
  have e3 : (fun a : Fin (m + 1) => σ a.castSucc) = fun a : Fin (m + 1) => (π a).castSucc :=
    funext hs2
  simp only [Equiv.refl_apply, Equiv.Perm.sign_refl, Units.val_one, Int.cast_one, mul_one] at h
  rw [e1, e2, e3] at h
  have hsub : ∀ g : Fin (m + 1) → Fin (m + 2),
      (A.submatrix (fun a : Fin (m + 1) => (π a).castSucc) g).det =
        (Equiv.Perm.sign π : ℤ) * (A.submatrix Fin.castSucc g).det := by
    intro g
    have : A.submatrix (fun a : Fin (m + 1) => (π a).castSucc) g =
        (A.submatrix Fin.castSucc g).submatrix π id := rfl
    rw [this, Matrix.det_permute]
  rw [hsub, hsub] at h
  have hsign : (Equiv.Perm.sign σ : ℤ) = (Equiv.Perm.sign π : ℤ) := by
    have h1 : Equiv.Perm.sign σ = (-1) ^ (i : ℕ) := by
      rw [hσ, Equiv.Perm.sign_symm, Fin.sign_cycleRange]
    have h2 : Equiv.Perm.sign π = (-1) ^ (i : ℕ) := by
      rw [hπ, Equiv.Perm.sign_symm, Fin.sign_cycleRange]
      simp
    rw [h1, h2]
  have hε : ((Equiv.Perm.sign π : ℤ) : R) * ((Equiv.Perm.sign π : ℤ) : R) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | h1 <;> simp [h1]
  rw [hsign] at h
  simp only [zsmul_eq_mul] at h
  linear_combination ((Equiv.Perm.sign π : ℤ) : R) * h -
    (A.det * (A.submatrix (fun a : Fin m => i.succAbove a.castSucc)
        (fun b : Fin m => b.castSucc.succ)).det -
      (A.submatrix (fun a : Fin (m + 1) => i.succAbove a) Fin.succ).det *
          (A.submatrix Fin.castSucc Fin.castSucc).det +
        (A.submatrix (fun a : Fin (m + 1) => i.succAbove a) Fin.castSucc).det *
          (A.submatrix Fin.castSucc Fin.succ).det) * hε

/-- The permutation moving `l` to the last position and shifting the later entries down. -/
def moveLast {n : ℕ} (l : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) :=
  Fin.revPerm * (Fin.rev l).cycleRange.symm * Fin.revPerm

theorem moveLast_castSucc {n : ℕ} (l : Fin (n + 1)) (k : Fin n) :
    moveLast l k.castSucc = l.succAbove k := by
  unfold moveLast
  simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_castSucc]
  rw [Fin.cycleRange_symm_succ, ← Fin.rev_succAbove, Fin.rev_rev]

theorem moveLast_last {n : ℕ} (l : Fin (n + 1)) : moveLast l (Fin.last n) = l := by
  unfold moveLast
  simp [Fin.rev_last]

theorem sign_moveLast {n : ℕ} (l : Fin (n + 1)) :
    Equiv.Perm.sign (moveLast l) = (-1) ^ ((Fin.rev l : Fin (n + 1)) : ℕ) := by
  unfold moveLast
  rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, Equiv.Perm.sign_symm, Fin.sign_cycleRange]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (n + 1)))) with h | h <;>
    simp [h]

theorem moveLast_succ {n : ℕ} (l : Fin (n + 2)) (hl : l ≠ 0) (k : Fin (n + 1)) :
    moveLast l k.succ = (moveLast (l.pred hl) k).succ := by
  have hrl : Fin.rev l ≠ Fin.last (n + 1) := fun h => hl (by
    have := congrArg Fin.rev h
    simpa [Fin.rev_last] using this)
  have e : ((Fin.rev l).castPred hrl) = Fin.rev (l.pred hl) := by
    apply Fin.ext
    have h1 := l.isLt
    have h2 : (l : ℕ) ≠ 0 := fun h => hl (Fin.ext h)
    simp [Fin.val_rev]
    omega
  unfold moveLast
  simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_succ]
  rw [cycleRange_symm_castSucc _ hrl, e, Fin.rev_castSucc]

theorem sign_moveLast_pred {m : ℕ} (l : Fin (m + 2)) (hl : l ≠ 0) :
    Equiv.Perm.sign (moveLast (l.pred hl)) = Equiv.Perm.sign (moveLast l) := by
  rw [sign_moveLast, sign_moveLast]
  have h1 := l.isLt
  have h2 : (l : ℕ) ≠ 0 := fun h => hl (Fin.ext h)
  have : ((Fin.rev (l.pred hl) : Fin (m + 1)) : ℕ) = ((Fin.rev l : Fin (m + 2)) : ℕ) := by
    simp [Fin.val_rev]
    omega
  rw [this]

/-- Desnanot--Jacobi at rows `{i, last}` and columns `{0, l}`, with no residual sign. -/
theorem dodgson_general {m : ℕ} (A : Matrix (Fin (m + 2)) (Fin (m + 2)) R) (i : Fin (m + 2))
    (hi : i ≠ Fin.last (m + 1)) (l : Fin (m + 2)) (hl : l ≠ 0) :
    A.det * (A.submatrix (fun a : Fin m => i.succAbove a.castSucc)
        (fun b : Fin m => ((l.pred hl).succAbove b).succ)).det =
      (A.submatrix (fun a : Fin (m + 1) => i.succAbove a) Fin.succ).det *
          (A.submatrix Fin.castSucc (fun b : Fin (m + 1) => l.succAbove b)).det -
        (A.submatrix (fun a : Fin (m + 1) => i.succAbove a)
            (fun b : Fin (m + 1) => l.succAbove b)).det *
          (A.submatrix Fin.castSucc Fin.succ).det := by
  set ψ := moveLast l with hψ
  set ψ' := moveLast (l.pred hl) with hψ'
  have h := dodgson_row (A.submatrix id ψ) i hi
  have c1 : ∀ k : Fin (m + 1), ψ k.succ = (ψ' k).succ := fun k => moveLast_succ l hl k
  have c2 : ∀ k : Fin (m + 1), ψ k.castSucc = l.succAbove k := fun k => moveLast_castSucc l k
  have c3 : ∀ b : Fin m, ψ b.castSucc.succ = ((l.pred hl).succAbove b).succ := fun b => by
    rw [c1, moveLast_castSucc]
  simp only [Matrix.submatrix_submatrix] at h
  have e1 : (id ∘ fun b : Fin m => b.castSucc.succ) = fun b : Fin m => b.castSucc.succ := rfl
  have hA : (A.submatrix id ψ).det = (Equiv.Perm.sign ψ : ℤ) * A.det := by
    have := det_submatrix_perm' A 1 ψ
    simpa using this
  have hB : ∀ f : Fin (m + 1) → Fin (m + 2),
      (A.submatrix f (ψ ∘ Fin.succ)).det = (Equiv.Perm.sign ψ' : ℤ) * (A.submatrix f Fin.succ).det := by
    intro f
    have e : A.submatrix f (ψ ∘ Fin.succ) = (A.submatrix f Fin.succ).submatrix id ψ' := by
      refine Matrix.ext fun a b => ?_
      simp [Matrix.submatrix_apply, c1]
    rw [e, Matrix.det_permute']
  have hε : ((Equiv.Perm.sign ψ : ℤ) : R) * ((Equiv.Perm.sign ψ : ℤ) : R) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign ψ) with h1 | h1 <;> simp [h1]
  have hsg : (Equiv.Perm.sign ψ' : ℤ) = (Equiv.Perm.sign ψ : ℤ) := by
    rw [hψ', hψ, sign_moveLast_pred]
  have m1 : A.submatrix (id ∘ fun a : Fin m => i.succAbove a.castSucc) (ψ ∘ fun b : Fin m => b.castSucc.succ) =
      A.submatrix (fun a : Fin m => i.succAbove a.castSucc)
        (fun b : Fin m => ((l.pred hl).succAbove b).succ) := by
    refine Matrix.ext fun a b => ?_
    simp [Matrix.submatrix_apply, c3]
  have m3 : A.submatrix (id ∘ Fin.castSucc) (ψ ∘ Fin.castSucc) =
      A.submatrix Fin.castSucc (fun b : Fin (m + 1) => l.succAbove b) := by
    refine Matrix.ext fun a b => ?_
    simp [Matrix.submatrix_apply, c2]
  have m4 : A.submatrix (id ∘ fun a : Fin (m + 1) => i.succAbove a) (ψ ∘ Fin.castSucc) =
      A.submatrix (fun a : Fin (m + 1) => i.succAbove a) (fun b : Fin (m + 1) => l.succAbove b) := by
    refine Matrix.ext fun a b => ?_
    simp [Matrix.submatrix_apply, c2]
  have m2 := hB (fun a : Fin (m + 1) => i.succAbove a)
  have m5 := hB Fin.castSucc
  have m2' : A.submatrix (id ∘ fun a : Fin (m + 1) => i.succAbove a) (ψ ∘ Fin.succ) =
      A.submatrix (fun a : Fin (m + 1) => i.succAbove a) (ψ ∘ Fin.succ) := rfl
  have m5' : A.submatrix (id ∘ Fin.castSucc) (ψ ∘ Fin.succ) =
      A.submatrix Fin.castSucc (ψ ∘ Fin.succ) := rfl
  rw [m1, m3, m4, m2', m5', m2, m5, hA, hsg] at h
  have key : ((Equiv.Perm.sign ψ : ℤ) : R) * (A.det * (A.submatrix (fun a : Fin m => i.succAbove a.castSucc)
        (fun b : Fin m => ((l.pred hl).succAbove b).succ)).det) =
      ((Equiv.Perm.sign ψ : ℤ) : R) * ((A.submatrix (fun a : Fin (m + 1) => i.succAbove a) Fin.succ).det *
          (A.submatrix Fin.castSucc (fun b : Fin (m + 1) => l.succAbove b)).det -
        (A.submatrix (fun a : Fin (m + 1) => i.succAbove a)
            (fun b : Fin (m + 1) => l.succAbove b)).det *
          (A.submatrix Fin.castSucc Fin.succ).det) := by
    linear_combination h
  have := congrArg (fun x => ((Equiv.Perm.sign ψ : ℤ) : R) * x) key
  beta_reduce at this
  simp only [← mul_assoc, hε, one_mul] at this
  exact this

end PeriodBand

end SkewRestorationBash
