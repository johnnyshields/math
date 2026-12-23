-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs4Values.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs4Values.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs4Values.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActivationProofs4Glue
import SkewRibbonRecognition.Completion.ActivationProofs4Sort

/-!
# The value functions of an ordinary source and of its two-copy diagram

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-activation` (`app:physical`).
The rows and columns of the matrix of an ordinary source `E` carry the values
`ρ = (r + B₊, B₋, B₊ ; r + s)`, `κ = (r + C₊, C₋, C₊ ; t)` (`rowVal`, `colVal`), and those of its
two-copy diagram `Z = Row₂ ∘_ω E` the values `ρ_Z`, `κ_Z` (`zRowVal`, `zColVal`): the rows of `E`
other than `τ₀` once, the rows `τ, μ, τ₀` again one period higher.  `OrdVals` collects the
inequalities among the four lists, the period `r`, the width `w` and the phases `s`, `t` that the
actual source satisfies; from it follow `OrdBlocks` for the value matrices of `E` and `Z`, the
vanishing of the cross block of `Z`, and the fact that the rows and the columns of `Z` induce the
same order on its native index set (`zVals_iff`).

Sorry-free.
-/

namespace SkewRibbonRecognition

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The row values of `E` in the aligned block order `(τ, μ, λ ; τ₀)`. -/
def rowVal (b : ι → ℤ) (b' : κ → ℤ) (r s : ℤ) : Ix ι κ → ℤ :=
  Sum.elim (Sum.elim (Sum.elim (fun i => r + b i) fun m => b' m) fun i => b i) fun _ => r + s

/-- The column values of `E` in the aligned block order `(π, κ, γ ; t)`. -/
def colVal (c : ι → ℤ) (c' : κ → ℤ) (r t : ℤ) : Ix ι κ → ℤ :=
  Sum.elim (Sum.elim (Sum.elim (fun j => r + c j) fun n => c' n) fun j => c j) fun _ => t

/-- The row values of `Z`: native, second copy, port. -/
def zRowVal (b : ι → ℤ) (b' : κ → ℤ) (r s : ℤ) : ZIx ι κ → ℤ :=
  Sum.elim (Sum.elim (fun x => rowVal b b' r s (Sum.inl x))
    fun x => r + rowVal b b' r s (Sum.inl (Sum.inl x))) fun _ => 2 * r + s

/-- The column values of `Z`: native, second copy, port. -/
def zColVal (c : ι → ℤ) (c' : κ → ℤ) (r t : ℤ) : ZIx ι κ → ℤ :=
  Sum.elim (Sum.elim (fun x => colVal c c' r t (Sum.inl x))
    fun x => r + colVal c c' r t (Sum.inl (Sum.inl x))) fun _ => t

/-- The inequalities among the lists of an ordinary source. -/
structure OrdVals (b c : ι → ℤ) (b' c' : κ → ℤ) (r w s t : ℤ) : Prop where
  b_inj : Function.Injective b
  c_inj : Function.Injective c
  b'_inj : Function.Injective b'
  c'_inj : Function.Injective c'
  b_rng : ∀ i, 1 ≤ b i ∧ b i ≤ w
  b_ne : ∀ i, b i ≠ s
  c_rng : ∀ j, 0 ≤ c j ∧ c j ≤ w
  c_ne : ∀ j, c j ≠ t
  b'_rng : ∀ m, w < b' m ∧ b' m < r
  c'_rng : ∀ n, w < c' n ∧ c' n < r
  hs : 1 ≤ s ∧ s ≤ w
  ht : 0 ≤ t ∧ t ≤ w
  hw : w < r
  bc : ∀ i i', b i < b i' ↔ c i < c i'
  bc' : ∀ m m', b' m < b' m' ↔ c' m < c' m'

variable {b c : ι → ℤ} {b' c' : κ → ℤ} {r w s t : ℤ}

/-- The rows and the columns of `Z` induce the same order on the native index set. -/
theorem OrdVals.zVals_iff (h : OrdVals b c b' c' r w s t) (x y : Jt ι κ ⊕ (ι ⊕ κ)) :
    zRowVal b b' r s (Sum.inl x) < zRowVal b b' r s (Sum.inl y) ↔
      zColVal c c' r t (Sum.inl x) < zColVal c c' r t (Sum.inl y) := by
  have hw := h.hw
  have hs := h.hs
  have ht := h.ht
  rcases x with ((x | x) | x) | (x | x) <;> rcases y with ((y | y) | y) | (y | y) <;>
    simp only [zRowVal, zColVal, rowVal, colVal, Sum.elim_inl, Sum.elim_inr] <;>
    (try have := h.b_rng x) <;> (try have := h.b'_rng x) <;> (try have := h.c_rng x) <;>
    (try have := h.c'_rng x) <;> (try have := h.b_rng y) <;> (try have := h.b'_rng y) <;>
    (try have := h.c_rng y) <;> (try have := h.c'_rng y) <;>
    (try have := h.bc x y) <;> (try have := h.bc' x y) <;> omega

theorem OrdVals.zRow_inj (h : OrdVals b c b' c' r w s t) :
    Function.Injective (zRowVal b b' r s) := by
  have hw := h.hw
  have hs := h.hs
  intro x y hxy
  rcases x with (((x | x) | x) | (x | x)) | x <;> rcases y with (((y | y) | y) | (y | y)) | y <;>
    simp only [zRowVal, rowVal, Sum.elim_inl, Sum.elim_inr] at hxy <;>
    (try have := h.b_rng x) <;> (try have := h.b'_rng x) <;>
    (try have := h.b_rng y) <;> (try have := h.b'_rng y) <;>
    (try have := h.b_ne x) <;> (try have := h.b_ne y) <;>
    first
    | omega
    | (simp only [Sum.inl.injEq, Sum.inr.injEq]
       try first | exact h.b_inj (by omega) | exact h.b'_inj (by omega) | exact Subsingleton.elim _ _)

theorem OrdVals.zCol_inj (h : OrdVals b c b' c' r w s t) :
    Function.Injective (zColVal c c' r t) := by
  have hw := h.hw
  have ht := h.ht
  have hs := h.hs
  intro x y hxy
  rcases x with (((x | x) | x) | (x | x)) | x <;> rcases y with (((y | y) | y) | (y | y)) | y <;>
    simp only [zColVal, colVal, Sum.elim_inl, Sum.elim_inr] at hxy <;>
    (try have := h.c_rng x) <;> (try have := h.c'_rng x) <;>
    (try have := h.c_rng y) <;> (try have := h.c'_rng y) <;>
    (try have := h.c_ne x) <;> (try have := h.c_ne y) <;>
    first
    | omega
    | (simp only [Sum.inl.injEq, Sum.inr.injEq]
       try first | exact h.c_inj (by omega) | exact h.c'_inj (by omega) | exact Subsingleton.elim _ _)

/-- The row count of the port: `p = 2 (|ι| + |κ|) + α`. -/
theorem OrdVals.count_row (h : OrdVals b c b' c' r w s t) :
    (Finset.univ.filter fun x : Jt ι κ ⊕ (ι ⊕ κ) => zRowVal b b' r s (Sum.inl x) < 2 * r + s).card =
      2 * (Fintype.card ι + Fintype.card κ) + (Finset.univ.filter fun i => b i < s).card := by
  have hw := h.hw
  have hs := h.hs
  rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Finset.card_filter]
  have e1 : ∀ i : ι, (if zRowVal b b' r s (Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))) < 2 * r + s
      then 1 else 0) = 1 := fun i => if_pos (by
    have := h.b_rng i
    simp only [zRowVal, rowVal, Sum.elim_inl]
    omega)
  have e2 : ∀ m : κ, (if zRowVal b b' r s (Sum.inl (Sum.inl (Sum.inl (Sum.inr m)))) < 2 * r + s
      then 1 else 0) = 1 := fun m => if_pos (by
    have := h.b'_rng m
    simp only [zRowVal, rowVal, Sum.elim_inl, Sum.elim_inr]
    omega)
  have e3 : ∀ i : ι, (if zRowVal b b' r s (Sum.inl (Sum.inl (Sum.inr i))) < 2 * r + s
      then 1 else 0) = 1 := fun i => if_pos (by
    have := h.b_rng i
    simp only [zRowVal, rowVal, Sum.elim_inl, Sum.elim_inr]
    omega)
  have e4 : ∀ i : ι, (if zRowVal b b' r s (Sum.inl (Sum.inr (Sum.inl i))) < 2 * r + s
      then 1 else 0) = if b i < s then 1 else 0 := fun i => by
    by_cases hb : b i < s
    · rw [if_pos hb]
      exact if_pos (by simp only [zRowVal, rowVal, Sum.elim_inl, Sum.elim_inr]; omega)
    · rw [if_neg hb]
      exact if_neg (by simp only [zRowVal, rowVal, Sum.elim_inl, Sum.elim_inr]; omega)
  have e5 : ∀ m : κ, (if zRowVal b b' r s (Sum.inl (Sum.inr (Sum.inr m))) < 2 * r + s
      then 1 else 0) = 1 := fun m => if_pos (by
    have := h.b'_rng m
    simp only [zRowVal, rowVal, Sum.elim_inl, Sum.elim_inr]
    omega)
  simp only [e1, e2, e3, e4, e5, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  ring

/-- The column count of the port: `q = β`. -/
theorem OrdVals.count_col (h : OrdVals b c b' c' r w s t) :
    (Finset.univ.filter fun y : Jt ι κ ⊕ (ι ⊕ κ) => zColVal c c' r t (Sum.inl y) < t).card =
      (Finset.univ.filter fun j => c j < t).card := by
  have hw := h.hw
  have hs := h.hs
  have ht := h.ht
  rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Finset.card_filter]
  have e1 : ∀ i : ι, (if zColVal c c' r t (Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))) < t
      then 1 else 0) = 0 := fun i => if_neg (by
    have := h.c_rng i
    simp only [zColVal, colVal, Sum.elim_inl]
    omega)
  have e2 : ∀ m : κ, (if zColVal c c' r t (Sum.inl (Sum.inl (Sum.inl (Sum.inr m)))) < t
      then 1 else 0) = 0 := fun m => if_neg (by
    have := h.c'_rng m
    simp only [zColVal, colVal, Sum.elim_inl, Sum.elim_inr]
    omega)
  have e3 : ∀ i : ι, (if zColVal c c' r t (Sum.inl (Sum.inl (Sum.inr i))) < t
      then 1 else 0) = if c i < t then 1 else 0 := fun i => by
    by_cases hb : c i < t
    · rw [if_pos hb]
      exact if_pos (by simp only [zColVal, colVal, Sum.elim_inl, Sum.elim_inr]; omega)
    · rw [if_neg hb]
      exact if_neg (by simp only [zColVal, colVal, Sum.elim_inl, Sum.elim_inr]; omega)
  have e4 : ∀ i : ι, (if zColVal c c' r t (Sum.inl (Sum.inr (Sum.inl i))) < t
      then 1 else 0) = 0 := fun i => if_neg (by
    have := h.c_rng i
    simp only [zColVal, colVal, Sum.elim_inl, Sum.elim_inr]
    omega)
  have e5 : ∀ m : κ, (if zColVal c c' r t (Sum.inl (Sum.inr (Sum.inr m))) < t
      then 1 else 0) = 0 := fun m => if_neg (by
    have := h.c'_rng m
    simp only [zColVal, colVal, Sum.elim_inl, Sum.elim_inr]
    omega)
  simp only [e1, e2, e3, e4, e5, Finset.sum_const_zero, zero_add, add_zero]

section Matrices

variable {R F : Type*} [CommRing R] [Field F] (hh : ℤ → R) (φ : R →+* F)

/-- The matrix `(h_{ρ x - κ y})` of the ordinary source `E`. -/
def srcMat (b : ι → ℤ) (c : ι → ℤ) (b' c' : κ → ℤ) (r s t : ℤ) : Matrix (Ix ι κ) (Ix ι κ) R :=
  Matrix.of fun x y => hh (rowVal b b' r s x - colVal c c' r t y)

/-- The raised matrix `(h_{r + ρ x - κ y})` of `E`. -/
def srcRaised (b : ι → ℤ) (c : ι → ℤ) (b' c' : κ → ℤ) (r s t : ℤ) : Matrix (Ix ι κ) (Ix ι κ) R :=
  Matrix.of fun x y => hh (r + rowVal b b' r s x - colVal c c' r t y)

/-- The matrix `(h_{ρ_Z x - κ_Z y})` of the two-copy diagram `Z`. -/
def zValMat (b : ι → ℤ) (c : ι → ℤ) (b' c' : κ → ℤ) (r s t : ℤ) : Matrix (ZIx ι κ) (ZIx ι κ) R :=
  Matrix.of fun x y => hh (zRowVal b b' r s x - zColVal c c' r t y)

variable (hneg : ∀ k < 0, hh k = 0)
include hneg

theorem OrdVals.ordBlocks (h : OrdVals b c b' c' r w s t)
    (hH : φ (Matrix.of fun i j => hh (b i - c j)).det ≠ 0)
    (hP : φ (Matrix.of fun m n => hh (b' m - c' n)).det ≠ 0) :
    OrdBlocks (φ.mapMatrix (srcMat hh b c b' c' r s t))
      (φ.mapMatrix (srcRaised hh b c b' c' r s t)) := by
  have hw := h.hw
  have hs := h.hs
  refine ⟨fun m j => ?_, fun i j => ?_, fun i n => ?_, fun i j => ?_, fun i y => ?_,
    fun x j => ?_, ?_, ?_⟩
  · have := h.b'_rng m; have := h.c_rng j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, srcMat, Matrix.of_apply, rowVal, colVal,
      Sum.elim_inl, Sum.elim_inr]
    rw [hneg _ (by omega), map_zero]
  · have := h.b_rng i; have := h.c_rng j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, srcMat, Matrix.of_apply, rowVal, colVal,
      Sum.elim_inl, Sum.elim_inr]
    rw [hneg _ (by omega), map_zero]
  · have := h.b_rng i; have := h.c'_rng n
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, srcMat, Matrix.of_apply, rowVal, colVal,
      Sum.elim_inl, Sum.elim_inr]
    rw [hneg _ (by omega), map_zero]
  · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, srcMat, Matrix.of_apply, rowVal, colVal,
      Sum.elim_inl, Sum.elim_inr]
    congr 2; ring
  · simp [RingHom.mapMatrix_apply, Matrix.map_apply, srcMat, srcRaised, Matrix.of_apply, rowVal]
  · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, srcMat, srcRaised, Matrix.of_apply,
      colVal, Sum.elim_inl, Sum.elim_inr]
    congr 2; ring
  · have e : markBlock (φ.mapMatrix (srcMat hh b c b' c' r s t)) =
        φ.mapMatrix (Matrix.of fun i j => hh (b i - c j)) := by
      ext i j
      simp only [markBlock, RingHom.mapMatrix_apply, Matrix.map_apply, srcMat, Matrix.of_apply,
        rowVal, colVal, Sum.elim_inl]
      congr 2; ring
    rw [e, ← RingHom.map_det]; exact hH
  · have e : privBlock (φ.mapMatrix (srcMat hh b c b' c' r s t)) =
        φ.mapMatrix (Matrix.of fun m n => hh (b' m - c' n)) := by
      ext i j
      simp [privBlock, RingHom.mapMatrix_apply, srcMat, rowVal, colVal]
    rw [e, ← RingHom.map_det]; exact hP

theorem OrdVals.twoCopyMat_eq (h : OrdVals b c b' c' r w s t) :
    twoCopyMat (φ.mapMatrix (srcMat hh b c b' c' r s t))
      (φ.mapMatrix (srcRaised hh b c b' c' r s t)) =
      φ.mapMatrix (zValMat hh b c b' c' r s t) := by
  have hw := h.hw
  have hs := h.hs
  have ht := h.ht
  ext x y
  rcases x with (((x | x) | x) | (x | x)) | x <;> rcases y with (((y | y) | y) | (y | y)) | y
  all_goals
    simp [twoCopyMat, portBordered, zNative, zBlock, zCol, zRow, ordNative, portCol, portRow,
      srcMat, srcRaised, zValMat, zRowVal, zColVal, rowVal, colVal, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂]
  all_goals (
    try have := h.b_rng x
    try have := h.b'_rng x
    try have := h.c_rng y
    try have := h.c'_rng y
    first
    | (congr 2; ring1)
    | exact (map_zero φ).symm.trans (congrArg φ (hneg _ (by omega)).symm))

end Matrices

end SkewRibbonRecognition
