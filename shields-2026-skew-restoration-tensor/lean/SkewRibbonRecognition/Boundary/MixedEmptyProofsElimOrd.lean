-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsElimOrd.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsElimOrd.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsElimOrd.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.MixedEmptyProofsElimSeries
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The ordinary rows after fixed-block elimination

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "An empty upper over a mixed
inner" (`app:mixed-empty`, `rt:mixed-empty`), the last step of the paragraph "Complete fixed-block
elimination": once the fixed block is eliminated, the ordinary rows are the `M` carrier rows with
the Toeplitz symbol `G` and one replaced row, and the ordinary columns are the `n + 1` returned
columns with symbol `A = τ G T` and the copies missing from the lower rows of the outer `V`.

* `ordMat`: the ordinary matrix on the rows `Fin M ⊕ Unit` and the columns `Fin (n + 1) ⊕ L`.
* `det_ordMat`: its determinant, for every identification of rows with columns, is a sign times
  `G_0^M τ^n` times the Jacobi--Trudi determinant of `V` in `T` with its top row replaced by the
  residual row `[u^{M-y}] (W - τ Z T + τ Z_0 T)`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries Matrix Finset


section StageB

variable {K : Type*} [Field K]

/-- The `k`-th truncation of the lower triangular Toeplitz matrix of a series. -/
noncomputable def lowTri (k : ℕ) (g : K⟦X⟧) : Matrix (Fin k) (Fin k) K :=
  Matrix.of fun a b => if b ≤ a then coeff ((a : ℕ) - b) g else 0

theorem det_lowTri (k : ℕ) (g : K⟦X⟧) : (lowTri k g).det = (coeff 0 g) ^ k := by
  rw [Matrix.det_of_isLowerTriangular _]
  · simp [lowTri]
  · intro a b hab
    simp only [lowTri, Matrix.of_apply]
    have : ¬ b ≤ a := by
      intro h; exact absurd hab (not_lt.2 h)
    simp [this]

open scoped Classical in
/-- The complement of the lower rows among the copies. -/
abbrev LSet {M n : ℕ} (xlow : Fin n → Fin M) : Type := {l : Fin M // l ∉ Set.range xlow}

variable {M n : ℕ}

/-- The ordinary matrix: carrier rows at the copies `k < M` and the replaced row; columns the
`n + 1` returned columns and the missing copies. -/
noncomputable def ordMat (xlow : Fin n → Fin M) (ycol : Fin (n + 1) → Fin M) (τ : K)
    (G T Zr Wr : K⟦X⟧) : Matrix (Fin M ⊕ Unit) (Fin (n + 1) ⊕ LSet xlow) K :=
  Matrix.of fun r c => Sum.elim
    (fun k => Sum.elim (fun i => if ycol i ≤ k then coeff ((k : ℕ) - ycol i) (C τ * G * T) else 0)
      (fun l => if l.1 ≤ k then coeff ((k : ℕ) - l.1) G else 0) c)
    (fun _ => Sum.elim (fun i => coeff (M - (ycol i : ℕ)) Wr)
      (fun l => coeff (M - (l.1 : ℕ)) Zr) c) r

/-- The residual row. -/
noncomputable def resRow (ycol : Fin (n + 1) → Fin M) (τ : K) (T Zr Wr : K⟦X⟧)
    (i : Fin (n + 1)) : K :=
  coeff (M - (ycol i : ℕ)) Wr - τ * ∑ k : Fin M,
    (coeff (M - (k : ℕ)) Zr) * (if ycol i ≤ k then coeff ((k : ℕ) - ycol i) T else 0)

/-- The reduced matrix. -/
noncomputable def redMat (xlow : Fin n → Fin M) (ycol : Fin (n + 1) → Fin M) (τ : K)
    (T Zr Wr : K⟦X⟧) : Matrix (Fin M ⊕ Unit) (Fin (n + 1) ⊕ LSet xlow) K :=
  Matrix.of fun r c => Sum.elim
    (fun k => Sum.elim (fun i => τ * (if ycol i ≤ k then coeff ((k : ℕ) - ycol i) T else 0))
      (fun l => if k = l.1 then 1 else 0) c)
    (fun _ => Sum.elim (fun i => resRow ycol τ T Zr Wr i) (fun _ => 0) c) r

/-- The left factor. -/
noncomputable def leftFac (G Zr : K⟦X⟧) : Matrix (Fin M ⊕ Unit) (Fin M ⊕ Unit) K :=
  Matrix.fromBlocks (lowTri M G) 0 (Matrix.of fun _ k => coeff (M - (k : ℕ)) Zr) 1

theorem ordMat_eq (xlow : Fin n → Fin M) (ycol : Fin (n + 1) → Fin M) (τ : K)
    (G T Zr Wr : K⟦X⟧) :
    ordMat xlow ycol τ G T Zr Wr = leftFac G Zr * redMat xlow ycol τ T Zr Wr := by
  classical
  ext r c
  rcases r with k | _ <;> rcases c with i | l <;>
    simp only [ordMat, leftFac, redMat, resRow, Matrix.of_apply, Matrix.mul_apply,
      Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Sum.elim_inl, Sum.elim_inr,
      Fintype.sum_unique, Matrix.zero_apply, Matrix.one_apply, lowTri]
  · have h := sum_fin_conv k (ycol i) (fun m => coeff m G) (fun m => coeff m T)
    have h2 : ∑ a₁ : Fin M, (if a₁ ≤ k then (coeff ((k : ℕ) - a₁)) G else 0) *
        (τ * if ycol i ≤ a₁ then (coeff ((a₁ : ℕ) - ycol i)) T else 0) =
        τ * ∑ a₁ : Fin M, (if a₁ ≤ k then (coeff ((k : ℕ) - a₁)) G else 0) *
        (if ycol i ≤ a₁ then (coeff ((a₁ : ℕ) - ycol i)) T else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    rw [h2, h, zero_mul, add_zero, mul_assoc, coeff_C_mul, coeff_mul]
    by_cases hy : ycol i ≤ k <;> simp [hy]
  · simp only [mul_zero, add_zero]
    rw [Finset.sum_eq_single (l.1 : Fin M)]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · 
    have : ∑ a₁ : Fin M, (coeff (M - (a₁ : ℕ))) Zr * (τ * if ycol i ≤ a₁ then (coeff ((a₁ : ℕ) - ycol i)) T else 0)
        = τ * ∑ k : Fin M, (coeff (M - (k : ℕ))) Zr * if ycol i ≤ k then (coeff ((k : ℕ) - ycol i)) T else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    simp only [ite_true, one_mul]
    rw [this]; ring
  · simp only [mul_zero, add_zero]
    rw [Finset.sum_eq_single (l.1 : Fin M)]
    · simp
    · intro b _ hb; simp [hb]
    · simp

section Equivs

variable (xlow : Fin n → Fin M) (hx : Function.Injective xlow)

/-- The copies split into the lower rows of `V` and the missing copies. -/
noncomputable def copySplit : Fin M ≃ Fin n ⊕ LSet xlow :=
  (Equiv.sumCompl (· ∈ Set.range xlow)).symm.trans
    (Equiv.sumCongr (Equiv.ofInjective xlow hx).symm (Equiv.refl _))

/-- The unit and the lower rows make up the rows of `V`. -/
noncomputable def rowsV (n : ℕ) : Fin n ⊕ Unit ≃ Fin (n + 1) :=
  (Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm

/-- The row equivalence of the ordinary rows. -/
noncomputable def ordRows : (Fin M ⊕ Unit) ≃ (LSet xlow ⊕ Fin (n + 1)) :=
  (((copySplit xlow hx).trans (Equiv.sumComm _ _)).sumCongr (Equiv.refl Unit)).trans
    ((Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) (rowsV n)))

theorem copySplit_of_notMem (l : LSet xlow) : copySplit xlow hx l.1 = Sum.inr l := by
  classical
  simp only [copySplit, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg l.2,
    Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply]

theorem copySplit_xlow (i : Fin n) : copySplit xlow hx (xlow i) = Sum.inl i := by
  classical
  have hmem : xlow i ∈ Set.range xlow := ⟨i, rfl⟩
  simp only [copySplit, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hmem,
    Equiv.sumCongr_apply, Sum.map_inl]
  congr 1
  rw [Equiv.symm_apply_eq]
  rfl

theorem ordRows_symm_inl (l : LSet xlow) : (ordRows xlow hx).symm (Sum.inl l) = Sum.inl l.1 := by
  rw [Equiv.symm_apply_eq]
  simp [ordRows, copySplit_of_notMem]

theorem ordRows_symm_zero : (ordRows xlow hx).symm (Sum.inr 0) = Sum.inr () := by
  rw [Equiv.symm_apply_eq]
  simp [ordRows, rowsV]

theorem ordRows_symm_succ (i : Fin n) :
    (ordRows xlow hx).symm (Sum.inr i.succ) = Sum.inl (xlow i) := by
  rw [Equiv.symm_apply_eq]
  simp [ordRows, rowsV, copySplit_xlow]

end Equivs
/-- A series read at an integer index, zero below zero. -/
noncomputable def Tz (T : K⟦X⟧) (m : ℤ) : K := if 0 ≤ m then coeff m.toNat T else 0

theorem Tz_nat_sub (T : K⟦X⟧) (a b : ℕ) :
    Tz T ((a : ℤ) - b) = if b ≤ a then coeff (a - b) T else 0 := by
  unfold Tz
  by_cases h : b ≤ a
  · have h1 : ((a : ℤ) - b).toNat = a - b := by omega
    simp only [show (0 : ℤ) ≤ (a : ℤ) - b by omega, h, h1, ↓reduceIte]
  · simp only [show ¬ (0 : ℤ) ≤ (a : ℤ) - b by omega, h, ↓reduceIte]

/-- The Jacobi--Trudi matrix of the series `T` on the rows `xi` and columns `zeta`. -/
noncomputable def jmat (T : K⟦X⟧) (xi zeta : Fin (n + 1) → ℤ) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun i j => Tz T (xi i - zeta j)

/-- The rows of `V`: the top row `M` and the lower rows. -/
def xiV (M : ℕ) (xlow : Fin n → Fin M) : Fin (n + 1) → ℤ :=
  Fin.cons (M : ℤ) (fun i => (xlow i : ℤ))

section Canon

variable (xlow : Fin n → Fin M) (hx : Function.Injective xlow) (ycol : Fin (n + 1) → Fin M)
  (τ : K) (T Zr Wr : K⟦X⟧)

/-- The block of the reduced matrix on the rows of `V`. -/
noncomputable def blockN : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun i j => Fin.cases (resRow ycol τ T Zr Wr j)
    (fun i' => τ * Tz T ((xlow i' : ℤ) - ycol j)) i

theorem det_blockN :
    (blockN xlow ycol τ T Zr Wr).det = τ ^ n *
      (Matrix.updateRow (jmat T (xiV M xlow) (fun j => (ycol j : ℤ))) 0
        (resRow ycol τ T Zr Wr)).det := by
  have : blockN xlow ycol τ T Zr Wr = Matrix.diagonal (Fin.cons 1 (fun _ => τ)) *
      Matrix.updateRow (jmat T (xiV M xlow) (fun j => (ycol j : ℤ))) 0 (resRow ycol τ T Zr Wr) := by
    ext i j
    rw [Matrix.diagonal_mul]
    refine Fin.cases ?_ (fun i' => ?_) i
    · simp [blockN]
    · simp [blockN, jmat, xiV]
  rw [this, Matrix.det_mul, Matrix.det_diagonal]
  simp [Fin.prod_univ_succ]

theorem det_redMat_canon :
    ((redMat xlow ycol τ T Zr Wr).submatrix id
      ((ordRows xlow hx).trans (Equiv.sumComm _ _))).det =
      τ ^ n * (Matrix.updateRow (jmat T (xiV M xlow) (fun j => (ycol j : ℤ))) 0
        (resRow ycol τ T Zr Wr)).det := by
  classical
  have hB : (redMat xlow ycol τ T Zr Wr).submatrix (ordRows xlow hx).symm (Equiv.sumComm _ _) =
      Matrix.fromBlocks 1 (Matrix.of fun (l : LSet xlow) (j : Fin (n + 1)) =>
        (redMat xlow ycol τ T Zr Wr) ((ordRows xlow hx).symm (Sum.inl l)) (Sum.inl j)) 0
        (blockN xlow ycol τ T Zr Wr) := by
    ext r c
    rcases r with l | i <;> rcases c with l' | j
    · simp [Matrix.submatrix_apply, ordRows_symm_inl, redMat, Matrix.one_apply, Subtype.ext_iff]
    · simp [Matrix.submatrix_apply]
    · simp only [Matrix.submatrix_apply, Equiv.sumComm_apply, Sum.swap_inl, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply]
      refine Fin.cases ?_ (fun i' => ?_) i
      · simp [ordRows_symm_zero, redMat]
      · simp [ordRows_symm_succ, redMat]
        intro h; exact l'.2 ⟨i', h⟩
    · simp only [Matrix.submatrix_apply, Equiv.sumComm_apply, Sum.swap_inr, Matrix.fromBlocks_apply₂₂]
      refine Fin.cases ?_ (fun i' => ?_) i
      · simp [ordRows_symm_zero, redMat, blockN]
      · simp only [ordRows_symm_succ, redMat, blockN, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
          Fin.cases_succ, Tz_nat_sub]
        by_cases hh : ycol j ≤ xlow i' <;> simp [hh]
  have h2 : ((redMat xlow ycol τ T Zr Wr).submatrix id ((ordRows xlow hx).trans (Equiv.sumComm _ _))) =
      ((redMat xlow ycol τ T Zr Wr).submatrix (ordRows xlow hx).symm (Equiv.sumComm _ _)).submatrix (ordRows xlow hx) (ordRows xlow hx) := by
    ext r c; simp
  rw [h2, Matrix.det_submatrix_equiv_self, hB, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
    one_mul, det_blockN]

end Canon

section Final

variable (xlow : Fin n → Fin M) (hx : Function.Injective xlow) (ycol : Fin (n + 1) → Fin M)

/-- The residual row, as the coefficient of a series. -/
theorem resRow_eq (τ : K) (T Zr Wr : K⟦X⟧) (i : Fin (n + 1)) :
    resRow ycol τ T Zr Wr i =
      coeff (M - (ycol i : ℕ)) (Wr - C τ * (Zr * T) + C (τ * coeff 0 Zr) * T) := by
  have h := sum_fin_conv (Fin.last M) (Fin.castSucc (ycol i)) (fun m => coeff m Zr)
    (fun m => coeff m T)
  have hle : (Fin.castSucc (ycol i)) ≤ Fin.last M := Fin.le_last _
  simp only [hle, ↓reduceIte, Fin.val_last, Fin.val_castSucc] at h
  rw [← coeff_mul] at h
  rw [Fin.sum_univ_castSucc] at h
  simp only [Fin.val_castSucc, Fin.castSucc_le_castSucc_iff, Fin.val_last, Nat.sub_self,
    Fin.le_last, ↓reduceIte, Fin.castSucc_lt_last, Fin.le_def] at h
  simp only [resRow, map_add, map_sub, coeff_C_mul]
  have e : ∀ c : Fin M, (if (c : ℕ) ≤ M then (coeff (M - (c : ℕ))) Zr else 0) =
      coeff (M - (c : ℕ)) Zr := fun c => by simp [c.isLt.le]
  simp only [e] at h
  have hy : (ycol i : ℕ) ≤ M := (ycol i).isLt.le
  simp only [show (ycol i : ℕ) ≤ M from hy, le_refl, ↓reduceIte] at h
  linear_combination (-τ) * h

theorem det_leftFac (G Zr : K⟦X⟧) : (leftFac (M := M) G Zr).det = (coeff 0 G) ^ M := by
  rw [leftFac, Matrix.det_fromBlocks_zero₁₂, det_lowTri, Matrix.det_one, mul_one]

include hx in
/-- **The determinant of the ordinary rows.**  For every identification of the ordinary rows with
the ordinary columns there is a sign, depending on the index data alone, such that the determinant
is `G_0^M τ^n` times the determinant of the Jacobi--Trudi matrix of `V` in `T` with its top row
replaced by the residual row. -/
theorem det_ordMat (σ : (Fin M ⊕ Unit) ≃ (Fin (n + 1) ⊕ LSet xlow)) :
    ∃ ε : ℤˣ, ∀ (τ : K) (G T Zr Wr : K⟦X⟧),
      ((ordMat xlow ycol τ G T Zr Wr).submatrix id σ).det =
        (ε : K) * (coeff 0 G) ^ M * τ ^ n *
          (Matrix.updateRow (jmat T (xiV M xlow) (fun j => (ycol j : ℤ))) 0
            (fun i => coeff (M - (ycol i : ℕ))
              (Wr - C τ * (Zr * T) + C (τ * coeff 0 Zr) * T))).det := by
  classical
  let σ₀ := (ordRows xlow hx).trans (Equiv.sumComm _ _)
  refine ⟨Equiv.Perm.sign (σ.trans σ₀.symm), fun τ G T Zr Wr => ?_⟩
  have h1 : (ordMat xlow ycol τ G T Zr Wr).submatrix id σ =
      leftFac G Zr * (redMat xlow ycol τ T Zr Wr).submatrix id σ := by
    rw [ordMat_eq]; ext a b; simp [Matrix.mul_apply]
  have h2 : (redMat xlow ycol τ T Zr Wr).submatrix id σ =
      ((redMat xlow ycol τ T Zr Wr).submatrix id σ₀).submatrix id (σ.trans σ₀.symm) := by
    ext a b; simp
  rw [h1, Matrix.det_mul, h2, Matrix.det_permute', det_redMat_canon xlow hx ycol τ T Zr Wr,
    det_leftFac]
  have : (fun i => coeff (M - (ycol i : ℕ)) (Wr - C τ * (Zr * T) + C (τ * coeff 0 Zr) * T)) =
      resRow ycol τ T Zr Wr := funext fun i => (resRow_eq ycol τ T Zr Wr i).symm
  rw [this]
  ring

end Final

end StageB
end SkewRibbonRecognition
