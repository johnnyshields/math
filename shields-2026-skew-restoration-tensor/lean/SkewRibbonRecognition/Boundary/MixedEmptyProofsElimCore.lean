-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsElimCore.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsElimCore.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsElimCore.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.MixedEmptyProofsElimOrd

/-!
# The fixed-block elimination of the virtual source matrix

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "An empty upper over a mixed
inner" (`app:mixed-empty`, `rt:mixed-empty`), the paragraph "Complete fixed-block elimination":
the determinant of a matrix whose fixed block is the truncation of a causal symbol matrix `D`,
with carrier rows, one replaced row, the returned columns of `V` and the missing copies as the
remaining rows and columns.

* `det_toep`: the determinant of the `k`-copy truncation is the `k`-th power of the constant
  determinant.
* `schurOf`, `tauOf`, `tOf`: the series Schur complement `(A, G, W, Z)`, `τ = A_0 / G_0` and
  `T = A / (τ G)`.
* `det_elim_core`: the determinant is a sign times `(det D_0)^{M+1} G_0^M τ^n` times the
  Jacobi--Trudi determinant of `V` in `T` with its top row replaced by the residual row
  `[u^{M-y}] (W - τ Z T + τ Z_0 T)`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries Matrix Finset

section DetToep

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem toep_blockTriangular (k : ℕ) (D : Matrix ι ι R⟦X⟧) :
    (toep k D).BlockTriangular (fun p => OrderDual.toDual p.2) := by
  intro p q hpq
  rw [toep_apply]
  have : ¬ (q.2 ≤ p.2) := by
    intro h
    exact absurd hpq (not_lt.2 (by simpa using h))
  simp [this]

/-- **The determinant of a truncation** is the power of the constant determinant. -/
theorem det_toep (k : ℕ) (D : Matrix ι ι R⟦X⟧) :
    (toep k D).det = (constMat D).det ^ k := by
  classical
  rw [(toep_blockTriangular k D).det_fintype]
  have hblock : ∀ a : (Fin k)ᵒᵈ, (Matrix.toSquareBlock (toep k D)
      (fun p => OrderDual.toDual p.2) a).det = (constMat D).det := by
    intro a
    let e : {p : ι × Fin k // OrderDual.toDual p.2 = a} ≃ ι :=
      { toFun := fun p => p.1.1
        invFun := fun i => ⟨(i, OrderDual.ofDual a), by simp⟩
        left_inv := fun p => by
          apply Subtype.ext
          have h2 : OrderDual.ofDual a = p.1.2 := (congrArg OrderDual.ofDual p.2).symm
          show (p.1.1, OrderDual.ofDual a) = p.1
          rw [h2]
        right_inv := fun i => rfl }
    rw [← Matrix.det_submatrix_equiv_self e.symm]
    congr 1
    ext i j
    simp only [Matrix.toSquareBlock_def, Matrix.submatrix_apply, toep_apply, constMat, Matrix.map_apply]
    show toep k D (i, OrderDual.ofDual a) (j, OrderDual.ofDual a) = constantCoeff (D i j)
    rw [toep_apply]
    simp [coeff_zero_eq_constantCoeff]
  simp only [hblock, Finset.prod_const, Finset.card_univ, Fintype.card_orderDual, Fintype.card_fin]

end DetToep
section Core

variable {K : Type*} [Field K] {M n : ℕ}

/-- The copy index of an ordinary row: the carrier phase at copy `k`, the replaced row at the
last copy. -/
def erow (M : ℕ) : (Fin M ⊕ Unit) → Fin 2 × Fin (M + 1) :=
  Sum.elim (fun k => (0, k.castSucc)) (fun _ => (1, Fin.last M))

/-- The copy index of an ordinary column: a returned column of `V`, or a missing copy. -/
def fcol (xlow : Fin n → Fin M) (ycol : Fin (n + 1) → Fin M) :
    (Fin (n + 1) ⊕ LSet xlow) → Fin 2 × Fin (M + 1) :=
  Sum.elim (fun i => (0, (ycol i).castSucc)) (fun l => (1, l.1.castSucc))

theorem toep_ord (xlow : Fin n → Fin M) (ycol : Fin (n + 1) → Fin M) (Sch : Matrix (Fin 2) (Fin 2) K⟦X⟧)
    (τ : K) (T : K⟦X⟧) (hAT : Sch 0 0 = C τ * Sch 0 1 * T) :
    (toep (M + 1) Sch).submatrix (erow M) (fcol xlow ycol) =
      ordMat xlow ycol τ (Sch 0 1) T (Sch 1 1) (Sch 1 0) := by
  ext r c
  rcases r with k | _ <;> rcases c with i | l
  · simp only [Matrix.submatrix_apply, erow, fcol, ordMat, toep_apply, Matrix.of_apply, Sum.elim_inl]
    simp only [Fin.castSucc_le_castSucc_iff, Fin.val_castSucc, hAT]
  · simp only [Matrix.submatrix_apply, erow, fcol, ordMat, toep_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    simp only [Fin.castSucc_le_castSucc_iff, Fin.val_castSucc]
  · simp only [Matrix.submatrix_apply, erow, fcol, ordMat, toep_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    simp only [Fin.le_last, ↓reduceIte, Fin.val_last, Fin.val_castSucc]
  · simp only [Matrix.submatrix_apply, erow, fcol, ordMat, toep_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    simp only [Fin.le_last, ↓reduceIte, Fin.val_last, Fin.val_castSucc]

/-- The returned scalar `τ = A_0 / G_0` of a Schur complement. -/
noncomputable def tauOf (Sch : Matrix (Fin 2) (Fin 2) K⟦X⟧) : K :=
  coeff 0 (Sch 0 0) / coeff 0 (Sch 0 1)

/-- The normalized series `T = A / (τ G)` of a Schur complement. -/
noncomputable def tOf (Sch : Matrix (Fin 2) (Fin 2) K⟦X⟧) : K⟦X⟧ :=
  Sch 0 0 * (C (tauOf Sch) * Sch 0 1)⁻¹

theorem tOf_spec (Sch : Matrix (Fin 2) (Fin 2) K⟦X⟧) (hG : coeff 0 (Sch 0 1) ≠ 0)
    (hA : coeff 0 (Sch 0 0) ≠ 0) :
    Sch 0 0 = C (tauOf Sch) * Sch 0 1 * tOf Sch := by
  have hτ : tauOf Sch ≠ 0 := div_ne_zero hA hG
  have hc : constantCoeff (C (tauOf Sch) * Sch 0 1) ≠ 0 := by
    rw [map_mul, constantCoeff_C]
    exact mul_ne_zero hτ (by simpa [coeff_zero_eq_constantCoeff] using hG)
  have h := PowerSeries.mul_inv_cancel _ hc
  rw [tOf]
  linear_combination (-(Sch 0 0)) * h

/-- The series Schur complement of the fixed block. -/
noncomputable def schurOf {q : ℕ} (D : Matrix (Fin q) (Fin q) K⟦X⟧) (Xm : Matrix (Fin q) (Fin 2) K⟦X⟧)
    (Ym : Matrix (Fin 2) (Fin q) K⟦X⟧) (Zm : Matrix (Fin 2) (Fin 2) K⟦X⟧) :
    Matrix (Fin 2) (Fin 2) K⟦X⟧ := Zm - Ym * D⁻¹ * Xm

/-- **The fixed-block elimination.**  A matrix whose fixed block is the `M + 1`-copy truncation
of `D`, with ordinary rows the carrier copies `k < M` and one replaced row, and ordinary columns
the returned columns of `V` and the missing copies, has determinant
`ε (det D_0)^{M+1} G_0^M τ^n` times the Jacobi--Trudi determinant of `V` in `T` with its top row
replaced by the residual row. -/
theorem det_elim_core {q : ℕ} (xlow : Fin n → Fin M) (hx : Function.Injective xlow)
    (ycol : Fin (n + 1) → Fin M) (σ : (Fin M ⊕ Unit) ≃ (Fin (n + 1) ⊕ LSet xlow)) :
    ∃ ε : ℤˣ, ∀ (D : Matrix (Fin q) (Fin q) K⟦X⟧) (hD : IsUnit (constMat D).det)
      (Xm : Matrix (Fin q) (Fin 2) K⟦X⟧) (Ym : Matrix (Fin 2) (Fin q) K⟦X⟧)
      (Zm : Matrix (Fin 2) (Fin 2) K⟦X⟧)
      (_ : coeff 0 (schurOf D Xm Ym Zm 0 1) ≠ 0) (_ : coeff 0 (schurOf D Xm Ym Zm 0 0) ≠ 0),
      (Matrix.fromBlocks (toep (M + 1) D) ((toep (M + 1) Xm).submatrix id (fcol xlow ycol ∘ σ))
        ((toep (M + 1) Ym).submatrix (erow M) id)
        ((toep (M + 1) Zm).submatrix (erow M) (fcol xlow ycol ∘ σ))).det =
      (ε : K) * (constMat D).det ^ (M + 1) * (coeff 0 (schurOf D Xm Ym Zm 0 1)) ^ M *
        (tauOf (schurOf D Xm Ym Zm)) ^ n *
        (Matrix.updateRow (jmat (tOf (schurOf D Xm Ym Zm)) (xiV M xlow) (fun j => (ycol j : ℤ))) 0
          (fun i => coeff (M - (ycol i : ℕ))
            (schurOf D Xm Ym Zm 1 0 - C (tauOf (schurOf D Xm Ym Zm)) *
              (schurOf D Xm Ym Zm 1 1 * tOf (schurOf D Xm Ym Zm)) +
              C (tauOf (schurOf D Xm Ym Zm) * coeff 0 (schurOf D Xm Ym Zm 1 1)) *
                tOf (schurOf D Xm Ym Zm)))).det := by
  classical
  obtain ⟨ε, hε⟩ := det_ordMat (K := K) xlow hx ycol σ
  refine ⟨ε, fun D hD Xm Ym Zm hG hA => ?_⟩
  rw [det_toep_schur (M + 1) D hD Xm Ym Zm (erow M) (fcol xlow ycol ∘ σ), det_toep]
  have h1 : (toep (M + 1) (Zm - Ym * D⁻¹ * Xm)).submatrix (erow M) (fcol xlow ycol ∘ σ) =
      ((toep (M + 1) (schurOf D Xm Ym Zm)).submatrix (erow M) (fcol xlow ycol)).submatrix id σ := by
    ext a b; rfl
  have hAT := tOf_spec (schurOf D Xm Ym Zm) hG hA
  rw [h1, toep_ord xlow ycol _ _ _ hAT, hε]
  ring

end Core


end SkewRibbonRecognition
