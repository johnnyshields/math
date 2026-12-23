-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/CoframeLabelled.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/CoframeLabelled.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/CoframeLabelled.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.CoframeOfFull
import SkewRibbonRecognition.Cofaces.AdjugatePerm
import SkewRibbonRecognition.Cofaces.MixedZReplacement

/-!
# The coframes of a diagram from a labelled column order

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation`: the Jacobi–Trudi
matrix of a diagram with its columns listed in any order `c` (a permutation of the sorted columns)
has adjugate entries equal to those of the sorted matrix up to one global unit, so the right and
left coframes of the diagram are normalized entries of the first column and the last row of the
adjugate of the labelled matrix.

* `exists_equiv_of_col_labels`: a relabelling of the columns is a permutation of the indices.
* `coframeVecOf_label`, `leftVecOf_label`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap

variable {L : Type*} [Field L] {n : ℕ}

/-- Labels that are an injective relabelling of the sorted columns come from a permutation. -/
theorem exists_equiv_of_col_labels {m : ℕ} (ζ c : Fin m → ℤ) (hc : Function.Injective c)
    (hmem : ∀ j, ∃ i, ζ i = c j) : ∃ e : Fin m ≃ Fin m, ∀ j, ζ (e j) = c j := by
  choose f hf using hmem
  have hinj : Function.Injective f := fun a b hab => hc (by rw [← hf a, ← hf b, hab])
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), hf⟩

/-- **The right coframe from a labelled column order.** -/
theorem coframeVecOf_label (h : ℕ → L) (D : BetaDiagram (n + 1)) (c : Fin (n + 1) → ℤ)
    (hc : Function.Injective c) (hmem : ∀ j, ∃ i, D.col i = c j)
    (hT : IsUnit (properMatrixOf h D).det) (j : Fin n) :
    ∃ e : Fin (n + 1) ≃ Fin (n + 1), (∀ k, D.col (e k) = c k) ∧
      (jtLab (letterOf h) D.row c).adjugate (e.symm (Fin.last n)) 0 ≠ 0 ∧
      coframeVecOf h D j =
        (jtLab (letterOf h) D.row c).adjugate (e.symm j.castSucc) 0 /
          (jtLab (letterOf h) D.row c).adjugate (e.symm (Fin.last n)) 0 := by
  obtain ⟨e, he⟩ := exists_equiv_of_col_labels D.col c hc hmem
  have hM : jtLab (letterOf h) D.row c = (fullMatrixOf h D).submatrix id e := by
    ext i k
    simp [jtLab, fullMatrixOf, he]
  obtain ⟨ε, hε, hadj⟩ := adjugate_submatrix_id_equiv (fullMatrixOf h D) e
  have hw : (fullMatrixOf h D).adjugate (Fin.last n) 0 ≠ 0 := by
    rw [adjugate_last_zero, properOf_fullMatrixOf]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hT.ne_zero
  refine ⟨e, he, ?_, ?_⟩
  · rw [hM, hadj, e.apply_symm_apply]; exact mul_ne_zero hε hw
  rw [hM, hadj, hadj, e.apply_symm_apply, e.apply_symm_apply, coframeVecOf_eq_adjugate h D hT j,
    mul_div_mul_left _ _ hε]

/-- **The left coframe from a labelled column order.** -/
theorem leftVecOf_label (h : ℕ → L) (D : BetaDiagram (n + 1)) (c : Fin (n + 1) → ℤ)
    (hc : Function.Injective c) (hmem : ∀ j, ∃ i, D.col i = c j)
    (hT : IsUnit (properMatrixOf h D).det) (i : Fin n) :
    ∃ e : Fin (n + 1) ≃ Fin (n + 1), (∀ k, D.col (e k) = c k) ∧
      (jtLab (letterOf h) D.row c).adjugate (e.symm (Fin.last n)) 0 ≠ 0 ∧
      leftVecOf h D i =
        (jtLab (letterOf h) D.row c).adjugate (e.symm (Fin.last n)) i.succ /
          (jtLab (letterOf h) D.row c).adjugate (e.symm (Fin.last n)) 0 := by
  obtain ⟨e, he⟩ := exists_equiv_of_col_labels D.col c hc hmem
  have hM : jtLab (letterOf h) D.row c = (fullMatrixOf h D).submatrix id e := by
    ext i k
    simp [jtLab, fullMatrixOf, he]
  obtain ⟨ε, hε, hadj⟩ := adjugate_submatrix_id_equiv (fullMatrixOf h D) e
  have hw : (fullMatrixOf h D).adjugate (Fin.last n) 0 ≠ 0 := by
    rw [adjugate_last_zero, properOf_fullMatrixOf]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hT.ne_zero
  refine ⟨e, he, ?_, ?_⟩
  · rw [hM, hadj, e.apply_symm_apply]; exact mul_ne_zero hε hw
  rw [hM, hadj, hadj, e.apply_symm_apply, leftVecOf_eq_adjugate h D hT i, mul_div_mul_left _ _ hε]

end SkewRibbonRecognition
