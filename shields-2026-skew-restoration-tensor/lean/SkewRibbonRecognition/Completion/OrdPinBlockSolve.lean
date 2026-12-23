-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OrdPinBlockSolve.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OrdPinBlockSolve.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OrdPinBlockSolve.lean (dependency closure of the cell admission)
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Matrix.Block

/-!
# Solving a block-triangular system on its low block

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:first-response`: let `A` be an invertible
square matrix over a field and `R`, `C` sets of rows and columns of the same size such that `A i j = 0`
for `i ∈ R`, `j ∉ C`.  Then the `C`-components of a solution of `A g = b` are determined by the
`R × C` block of `A` and the `R`-components of `b`.

* `block_solve_eq`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix

variable {K : Type*} [Field K] {n : ℕ}

theorem block_det_ne_zero (A : Matrix (Fin n) (Fin n) K) (hA : A.det ≠ 0)
    (R C : Finset (Fin n)) (hcard : R.card = C.card)
    (hz : ∀ i ∈ R, ∀ j, j ∉ C → A i j = 0) :
    (Matrix.of fun (a b : Fin C.card) =>
      A (((R.equivFin.trans (finCongr hcard)).symm a : R) : Fin n)
        ((C.equivFin.symm b : C) : Fin n)).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨c, hc0, hc⟩ := (Matrix.exists_vecMul_eq_zero_iff (M := Matrix.of fun (a b : Fin C.card) =>
      A (((R.equivFin.trans (finCongr hcard)).symm a : R) : Fin n)
        ((C.equivFin.symm b : C) : Fin n))).2 hdet
  set eR : Fin C.card ≃ R := (R.equivFin.trans (finCongr hcard)).symm with heR
  set eC : Fin C.card ≃ C := C.equivFin.symm with heC
  let c' : Fin n → K := fun i => if h : i ∈ R then c (eR.symm ⟨i, h⟩) else 0
  have hc'0 : c' ≠ 0 := by
    intro h0
    apply hc0
    funext a
    have := congrFun h0 (eR a : Fin n)
    simpa [c', (eR a).2] using this
  apply hA
  rw [← Matrix.exists_vecMul_eq_zero_iff (M := A)]
  refine ⟨c', hc'0, ?_⟩
  funext j
  simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
  have hsupp : ∑ i : Fin n, c' i * A i j = ∑ i ∈ R, c' i * A i j := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
    simp [c', hi]
  rw [hsupp]
  by_cases hj : j ∈ C
  · have e := congrFun hc (eC.symm ⟨j, hj⟩)
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply] at e
    rw [← e]
    rw [← Finset.sum_coe_sort R]
    rw [← Equiv.sum_comp eR.symm.symm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [c']
  · refine Finset.sum_eq_zero fun i hi => ?_
    rw [hz i hi j hj, mul_zero]

theorem block_rowsum (A : Matrix (Fin n) (Fin n) K) (C : Finset (Fin n)) (i : Fin n)
    (hz : ∀ j, j ∉ C → A i j = 0) (g : Fin n → K) :
    (A *ᵥ g) i = ∑ b : Fin C.card, A i ((C.equivFin.symm b : C) : Fin n) *
      g ((C.equivFin.symm b : C) : Fin n) := by
  classical
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ C) (fun j _ hj => by rw [hz j hj, zero_mul]),
    ← Finset.sum_coe_sort C]
  exact (Equiv.sum_comp (C.equivFin.symm) (fun x : C => A i (x : Fin n) * g (x : Fin n))).symm

theorem block_solve_eq (A A' : Matrix (Fin n) (Fin n) K) (hA : A.det ≠ 0)
    (R C : Finset (Fin n)) (hcard : R.card = C.card)
    (hz : ∀ i ∈ R, ∀ j, j ∉ C → A i j = 0) (hz' : ∀ i ∈ R, ∀ j, j ∉ C → A' i j = 0)
    (hM : ∀ i ∈ R, ∀ j ∈ C, A' i j = A i j) (g g' b b' : Fin n → K)
    (hg : A *ᵥ g = b) (hg' : A' *ᵥ g' = b') (hb : ∀ i ∈ R, b' i = b i) :
    ∀ j ∈ C, g' j = g j := by
  classical
  have hdet := block_det_ne_zero A hA R C hcard hz
  set M := (Matrix.of fun (a b : Fin C.card) =>
      A (((R.equivFin.trans (finCongr hcard)).symm a : R) : Fin n)
        ((C.equivFin.symm b : C) : Fin n)) with hMdef
  set x : Fin C.card → K := fun a => g' ((C.equivFin.symm a : C) : Fin n) -
    g ((C.equivFin.symm a : C) : Fin n) with hx
  have hMx : M *ᵥ x = 0 := by
    funext a
    set i : Fin n := (((R.equivFin.trans (finCongr hcard)).symm a : R) : Fin n) with hi
    have hiR : i ∈ R := ((R.equivFin.trans (finCongr hcard)).symm a).2
    have e1 := block_rowsum A C i (hz i hiR) g
    have e2 := block_rowsum A' C i (hz' i hiR) g'
    rw [hg] at e1
    rw [hg'] at e2
    simp only [Matrix.mulVec, dotProduct, hMdef, Matrix.of_apply, hx, Pi.zero_apply]
    have : ∀ b : Fin C.card, A i ((C.equivFin.symm b : C) : Fin n) *
        (g' ((C.equivFin.symm b : C) : Fin n) - g ((C.equivFin.symm b : C) : Fin n)) =
        A' i ((C.equivFin.symm b : C) : Fin n) * g' ((C.equivFin.symm b : C) : Fin n) -
          A i ((C.equivFin.symm b : C) : Fin n) * g ((C.equivFin.symm b : C) : Fin n) := by
      intro b
      rw [← hM i hiR _ (C.equivFin.symm b).2]; ring
    rw [Finset.sum_congr rfl (fun b _ => this b), Finset.sum_sub_distrib, ← e1, ← e2, hb i hiR,
      sub_self]
  have hx0 : x = 0 := by
    by_contra hne
    exact hdet ((Matrix.exists_mulVec_eq_zero_iff (M := M)).1 ⟨x, hne, hMx⟩)
  intro j hj
  have := congrFun hx0 (C.equivFin ⟨j, hj⟩)
  simp only [hx, Equiv.symm_apply_apply, Pi.zero_apply] at this
  exact sub_eq_zero.1 this

end SkewRibbonRecognition
