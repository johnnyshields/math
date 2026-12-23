-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsFinalAnn.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsFinalAnn.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsFinalAnn.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.MixedEmptyProofsFinalReader
import SkewRibbonRecognition.Boundary.MixedEmptyProofsFinalEffect

/-!
# Existence of the cyclic annihilator

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "An empty upper over a mixed
inner" (`app:mixed-empty`, `rt:mixed-empty`), the paragraph "A cyclic translation with delay at
most two": the vector `g` annihilated by the fixed rows and the carrier row exists, with
`g_t = 1`, whenever the three constants are nonzero.

* `exists_annihilator`: components `(g_C, g_t, g_s)` with `g_t = 1` and `g_s = -τ T g_t` whose
  row functional `cycRow` vanishes at every fixed phase and at the carrier phase.  The remaining
  hypothesis of `subst_effect` is the invertibility of `G(z) = ∑_c z^c g_c(z^r)`, the Cramer pivot
  at the phase zero.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries Matrix Finset

section Ann

variable {K : Type*} [Field K] {q : ℕ}

theorem exists_annihilator (h : ℤ → K) (r : ℤ) (bph cph : Fin q → ℤ) (v t0 s0 β : ℤ)
    (hD : (constBlock h bph cph).det ≠ 0)
    (hG : coeff 0 (elimSchur h r bph cph v t0 s0 β 0 0 1) ≠ 0)
    (hA : coeff 0 (elimSchur h r bph cph v t0 s0 β 0 0 0) ≠ 0) :
    ∃ (gC : Fin q → K⟦X⟧) (gt gs : K⟦X⟧), gt = 1 ∧
      (∀ i, cycRow h r cph t0 s0 gC gt gs (bph i) = 0) ∧ cycRow h r cph t0 s0 gC gt gs v = 0 := by
  classical
  have hu : IsUnit (elimBlocks h r bph cph v t0 s0 β 0).1.det := by
    apply isUnit_det_of_constMat
    rw [constMat_elim]; exact IsUnit.mk0 _ hD
  have hAT := tOf_spec (elimSchur h r bph cph v t0 s0 β 0) hG hA
  set gs : K⟦X⟧ := -(C (tauOf (elimSchur h r bph cph v t0 s0 β 0)) *
    tOf (elimSchur h r bph cph v t0 s0 β 0)) with hgs
  set gvec : Fin 2 → K⟦X⟧ := ![1, gs] with hgvec
  set gC : Fin q → K⟦X⟧ := -((elimBlocks h r bph cph v t0 s0 β 0).1⁻¹.mulVec
    ((elimBlocks h r bph cph v t0 s0 β 0).2.1.mulVec gvec)) with hgC
  have h1 : (elimBlocks h r bph cph v t0 s0 β 0).1.mulVec gC +
      (elimBlocks h r bph cph v t0 s0 β 0).2.1.mulVec gvec = 0 := by
    rw [hgC, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu,
      Matrix.one_mulVec, neg_add_cancel]
  have hS : (elimBlocks h r bph cph v t0 s0 β 0).2.2.1.mulVec gC +
      (elimBlocks h r bph cph v t0 s0 β 0).2.2.2.mulVec gvec =
      (elimSchur h r bph cph v t0 s0 β 0).mulVec gvec :=
    schur_mulVec (κ := Fin 2) (elimBlocks h r bph cph v t0 s0 β 0).1 hu
    (elimBlocks h r bph cph v t0 s0 β 0).2.1 (elimBlocks h r bph cph v t0 s0 β 0).2.2.1
    (elimBlocks h r bph cph v t0 s0 β 0).2.2.2 gvec gC h1
  refine ⟨gC, 1, gs, rfl, fun i => ?_, ?_⟩
  · have := congrFun h1 i
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, elimBlocks, Lmat, Matrix.of_apply,
      Pi.zero_apply, Fin.sum_univ_two, hgvec, Matrix.cons_val_zero, Matrix.cons_val_one,
      pow_zero, one_mul] at this
    simpa [cycRow, add_assoc] using this
  · have hrow0 := congrFun hS 0
    generalize elimSchur h r bph cph v t0 s0 β 0 = Sch at *
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, elimBlocks, Lmat, Matrix.of_apply,
      Fin.sum_univ_two, hgvec, Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero, one_mul]
      at hrow0
    have h0 : Sch 0 0 * 1 + Sch 0 1 * gs = 0 := by
      rw [hgs, hAT]; ring
    simp only [cycRow]
    have e : ∑ j, Lser h r v (cph j) * gC j + Lser h r v t0 * 1 + Lser h r v s0 * gs =
        Sch 0 0 * 1 + Sch 0 1 * gs := by
      simpa [add_assoc] using hrow0
    rw [e]; exact h0

end Ann

end SkewRibbonRecognition
