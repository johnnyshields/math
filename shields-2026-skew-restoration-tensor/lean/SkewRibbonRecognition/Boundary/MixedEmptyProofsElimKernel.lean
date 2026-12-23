-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsElimKernel.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsElimKernel.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsElimKernel.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.MixedEmptyProofsElimActual

/-!
# The kernel identity of the cyclic annihilator

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "An empty upper over a mixed
inner" (`app:mixed-empty`, `rt:mixed-empty`), the paragraph "A cyclic translation with delay at
most two", the display `rt:mixed-cyclic-kernel`, in the components of the cyclic series ring: the
component at phase `b` of `H g` is `∑_c L_{bc}(u) g_c(u)`.

* `schur_mulVec`: a vector in the kernel of the fixed rows is acted on by the full matrix as by the
  Schur complement of the fixed block.
* `cycRow`: the component at phase `b` of `H g`, with `g` given by its fixed components, and its
  components at `t_0` and `s_0`.
* `cyclic_kernel`: a vector annihilated by the fixed rows and the carrier row has
  `g_s = -τ T g_t`, and the component of `H g` at any other phase `β` is `τ g_t Δ_β` with
  `Δ_β = W^β / τ - Z^β T`.  This is `T = -g_s / (τ g_t)`, `Δ_β = F_β / (τ g_t)`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries Matrix Finset

section Kernel

variable {K : Type*} [Field K] {q : ℕ}

/-- The Schur complement acts on a kernel vector as the full matrix does: eliminating the fixed
components of a vector in the left kernel of the fixed rows. -/
theorem schur_mulVec {R : Type*} [CommRing R] {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (D : Matrix ι ι R) (hD : IsUnit D.det) (Xm : Matrix ι (Fin 2) R)
    (Ym : Matrix κ ι R) (Zm : Matrix κ (Fin 2) R) (g : Fin 2 → R) (gC : ι → R)
    (h1 : D.mulVec gC + Xm.mulVec g = 0) :
    Ym.mulVec gC + Zm.mulVec g = (Zm - Ym * D⁻¹ * Xm).mulVec g := by
  have hgC : gC = -(D⁻¹.mulVec (Xm.mulVec g)) := by
    have : D⁻¹.mulVec (D.mulVec gC + Xm.mulVec g) = 0 := by rw [h1]; simp
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul D hD, Matrix.one_mulVec]
      at this
    exact eq_neg_of_add_eq_zero_left this
  rw [hgC, Matrix.sub_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [Matrix.mul_assoc]
  simp [sub_eq_add_neg, add_comm]

/-- The row functional of the cyclic annihilator: the component at phase `b` of `H g`, with `g`
given by its fixed components `gC`, and its components `gt`, `gs` at `t_0`, `s_0`. -/
noncomputable def cycRow (h : ℤ → K) (r : ℤ) (cph : Fin q → ℤ) (t0 s0 : ℤ) (gC : Fin q → K⟦X⟧)
    (gt gs : K⟦X⟧) (b : ℤ) : K⟦X⟧ :=
  ∑ j, Lser h r b (cph j) * gC j + Lser h r b t0 * gt + Lser h r b s0 * gs

/-- **The kernel identity `rt:mixed-cyclic-kernel`.**  A vector `(gC, gt, gs)` annihilated by the
fixed rows and the carrier row has `g_s = -τ T g_t`, and the component of `H g` at any other
phase `β` is `τ g_t Δ_β`, `Δ_β = W^β / τ - Z^β T`. -/
theorem cyclic_kernel (h : ℤ → K) (r : ℤ) (bph cph : Fin q → ℤ) (v t0 s0 β : ℤ)
    (hD : (constBlock h bph cph).det ≠ 0)
    (hG : coeff 0 (elimSchur h r bph cph v t0 s0 β 0 0 1) ≠ 0)
    (hA : coeff 0 (elimSchur h r bph cph v t0 s0 β 0 0 0) ≠ 0)
    (gC : Fin q → K⟦X⟧) (gt gs : K⟦X⟧)
    (hB : ∀ i, cycRow h r cph t0 s0 gC gt gs (bph i) = 0)
    (hv : cycRow h r cph t0 s0 gC gt gs v = 0) :
    gs = -(C (tauOf (elimSchur h r bph cph v t0 s0 β 0)) * tOf (elimSchur h r bph cph v t0 s0 β 0)) * gt ∧
      cycRow h r cph t0 s0 gC gt gs β =
        C (tauOf (elimSchur h r bph cph v t0 s0 β 0)) * gt *
          (C (tauOf (elimSchur h r bph cph v t0 s0 β 0))⁻¹ * elimSchur h r bph cph v t0 s0 β 0 1 0 -
            elimSchur h r bph cph v t0 s0 β 0 1 1 * tOf (elimSchur h r bph cph v t0 s0 β 0)) := by
  classical
  have hu : IsUnit (elimBlocks h r bph cph v t0 s0 β 0).1.det := by
    apply isUnit_det_of_constMat
    rw [constMat_elim]; exact IsUnit.mk0 _ hD
  set gvec : Fin 2 → K⟦X⟧ := ![gt, gs] with hgvec
  have h1 : (elimBlocks h r bph cph v t0 s0 β 0).1.mulVec gC +
      (elimBlocks h r bph cph v t0 s0 β 0).2.1.mulVec gvec = 0 := by
    funext i
    have := hB i
    simp only [cycRow] at this
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, elimBlocks, Lmat, Matrix.of_apply,
      Pi.zero_apply, Fin.sum_univ_two, hgvec, Matrix.cons_val_zero, Matrix.cons_val_one,
      pow_zero, one_mul, Nat.zero_eq, Pi.zero_apply]
    simpa [add_assoc] using this
  have hS : (elimBlocks h r bph cph v t0 s0 β 0).2.2.1.mulVec gC +
      (elimBlocks h r bph cph v t0 s0 β 0).2.2.2.mulVec gvec =
      (elimSchur h r bph cph v t0 s0 β 0).mulVec gvec :=
    schur_mulVec (κ := Fin 2) (elimBlocks h r bph cph v t0 s0 β 0).1 hu
    (elimBlocks h r bph cph v t0 s0 β 0).2.1 (elimBlocks h r bph cph v t0 s0 β 0).2.2.1
    (elimBlocks h r bph cph v t0 s0 β 0).2.2.2 gvec gC h1
  have hAT := tOf_spec (elimSchur h r bph cph v t0 s0 β 0) hG hA
  have hGne : elimSchur h r bph cph v t0 s0 β 0 0 1 ≠ 0 := fun h0 => hG (by simp [h0])
  have hτ : tauOf (elimSchur h r bph cph v t0 s0 β 0) ≠ 0 := div_ne_zero hA hG
  have hrow0 := congrFun hS 0
  have hrow1 := congrFun hS 1
  generalize elimSchur h r bph cph v t0 s0 β 0 = Sch at *
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, elimBlocks, Lmat, Matrix.of_apply,
    Fin.sum_univ_two, hgvec, Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero, one_mul] at hrow0 hrow1
  simp only [cycRow] at hv ⊢
  have hv' : Sch 0 0 * gt + Sch 0 1 * gs = 0 := by rw [← hrow0]; simpa [add_assoc] using hv
  have hgs : gs = -(C (tauOf Sch) * tOf Sch) * gt := by
    have : Sch 0 1 * (gs + C (tauOf Sch) * tOf Sch * gt) = 0 := by
      rw [hAT] at hv'; linear_combination hv'
    have := (mul_eq_zero.mp this).resolve_left hGne
    linear_combination this
  refine ⟨hgs, ?_⟩
  rw [show ∑ j, Lser h r β (cph j) * gC j + Lser h r β t0 * gt + Lser h r β s0 * gs =
      Sch 1 0 * gt + Sch 1 1 * gs by rw [← hrow1]; ring]
  rw [hgs]
  have hc : C (tauOf Sch) * C (tauOf Sch)⁻¹ = (1 : K⟦X⟧) := by
    rw [← map_mul, mul_inv_cancel₀ hτ, map_one]
  linear_combination (Sch 1 0 * gt) * (-hc)

end Kernel
end SkewRibbonRecognition
