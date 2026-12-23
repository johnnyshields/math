-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/CofactorDuality.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/CofactorDuality.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/CofactorDuality.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryMarkSolve
import SkewRibbonRecognition.Endpoints.BitsBetas

/-!
# The absent-slot duality from equal mark cofactors

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:endpoint-splice`), the step after the two complete mark
cofactor ratios are equated: `A_{w,0}(W) = A_{v,δ}(W)`.

Every mark cofactor `A_{x,y}(W)` at labels that both exist is nonzero (`keyedAdj_ne_zero`: the
cofactor is a Jacobi--Trudi determinant of two strictly decreasing lists with `ζ ≤ ξ`, because
deleting one row and one column of a connected profile keeps the lists interlaced), and the keyed
cofactor is zero at an absent label.  So an equality of two cofactors forces the same pattern of
existence on both.

* `keyedAdj_ne_zero`: `A_{x,y} ≠ 0` when `x` is a row and `y` a column of the profile.
* `keyedAdj_eq_zero_of_not_row`, `keyedAdj_eq_zero_of_not_col`: the zero extension.
* `row_iff_col_of_keyedAdj_eq`: `A_{w,0} = A_{v,δ}` with `v` a row gives `w ∈ X ↔ δ ∈ Y`.
* `mem_betaX_iff_mem_betaY_of_markCofactor_eq`: the same for a diagram `W`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing SkewRibbonRecognition.Comparison

variable {n : ℕ}

theorem val_succAbove_cases (c : Fin (n + 1)) (k : Fin n) :
    (c.succAbove k).val = k.val ∨ (c.succAbove k).val = k.val + 1 := by
  unfold Fin.succAbove
  split_ifs <;> simp

/-- Deleting a row and a column of a profile's Jacobi--Trudi matrix leaves interlaced lists. -/
theorem keyedAdj_minor_le (P : Profile n) (a b : Fin (n + 1)) (k : Fin n) :
    P.zeta (b.succAbove k) ≤ P.xi (a.succAbove k) := by
  have hz := P.zeta_strictAnti.antitone
  have hx : ∀ i, P.zeta i ≤ P.xi i := fun i => by
    have := P.xi_sub_zeta i
    have := P.r_pos i
    omega
  have hR := val_succAbove_cases a k
  have hC := val_succAbove_cases b k
  by_cases h : (a.succAbove k).val ≤ (b.succAbove k).val
  · exact (hz h).trans (hx _)
  · have hlt : (b.succAbove k).val < n := by omega
    have e : (a.succAbove k).val = (b.succAbove k).val + 1 := by omega
    have := P.zeta_le_xi_succ ⟨(b.succAbove k).val, hlt⟩
    have e1 : (⟨(b.succAbove k).val, hlt⟩ : Fin n).castSucc = b.succAbove k := Fin.ext rfl
    have e2 : (⟨(b.succAbove k).val, hlt⟩ : Fin n).succ = a.succAbove k := Fin.ext (by simp [e])
    rwa [e1, e2] at this

/-- **Every cofactor at existing labels is nonzero.** -/
theorem keyedAdj_ne_zero (P : Profile n) {x y : ℤ} (hx : ∃ i, P.xi i = x)
    (hy : ∃ j, P.zeta j = y) : keyedAdj P x y ≠ 0 := by
  classical
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  have hx' : ∃ i', P.xi i' = P.xi i := ⟨i, rfl⟩
  have hy' : ∃ j', P.zeta j' = P.zeta j := ⟨j, rfl⟩
  unfold keyedAdj
  rw [dite_eq_left hx', dite_eq_left hy']
  have e1 : hx'.choose = i := P.xi_strictAnti.injective hx'.choose_spec
  have e2 : hy'.choose = j := P.zeta_strictAnti.injective hy'.choose_spec
  rw [e1, e2, adjugate_fin_succ_eq_det_submatrix]
  refine mul_ne_zero (pow_ne_zero _ (by simp)) ?_
  have hm : ((jtMatrix P 0).submatrix i.succAbove j.succAbove) =
      SkewGluing.jtMatrix (fun k => P.xi (i.succAbove k)) (fun k => P.zeta (j.succAbove k)) := by
    ext a b
    simp [Comparison.jtMatrix, SkewGluing.jtMatrix]
  rw [hm]
  exact SkewGluing.det_jtMatrix_ne_zero
    (P.xi_strictAnti.comp_strictMono (Fin.strictMono_succAbove i))
    (P.zeta_strictAnti.comp_strictMono (Fin.strictMono_succAbove j))
    (fun k => keyedAdj_minor_le P i j k)

theorem keyedAdj_eq_zero_of_not_row (P : Profile n) {x y : ℤ} (hx : ¬ ∃ i, P.xi i = x) :
    keyedAdj P x y = 0 := by
  unfold keyedAdj; rw [dite_eq_right hx]

theorem keyedAdj_eq_zero_of_not_col (P : Profile n) {x y : ℤ} (hy : ¬ ∃ j, P.zeta j = y) :
    keyedAdj P x y = 0 := by
  classical
  unfold keyedAdj; split_ifs <;> rfl

/-- **The support equivalence.**  If `A_{w,0} = A_{v,δ}`, `v` is a row and `0` a column, then `w` is
a row exactly when `δ` is a column. -/
theorem row_iff_col_of_keyedAdj_eq (P : Profile n) {w v δ : ℤ} (hv : ∃ i, P.xi i = v)
    (h0 : ∃ j, P.zeta j = 0) (h : keyedAdj P w 0 = keyedAdj P v δ) :
    (∃ i, P.xi i = w) ↔ ∃ j, P.zeta j = δ := by
  constructor
  · intro hw
    by_contra hδ
    exact keyedAdj_ne_zero P hw h0 (h.trans (keyedAdj_eq_zero_of_not_col P hδ))
  · intro hδ
    by_contra hw
    exact keyedAdj_ne_zero P hv hδ (h.symm.trans (keyedAdj_eq_zero_of_not_row P hw))

/-- The support equivalence for a diagram: `A_{w,0}(W) = A_{v,δ}(W)` gives `w ∈ X_W ↔ δ ∈ Y_W`. -/
theorem mem_betaX_iff_mem_betaY_of_markCofactor_eq (W : Diagram) {w v δ : ℤ} (hv : v ∈ betaX W)
    (h0 : 0 ∈ betaY W) (h : markCofactor W w 0 = markCofactor W v δ) :
    w ∈ betaX W ↔ δ ∈ betaY W := by
  rw [Endpoints.mem_betaX_iff, Endpoints.mem_betaY_iff]
  exact row_iff_col_of_keyedAdj_eq _ (Endpoints.mem_betaX_iff.mp hv)
    (Endpoints.mem_betaY_iff.mp h0) h

end SkewRibbonRecognition
