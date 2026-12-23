/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/Pair20Admit.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.Pair20Paired
import SkewRestorationClock.Cell.Pair20MateGram
import SkewRestorationClock.Cell.AdmitProfile

/-!
# The admission test at the cell of the `N = 20` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:admit-test`, `prop:admission`).

The cell `K` of the pair (`pairCell`, the component `[6, 11]`, `p = 3`, `w = 2`) has
`H_K(2) = 1` and the cuts of its proper board at `3`.  Its heads `N_0`, `N_p` are explicit
(`cellKexp_D`): rows `1`, `2` of `N_0 - N_p` are `h₁⁻¹ ρ` and `h₂ h₁⁻² ρ`, so the operator condition
`π (A - T)|_{R_0} = 0` of `lem:admit-test` holds (`pairCell_hop`), and
`admitsLegalMark_of_heights` gives `AdmitsLegalMark 3 2 pairCell.cells` (`pairCell_admits`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words Matrix PowerSeries MvPolynomial

theorem Dm_row1 {F : Type*} [Field F] (a b : F) (ha : a ≠ 0) (x : Fin 3 → F) :
    (Dm a b *ᵥ x) 1 = a⁻¹ * (rhoV a b ⬝ᵥ x) := by
  simp [Dm, rhoV, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  field_simp

theorem Dm_row2 {F : Type*} [Field F] (a b : F) (ha : a ≠ 0) (x : Fin 3 → F) :
    (Dm a b *ᵥ x) 2 = b / a ^ 2 * (rhoV a b ⬝ᵥ x) := by
  simp [Dm, rhoV, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  field_simp

/-- **The operator condition at a cell board of the pair.** -/
theorem cell_hop {K : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField}
    (hY : IsPaddedInverse (mulMat 5 jtSeries) K pairC13 pairI23) (hc : IsCut K 3) :
    ∀ x, rhoRow 2 (boardW 5 K jtSeries) ⬝ᵥ x = 0 →
      InKe 2 ((cellN0 K - cellNp K) *ᵥ x) := by
  have hKe : K = cellKexp := cellK_entries hY
  subst hKe
  have ha : coeff 1 jtSeries ≠ (0 : LambdaField) := coeff_jtSeries_ne_zero 1
  obtain ⟨w0, w1, w2⟩ := cellKexp_W_coeff
  have hρ : rhoRow 2 (boardW 5 cellKexp jtSeries) =
      rhoV (coeff 1 jtSeries) (coeff 2 jtSeries) := by
    funext j
    fin_cases j <;> simp [rhoRow, rhoV, w0, w1, w2] <;> field_simp <;> ring
  have hD : cellN0 cellKexp - cellNp cellKexp = Dm (coeff 1 jtSeries) (coeff 2 jtSeries) :=
    cellKexp_D hc
  intro x hx
  rw [hρ] at hx
  rw [hD]
  have r1 := Dm_row1 (coeff 1 jtSeries) (coeff 2 jtSeries) ha x
  have r2 := Dm_row2 (coeff 1 jtSeries) (coeff 2 jtSeries) ha x
  rw [hx, mul_zero] at r1 r2
  refine ⟨(Dm (coeff 1 jtSeries) (coeff 2 jtSeries) *ᵥ x) 0, ?_⟩
  funext i
  fin_cases i
  · simp [e0]
  · simpa [e0] using r1
  · simpa [e0] using r2

theorem pairCell_heights : heightB pairCell.cells 2 = 1 := by
  have hb : 11 < Prof.span pairMate := by rw [pairMate_span]; norm_num
  obtain ⟨-, h9, -⟩ := pairMate_hAt
  have := pairMate_height 8 (by norm_num)
  have hh := heightB_compProfile pairMate pairMate_comp1 hb (j := 2) (by norm_num)
  change heightB (compProfile pairMate_comp1).cells 2 = 1
  rw [hh]; norm_num; omega

/-- **`π (A - T)|_{R_0} = 0` for the cell of the `N = 20` pair.** -/
theorem pairCell_hop : ∀ x, rhoRow 2 (boardW (Prof.span pairCell)
      (Prof.properPaddedInverse pairCell) jtSeries) ⬝ᵥ x = 0 →
    InKe 2 ((headA (Prof.span pairCell) 2 (Prof.properPaddedInverse pairCell) jtSeries -
      headT (Prof.span pairCell) 2 3 (Prof.properPaddedInverse pairCell) jtSeries) *ᵥ x) := by
  obtain ⟨O, -⟩ := pairMate_profileOcc
  obtain ⟨LY, CY, IY, h⟩ := pairG_childBoard_exists O O.r_pos
  obtain ⟨e1, e2⟩ := pairG_childSel O O.r_pos h
  have hY : IsPaddedInverse (mulMat 5 jtSeries) LY pairC13 pairI23 := by
    have := h.1
    rw [e1, e2] at this
    exact this
  have key : ∀ (m : ℕ) (hm : Prof.span pairCell = m)
      (K : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField),
      K = (hm ▸ Prof.properPaddedInverse pairCell :
        Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) →
      (∀ x, rhoRow 2 (boardW m K jtSeries) ⬝ᵥ x = 0 →
        InKe 2 ((Operators.blk (projOp m K jtSeries) 0 0 (2 + 1) -
          Operators.blk (projOp m K jtSeries) 3 3 (2 + 1)) *ᵥ x)) →
      ∀ x, rhoRow 2 (boardW (Prof.span pairCell) (Prof.properPaddedInverse pairCell)
          jtSeries) ⬝ᵥ x = 0 →
        InKe 2 ((Operators.blk (projOp (Prof.span pairCell)
            (Prof.properPaddedInverse pairCell) jtSeries) 0 0 (2 + 1) -
          Operators.blk (projOp (Prof.span pairCell)
            (Prof.properPaddedInverse pairCell) jtSeries) 3 3 (2 + 1)) *ᵥ x) := by
    intro m hm
    subst hm
    intro K hK H
    subst hK
    exact H
  exact key 5 pairCell_span LY (pairG_child_eq_cell O O.r_pos h)
    (cell_hop hY (pairG_childCuts O O.r_pos h))

/-- **The conclusion of `prop:admission` at the cell of the `N = 20` pair**, from the admission
test (`p = 3`, `w = 2`). -/
theorem pairCell_admits : AdmitsLegalMark 3 2 pairCell.cells :=
  admitsLegalMark_of_heights pairCell (by norm_num) (by norm_num) pairCell.isConnectedSkew_cells
    pairCell_span pairCell_heights pairCell_heights pairCell_hop

end SkewRestorationClock.Cell
