-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/ContactEval.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Contacts.Leading.Unconditional
import SkewCoframeRigidity.Coframe.Defs

/-!
# The evaluation of the coherent letters at the contact generators

Supports `prop:empty-exit` in `shields-2026-skew-ribbon-period.tex` (`app:empty`), the case
`μ = 1`: the contact data of `thm:contact-rigidity` live over `h_0 = ν`, `h_k = hr k`, and the
endpoint coframes of `SkewCoframeRigidity` are defined for an arbitrary letter sequence.  This file
identifies the two: for `hr` vanishing on negative indices, `letterOf` of the letter sequence
`k ↦ hSeries hr k` is `hSeries hr` on every integer, and the proper matrix and top vector of a beta
diagram evaluate to `hSeries hr (row - col)`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open HahnSeries SkewCoframeRigidity.Coframe SkewCofactorIndependence

/-- The letter sequence of the contact generators. -/
noncomputable def hLetters (hr : ℤ → ℝ) : ℕ → HahnSeries ℤ ℝ := fun k => Contacts.hSeries hr k

theorem letterOf_hLetters {hr : ℤ → ℝ} (hneg : ∀ k < 0, hr k = 0) (k : ℤ) :
    letterOf (hLetters hr) k = Contacts.hSeries hr k := by
  unfold letterOf hLetters
  by_cases hk : k < 0
  · rw [if_pos hk]
    have hk0 : k ≠ 0 := by omega
    simp [Contacts.hSeries, hk0, hneg k hk]
  · rw [if_neg hk]
    congr 1
    omega

theorem properMatrixOf_hLetters {hr : ℤ → ℝ} (hneg : ∀ k < 0, hr k = 0) {n : ℕ}
    (D : BetaDiagram (n + 1)) (i j : Fin n) :
    properMatrixOf (hLetters hr) D i j = Contacts.hSeries hr (D.row i.succ - D.col j.castSucc) := by
  simp [properMatrixOf, letterOf_hLetters hneg]

theorem topVecOf_hLetters {hr : ℤ → ℝ} (hneg : ∀ k < 0, hr k = 0) {n : ℕ}
    (D : BetaDiagram (n + 1)) (i : Fin n) :
    topVecOf (hLetters hr) D i = Contacts.hSeries hr (D.row i.succ - D.col (Fin.last n)) := by
  simp [topVecOf, letterOf_hLetters hneg]

/-- **Row equations of the right coframe.**  When the proper matrix is invertible, the coframe
vector solves `T G + top = 0`: for every row below the top, the coherent letters of the row against
the columns, weighted by the coframe with `1` at the last column, sum to zero. -/
theorem coframe_row_eq {L : Type*} [Field L] (h : ℕ → L) {n : ℕ} (D : BetaDiagram (n + 1))
    (hT : (properMatrixOf h D).det ≠ 0) (i : Fin n) :
    ∑ j : Fin n, letterOf h (D.row i.succ - D.col j.castSucc) * coframeVecOf h D j +
      letterOf h (D.row i.succ - D.col (Fin.last n)) = 0 := by
  have hu : IsUnit (properMatrixOf h D).det := hT.isUnit
  have h1 : Matrix.mulVec (properMatrixOf h D) (coframeVecOf h D) = -(topVecOf h D) := by
    unfold coframeVecOf
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have h2 := congrFun h1 i
  simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, properMatrixOf, Matrix.of_apply,
    topVecOf] at h2
  rw [← sub_eq_zero] at h2
  rw [← h2]; ring

/-- The contact vector of the right coframe on the column labels of `D`: the coframe entry at each
interior column beta, `1` at the last column beta, zero elsewhere. -/
noncomputable def rightContactVec (h : ℕ → HahnSeries ℤ ℝ) {n : ℕ} (D : BetaDiagram (n + 1)) :
    ℤ → HahnSeries ℤ ℝ := by
  classical
  exact fun y =>
    if y = D.col (Fin.last n) then 1
    else if hy : ∃ j : Fin n, D.col j.castSucc = y then coframeVecOf h D hy.choose else 0

theorem rightContactVec_last (h : ℕ → HahnSeries ℤ ℝ) {n : ℕ} (D : BetaDiagram (n + 1)) :
    rightContactVec h D (D.col (Fin.last n)) = 1 := by
  simp [rightContactVec]

theorem rightContactVec_castSucc (h : ℕ → HahnSeries ℤ ℝ) {n : ℕ} (D : BetaDiagram (n + 1))
    (j : Fin n) : rightContactVec h D (D.col j.castSucc) = coframeVecOf h D j := by
  classical
  have hne : D.col j.castSucc ≠ D.col (Fin.last n) :=
    (D.col_strictAnti (Fin.castSucc_lt_last j)).ne'
  have hex : ∃ j' : Fin n, D.col j'.castSucc = D.col j.castSucc := ⟨j, rfl⟩
  simp only [rightContactVec, if_neg hne, dif_pos hex]
  have := hex.choose_spec
  have hj : hex.choose = j := by
    have := D.col_strictAnti.injective this
    exact Fin.castSucc_injective _ this
  rw [hj]

/-- **Row equations as the contact condition.**  For a beta diagram with invertible proper matrix,
the right contact vector satisfies `rightImage = 0` at every row beta below the top. -/
theorem rightContactVec_row (h : ℕ → HahnSeries ℤ ℝ) {n : ℕ} (D : BetaDiagram (n + 1))
    (hT : (properMatrixOf h D).det ≠ 0) (i : Fin n) :
    Contacts.rightImage (fun k => letterOf h k) (Finset.univ.image D.col)
      (rightContactVec h D) (D.row i.succ) = 0 := by
  classical
  unfold Contacts.rightImage
  rw [Finset.sum_image (fun a _ b _ hab => D.col_strictAnti.injective hab), Fin.sum_univ_castSucc]
  simp only [rightContactVec_castSucc, rightContactVec_last, mul_one]
  exact coframe_row_eq h D hT i

/-- The right contact vector is supported on the column betas. -/
theorem rightContactVec_supp (h : ℕ → HahnSeries ℤ ℝ) {n : ℕ} (D : BetaDiagram (n + 1)) (y : ℤ)
    (hy : y ∉ Finset.univ.image D.col) : rightContactVec h D y = 0 := by
  classical
  have h1 : y ≠ D.col (Fin.last n) := fun e => hy (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, e.symm⟩)
  have h2 : ¬ ∃ j : Fin n, D.col j.castSucc = y := fun ⟨j, hj⟩ =>
    hy (Finset.mem_image.mpr ⟨j.castSucc, Finset.mem_univ _, hj⟩)
  simp [rightContactVec, h1, h2]

/-- The first row of the coherent matrix against the interior columns. -/
def topRowOf {L : Type*} [Zero L] (h : ℕ → L) {n : ℕ} (D : BetaDiagram (n + 1)) : Fin n → L :=
  fun j => letterOf h (D.row 0 - D.col j.castSucc)

/-- The left coframe on the rows below the top: `u = -(v T⁻¹)`, `v` the top row. -/
noncomputable def leftCoframeVecOf {L : Type*} [Field L] (h : ℕ → L) {n : ℕ}
    (D : BetaDiagram (n + 1)) : Fin n → L :=
  -(Matrix.vecMul (topRowOf h D) (properMatrixOf h D)⁻¹)

/-- **Column equations of the left coframe.**  For an invertible proper matrix, the top row
together with the left coframe on the rows below annihilates every interior column. -/
theorem leftCoframe_col_eq {L : Type*} [Field L] (h : ℕ → L) {n : ℕ} (D : BetaDiagram (n + 1))
    (hT : (properMatrixOf h D).det ≠ 0) (j : Fin n) :
    letterOf h (D.row 0 - D.col j.castSucc) +
      ∑ i : Fin n, leftCoframeVecOf h D i * letterOf h (D.row i.succ - D.col j.castSucc) = 0 := by
  have hu : IsUnit (properMatrixOf h D).det := hT.isUnit
  have h1 : Matrix.vecMul (leftCoframeVecOf h D) (properMatrixOf h D) = -(topRowOf h D) := by
    unfold leftCoframeVecOf
    rw [Matrix.neg_vecMul, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hu, Matrix.vecMul_one]
  have h2 := congrFun h1 j
  simp only [Matrix.vecMul, dotProduct, Pi.neg_apply, properMatrixOf, Matrix.of_apply,
    topRowOf] at h2
  rw [← sub_eq_zero] at h2
  rw [← h2]; ring

/-- The left contact vector on the row labels of `D`: `1` at the top row beta, the left coframe at
the rows below, zero elsewhere. -/
noncomputable def leftContactVec (h : ℕ → HahnSeries ℤ ℝ) {n : ℕ} (D : BetaDiagram (n + 1)) :
    ℤ → HahnSeries ℤ ℝ := by
  classical
  exact fun x =>
    if x = D.row 0 then 1
    else if hx : ∃ i : Fin n, D.row i.succ = x then leftCoframeVecOf h D hx.choose else 0

theorem leftContactVec_zero (h : ℕ → HahnSeries ℤ ℝ) {n : ℕ} (D : BetaDiagram (n + 1)) :
    leftContactVec h D (D.row 0) = 1 := by
  simp [leftContactVec]

theorem leftContactVec_succ (h : ℕ → HahnSeries ℤ ℝ) {n : ℕ} (D : BetaDiagram (n + 1))
    (i : Fin n) : leftContactVec h D (D.row i.succ) = leftCoframeVecOf h D i := by
  classical
  have hne : D.row i.succ ≠ D.row 0 := (D.row_strictAnti (Fin.succ_pos i)).ne
  have hex : ∃ i' : Fin n, D.row i'.succ = D.row i.succ := ⟨i, rfl⟩
  simp only [leftContactVec, if_neg hne, dif_pos hex]
  have hj : hex.choose = i := by
    have := D.row_strictAnti.injective hex.choose_spec
    exact Fin.succ_injective _ this
  rw [hj]

theorem leftContactVec_supp (h : ℕ → HahnSeries ℤ ℝ) {n : ℕ} (D : BetaDiagram (n + 1)) (x : ℤ)
    (hx : x ∉ Finset.univ.image D.row) : leftContactVec h D x = 0 := by
  classical
  have h1 : x ≠ D.row 0 := fun e => hx (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, e.symm⟩)
  have h2 : ¬ ∃ i : Fin n, D.row i.succ = x := fun ⟨i, hi⟩ =>
    hx (Finset.mem_image.mpr ⟨i.succ, Finset.mem_univ _, hi⟩)
  simp [leftContactVec, h1, h2]

/-- **Column equations as the contact condition.**  `leftImage = 0` at every interior column beta
(every column beta except the last). -/
theorem leftContactVec_col (h : ℕ → HahnSeries ℤ ℝ) {n : ℕ} (D : BetaDiagram (n + 1))
    (hT : (properMatrixOf h D).det ≠ 0) (j : Fin n) :
    Contacts.leftImage (fun k => letterOf h k) (Finset.univ.image D.row)
      (leftContactVec h D) (D.col j.castSucc) = 0 := by
  classical
  unfold Contacts.leftImage
  rw [Finset.sum_image (fun a _ b _ hab => D.row_strictAnti.injective hab), Fin.sum_univ_succ]
  simp only [leftContactVec_succ, leftContactVec_zero, one_mul]
  exact leftCoframe_col_eq h D hT j

end SkewRibbonPeriod
