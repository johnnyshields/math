-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/CoframeRestrict.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Empty.ContactEval

/-!
# Restriction of the right coframe to a window

Supports `prop:empty-exit` in `shields-2026-skew-ribbon-period.tex` (`app:empty`), the case
`μ = 1`: "the cut seams have no selected common beta, so the original endpoint coframes restricted
to this range are their entire endpoint coframes".

Let `D` be a beta diagram with invertible proper matrix and `E` a second one with invertible proper
matrix whose interior columns are interior columns of `D` (through `φ`) below a cut `m`, whose last
column is that of `D`, and whose rows below the top are rows of `D` below the cut, the top row of
`E` being the new beta.  A row `x < m` of `D` involves only the columns `≤ x`, so the row
equations of `D` at the rows of `E` are the row equations of `E` once the columns of `D` at or
above the cut are dropped.  Uniqueness of the solution gives that the right coframe of `E` is the
restriction of that of `D`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewCoframeRigidity.Coframe SkewCofactorIndependence

section

variable {L : Type*} [Field L] (h : ℕ → L)

/-- **Restriction of the right coframe.** -/
theorem coframe_restrict {n n' : ℕ} (D : BetaDiagram (n + 1)) (E : BetaDiagram (n' + 1))
    (hE : (properMatrixOf h E).det ≠ 0) (hD : (properMatrixOf h D).det ≠ 0) (m : ℤ)
    (hlast : E.col (Fin.last n') = D.col (Fin.last n)) (φ : Fin n' → Fin n)
    (hφ : ∀ j, D.col (φ j).castSucc = E.col j.castSucc)
    (hcut : ∀ j' : Fin n, (∀ j, φ j ≠ j') → m ≤ D.col j'.castSucc)
    (hrows : ∀ i : Fin n', ∃ i' : Fin n, D.row i'.succ = E.row i.succ)
    (hbelow : ∀ i : Fin n', E.row i.succ < m) (j : Fin n') :
    coframeVecOf h E j = coframeVecOf h D (φ j) := by
  classical
  have hinj : Function.Injective φ := by
    intro a b hab
    have e : E.col a.castSucc = E.col b.castSucc := by rw [← hφ a, ← hφ b, hab]
    exact Fin.castSucc_injective _ (E.col_strictAnti.injective e)
  have hsolve : Matrix.mulVec (properMatrixOf h E) (fun j => coframeVecOf h D (φ j)) =
      -(topVecOf h E) := by
    ext i
    obtain ⟨i', hi'⟩ := hrows i
    have hrow := coframe_row_eq h D hD i'
    rw [hi'] at hrow
    have hx := hbelow i
    -- drop the columns of `D` outside the image of `φ`
    have hsum : ∑ j' : Fin n, letterOf h (E.row i.succ - D.col j'.castSucc) * coframeVecOf h D j'
        = ∑ j : Fin n', letterOf h (E.row i.succ - E.col j.castSucc) * coframeVecOf h D (φ j) := by
      have h1 : ∑ j', letterOf h (E.row i.succ - D.col j'.castSucc) * coframeVecOf h D j' =
          ∑ j' ∈ Finset.univ.image φ,
            letterOf h (E.row i.succ - D.col j'.castSucc) * coframeVecOf h D j' := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j' _ hj'
        have : ∀ j, φ j ≠ j' := fun j hj => hj' (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
        have := hcut j' this
        have hneg : E.row i.succ - D.col j'.castSucc < 0 := by omega
        simp [letterOf, hneg]
      rw [h1, Finset.sum_image (fun a _ b _ hab => hinj hab)]
      apply Finset.sum_congr rfl
      intro j _
      rw [hφ j]
    have hmul := hsum ▸ hrow
    simp only [Matrix.mulVec, dotProduct, properMatrixOf, Matrix.of_apply, Pi.neg_apply,
      topVecOf]
    rw [hlast]
    linear_combination hmul
  have hu : IsUnit (properMatrixOf h E).det := hE.isUnit
  have hG : (fun j => coframeVecOf h D (φ j)) =
      Matrix.mulVec (properMatrixOf h E)⁻¹ (-(topVecOf h E)) := by
    rw [← hsolve, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  have := congrFun hG j
  unfold coframeVecOf at this ⊢
  rw [Matrix.mulVec_neg] at this
  exact this.symm

/-- **Restriction of the left coframe** to the window above a cut `c`: `E` keeps the top row of
`D`, its rows below the top are rows of `D` (through `φ`), and every row of `D` not kept lies at or
below `c`, while the interior columns of `E` are interior columns of `D` (through `ψ`) above `c`. -/
theorem leftCoframe_restrict {n n' : ℕ} (D : BetaDiagram (n + 1)) (E : BetaDiagram (n' + 1))
    (hE : (properMatrixOf h E).det ≠ 0) (hD : (properMatrixOf h D).det ≠ 0) (c : ℤ)
    (htop : E.row 0 = D.row 0) (φ : Fin n' → Fin n)
    (hφ : ∀ i, D.row (φ i).succ = E.row i.succ)
    (hψ : ∀ j : Fin n', ∃ j' : Fin n, D.col j'.castSucc = E.col j.castSucc)
    (hcut : ∀ i' : Fin n, (∀ i, φ i ≠ i') → D.row i'.succ ≤ c)
    (habove : ∀ j : Fin n', c < E.col j.castSucc) (i : Fin n') :
    leftCoframeVecOf h E i = leftCoframeVecOf h D (φ i) := by
  classical
  have hinj : Function.Injective φ := by
    intro a b hab
    have e : E.row a.succ = E.row b.succ := by rw [← hφ a, ← hφ b, hab]
    exact Fin.succ_injective _ (E.row_strictAnti.injective e)
  have hsolve : Matrix.vecMul (fun i => leftCoframeVecOf h D (φ i)) (properMatrixOf h E) =
      -(topRowOf h E) := by
    ext j
    obtain ⟨j', hj'⟩ := hψ j
    have hcol := leftCoframe_col_eq h D hD j'
    rw [hj', ← htop] at hcol
    have hx := habove j
    have hsum : ∑ i' : Fin n, leftCoframeVecOf h D i' *
        letterOf h (D.row i'.succ - E.col j.castSucc)
        = ∑ i : Fin n', leftCoframeVecOf h D (φ i) *
          letterOf h (E.row i.succ - E.col j.castSucc) := by
      have h1 : ∑ i' : Fin n, leftCoframeVecOf h D i' *
          letterOf h (D.row i'.succ - E.col j.castSucc) =
          ∑ i' ∈ Finset.univ.image φ, leftCoframeVecOf h D i' *
            letterOf h (D.row i'.succ - E.col j.castSucc) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i' _ hi'
        have : ∀ i, φ i ≠ i' := fun i hi => hi' (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
        have := hcut i' this
        have hneg : D.row i'.succ - E.col j.castSucc < 0 := by omega
        simp [letterOf, hneg]
      rw [h1, Finset.sum_image (fun a _ b _ hab => hinj hab)]
      apply Finset.sum_congr rfl
      intro i _
      rw [hφ i]
    have hmul := hsum ▸ hcol
    simp only [Matrix.vecMul, dotProduct, properMatrixOf, Matrix.of_apply, Pi.neg_apply,
      topRowOf]
    linear_combination hmul
  have hu : IsUnit (properMatrixOf h E).det := hE.isUnit
  have hG : (fun i => leftCoframeVecOf h D (φ i)) =
      Matrix.vecMul (-(topRowOf h E)) (properMatrixOf h E)⁻¹ := by
    rw [← hsolve, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hu, Matrix.vecMul_one]
  have := congrFun hG i
  unfold leftCoframeVecOf at this ⊢
  rw [Matrix.neg_vecMul] at this
  exact this.symm

end

end SkewRibbonPeriod
