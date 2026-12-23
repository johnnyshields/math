-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/CapCoframe.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/CapCoframe.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/CapCoframe.lean (dependency closure of the cell admission)
import SkewCoframeRigidity.Coframe.Algebra
import SkewCoframeRigidity.Splice

/-!
# The right coframe of a cap is a truncation

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:endpoint-splice`): `G_B = (G_W)_{<δ}`.

Let `B` be normalized of span `δ` whose proper rows and columns are exactly those of `W` below `δ`.
The proper equations of `W` at its rows below `δ` see no column at least `δ`, since every such entry
has negative index; so they are the proper system of `B`, and uniqueness of its solve identifies the
coefficients of the two right coframes below degree `δ`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe Polynomial
open scoped Matrix

variable {L : Type*} [Field L] {m b : ℕ} (h : ℕ → L) (W : BetaDiagram (m + 1))
  (B : BetaDiagram (b + 1))

/-- The proper rows and columns of `B` are those of `W` below `B.row 0`. -/
structure IsCapOf : Prop where
  rowsSub : ∀ i : Fin b, ∃ i' : Fin m, W.row i'.succ = B.row i.succ
  rowsLt : ∀ i' : Fin m, W.row i'.succ < B.row 0 → ∃ i : Fin b, B.row i.succ = W.row i'.succ
  colsSub : ∀ j : Fin b, ∃ j' : Fin m, W.col j'.castSucc = B.col j.castSucc
  colsLt : ∀ j' : Fin m, W.col j'.castSucc < B.row 0 → ∃ j : Fin b, B.col j.castSucc = W.col j'.castSucc
  normW : W.col (Fin.last m) = 0
  normB : B.col (Fin.last b) = 0

/-- The truncation of a polynomial below degree `d`. -/
noncomputable def truncPoly (p : L[X]) (d : ℕ) : L[X] :=
  ∑ i ∈ Finset.range d, Polynomial.monomial i (p.coeff i)

theorem coeff_truncPoly (p : L[X]) (d n : ℕ) :
    (truncPoly p d).coeff n = if n < d then p.coeff n else 0 := by
  unfold truncPoly
  rw [Polynomial.finset_sum_coeff]
  simp [Polynomial.coeff_monomial]

variable {W B}

theorem mulVec_injective_of_isUnit {n : ℕ} {T : Matrix (Fin n) (Fin n) L} (hT : IsUnit T.det)
    {x y : Fin n → L} (hxy : T *ᵥ x = T *ᵥ y) : x = y := by
  have := congrArg (fun z => T⁻¹ *ᵥ z) hxy
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hT] using this

section Main

variable (hc : IsCapOf W B) (hWu : IsUnit (properMatrixOf h W).det)
  (hBu : IsUnit (properMatrixOf h B).det)
include hc

/-- The column embedding of the proper columns of `B` into those of `W`. -/
noncomputable def capCol (j : Fin b) : Fin m := (hc.colsSub j).choose

theorem capCol_spec (j : Fin b) : W.col (capCol hc j).castSucc = B.col j.castSucc :=
  (hc.colsSub j).choose_spec

theorem capCol_injective : Function.Injective (capCol hc) := by
  intro j j' hjj
  have h1 := capCol_spec hc j
  have h2 := capCol_spec hc j'
  rw [hjj] at h1
  have := B.col_strictAnti.injective (h1.symm.trans h2)
  exact Fin.castSucc_injective _ this

/-- The row embedding of the proper rows of `B` into those of `W`. -/
noncomputable def capRow (i : Fin b) : Fin m := (hc.rowsSub i).choose

theorem capRow_spec (i : Fin b) : W.row (capRow hc i).succ = B.row i.succ :=
  (hc.rowsSub i).choose_spec

include hWu hBu

/-- **The coefficients of the right coframe of a cap are those of `W`.** -/
theorem coframeVec_cap (j : Fin b) :
    coframeVecOf h B j = coframeVecOf h W (capCol hc j) := by
  have hW0 := hc.normW
  have hB0 := hc.normB
  -- the proper equations of `W` at the rows of `B`
  have key : properMatrixOf h B *ᵥ (fun j => coframeVecOf h W (capCol hc j)) = -topVecOf h B := by
    ext i
    have eqW := congrFun (properMatrix_mulVec_coframeVecOf h W (isUnit_iff_ne_zero.mp hWu))
      (capRow hc i)
    simp only [Matrix.mulVec, dotProduct, Pi.neg_apply] at eqW ⊢
    -- terms outside the image of `capCol` vanish
    have hzero : ∀ j' : Fin m, j' ∉ Finset.univ.image (capCol hc) →
        properMatrixOf h W (capRow hc i) j' * coframeVecOf h W j' = 0 := by
      intro j' hj'
      have hge : B.row 0 ≤ W.col j'.castSucc := by
        by_contra hlt
        obtain ⟨jj, hjj⟩ := hc.colsLt j' (not_le.mp hlt)
        apply hj'
        refine Finset.mem_image.mpr ⟨jj, Finset.mem_univ _, ?_⟩
        have := capCol_spec hc jj
        rw [hjj] at this
        exact Fin.castSucc_injective _ (W.col_strictAnti.injective this)
      have hrow : B.row i.succ < B.row 0 := B.row_strictAnti (Fin.succ_pos i)
      have hneg : W.row (capRow hc i).succ - W.col j'.castSucc < 0 := by
        rw [capRow_spec hc i]; omega
      have h0 : properMatrixOf h W (capRow hc i) j' = 0 := by
        unfold properMatrixOf letterOf
        simp only [Matrix.of_apply]
        rw [if_pos hneg]
      rw [h0, zero_mul]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (capCol hc)))
      (fun j' _ hj' => hzero j' hj'),
      Finset.sum_image (fun a _ b _ hab => capCol_injective hc hab)] at eqW
    have htop : topVecOf h W (capRow hc i) = topVecOf h B i := by
      simp only [topVecOf, capRow_spec hc i, hW0, hB0]
    rw [htop] at eqW
    convert eqW using 2
    congr 1
    simp only [properMatrixOf, Matrix.of_apply, capRow_spec hc i, capCol_spec hc]
  have hB : properMatrixOf h B *ᵥ coframeVecOf h B = -topVecOf h B :=
    properMatrix_mulVec_coframeVecOf h B (isUnit_iff_ne_zero.mp hBu)
  have := mulVec_injective_of_isUnit hBu (hB.trans key.symm)
  exact congrFun this j

omit hWu hBu hc in
theorem coeff_coframeOf {n : ℕ} (D : BetaDiagram (n + 1)) (k : ℕ) :
    (coframeOf h D).coeff k = (if k = 0 then 1 else 0) +
      ∑ j : Fin n, if k = colPos D j then coframeVecOf h D j else 0 := by
  unfold coframeOf
  rw [Polynomial.coeff_add, Polynomial.finset_sum_coeff, Polynomial.coeff_one]
  have e : ∀ j : Fin n, (C (coframeVecOf h D j) * X ^ colPos D j).coeff k =
      if k = colPos D j then coframeVecOf h D j else 0 := fun j =>
    Polynomial.coeff_C_mul_X_pow _ _ _
  simp only [e]

/-- **`G_B = (G_W)_{<δ}`**: the coefficients agree below the span of `B` and vanish above. -/
theorem coframeOf_cap_coeff (n : ℕ) :
    (coframeOf h B).coeff n =
      if n < (B.row 0).toNat then (coframeOf h W).coeff n else 0 := by
  have hW0 := hc.normW
  have hB0 := hc.normB
  have hδ : 0 < B.row 0 := by
    have := B.row_nonempty 0
    have := B.col_strictAnti.antitone (Fin.zero_le (Fin.last b))
    omega
  rw [coeff_coframeOf, coeff_coframeOf]
  have hpos : ∀ j : Fin b, colPos B j < (B.row 0).toNat := by
    intro j
    unfold colPos
    have := B.row_nonempty j.castSucc
    have := B.row_strictAnti.antitone (Fin.zero_le j.castSucc)
    omega
  by_cases hn : n < (B.row 0).toNat
  · rw [if_pos hn]
    congr 1
    -- the sum over `W` reduces to the image of `capCol`
    have hzero : ∀ j' : Fin m, j' ∉ Finset.univ.image (capCol hc) →
        (if n = colPos W j' then coframeVecOf h W j' else 0) = 0 := by
      intro j' hj'
      rw [if_neg]
      intro hnj
      apply hj'
      have hlt : W.col j'.castSucc < B.row 0 := by
        have hnn := col_nonneg W hW0 j'.castSucc
        have : (W.col j'.castSucc : ℤ) = n := by
          unfold colPos at hnj; rw [hW0] at hnj; omega
        omega
      obtain ⟨jj, hjj⟩ := hc.colsLt j' hlt
      refine Finset.mem_image.mpr ⟨jj, Finset.mem_univ _, ?_⟩
      have := capCol_spec hc jj
      rw [hjj] at this
      exact Fin.castSucc_injective _ (W.col_strictAnti.injective this)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (capCol hc)))
      (fun j' _ hj' => hzero j' hj'),
      Finset.sum_image (fun a _ b _ hab => capCol_injective hc hab)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hp : colPos W (capCol hc j) = colPos B j := by
      unfold colPos; rw [capCol_spec hc j, hW0, hB0]
    rw [hp, coframeVec_cap h hc hWu hBu j]
  · rw [if_neg hn]
    have hn0 : n ≠ 0 := by omega
    simp only [hn0, if_false, zero_add]
    exact Finset.sum_eq_zero fun j _ => by
      rw [if_neg]; have := hpos j; omega

/-- **The right coframe of a cap is the truncation of the right coframe of `W`.** -/
theorem coframeOf_cap_eq_trunc :
    coframeOf h B = truncPoly (coframeOf h W) (B.row 0).toNat := by
  ext n
  rw [coeff_truncPoly, coframeOf_cap_coeff h hc hWu hBu]

end Main

end SkewRibbonRecognition.Endpoints
