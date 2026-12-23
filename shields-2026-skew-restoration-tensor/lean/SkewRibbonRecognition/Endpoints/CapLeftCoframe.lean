-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/CapLeftCoframe.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/CapLeftCoframe.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/CapLeftCoframe.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.CapCoframe
import SkewCoframeRigidity.FixedCap.SpliceIdentity

/-!
# The left coframe of a cap is a truncation

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:endpoint-splice`): `C_D = (C_W)_{<δ}`.

Let `D` be normalized of span `δ` whose proper rows and columns are those of `W` above a shift `s`,
translated down by `s`.  The proper equations of `W` at its columns above `s` see no row at most
`s`, so they are the left proper system of `D`, and uniqueness of its solve identifies the
coefficients of the two left coframes below degree `δ`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap Polynomial
open scoped Matrix

variable {L : Type*} [Field L] {m d : ℕ} (h : ℕ → L) (W : BetaDiagram (m + 1))
  (D : BetaDiagram (d + 1))

/-- The proper rows and columns of `D`, shifted down by `s`, are those of `W` above `s`. -/
structure IsLeftCapOf (s : ℤ) : Prop where
  rowsSub : ∀ i : Fin d, ∃ i' : Fin m, W.row i'.succ = D.row i.succ + s
  rowsGt : ∀ i' : Fin m, s < W.row i'.succ → ∃ i : Fin d, D.row i.succ + s = W.row i'.succ
  colsSub : ∀ j : Fin d, ∃ j' : Fin m, W.col j'.castSucc = D.col j.castSucc + s
  colsGt : ∀ j' : Fin m, s < W.col j'.castSucc → ∃ j : Fin d, D.col j.castSucc + s = W.col j'.castSucc
  top : W.row 0 = D.row 0 + s
  normW : W.col (Fin.last m) = 0
  normD : D.col (Fin.last d) = 0

variable {W D} {s : ℤ}

theorem row_pos_of_norm' {n : ℕ} (D : BetaDiagram (n + 1)) (hD : IsNorm D) (i : Fin (n + 1)) :
    0 < D.row i := by
  have := D.row_nonempty i
  have := col_nonneg D hD i
  omega

theorem vecMul_injective_of_isUnit {n : ℕ} {T : Matrix (Fin n) (Fin n) L} (hT : IsUnit T.det)
    {x y : Fin n → L} (hxy : x ᵥ* T = y ᵥ* T) : x = y := by
  have := congrArg (fun z => z ᵥ* T⁻¹) hxy
  simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hT] using this

section Main

variable (hc : IsLeftCapOf W D s) (hWu : IsUnit (properMatrixOf h W).det)
  (hDu : IsUnit (properMatrixOf h D).det)
include hc

noncomputable def lcapRow (i : Fin d) : Fin m := (hc.rowsSub i).choose
theorem lcapRow_spec (i : Fin d) : W.row (lcapRow hc i).succ = D.row i.succ + s :=
  (hc.rowsSub i).choose_spec

theorem lcapRow_injective : Function.Injective (lcapRow hc) := by
  intro i i' hii
  have h1 := lcapRow_spec hc i
  have h2 := lcapRow_spec hc i'
  rw [hii] at h1
  have := D.row_strictAnti.injective (by omega : D.row i.succ = D.row i'.succ)
  exact Fin.succ_injective _ this

noncomputable def lcapCol (j : Fin d) : Fin m := (hc.colsSub j).choose
theorem lcapCol_spec (j : Fin d) : W.col (lcapCol hc j).castSucc = D.col j.castSucc + s :=
  (hc.colsSub j).choose_spec

include hWu hDu

/-- **The coefficients of the left coframe of a cap are those of `W`.** -/
theorem leftVec_cap (i : Fin d) :
    leftVecOf h D i = leftVecOf h W (lcapRow hc i) := by
  have hW0 := hc.normW
  have hD0 := hc.normD
  have key : (fun i => leftVecOf h W (lcapRow hc i)) ᵥ* properMatrixOf h D = -topRowOf h D := by
    ext j
    have eqW := congrFun (leftVecOf_vecMul h W hWu) (lcapCol hc j)
    simp only [Matrix.vecMul, dotProduct, Pi.neg_apply] at eqW ⊢
    have hzero : ∀ i' : Fin m, i' ∉ Finset.univ.image (lcapRow hc) →
        leftVecOf h W i' * properMatrixOf h W i' (lcapCol hc j) = 0 := by
      intro i' hi'
      have hle : W.row i'.succ ≤ s := by
        by_contra hlt
        obtain ⟨ii, hii⟩ := hc.rowsGt i' (not_le.mp hlt)
        apply hi'
        refine Finset.mem_image.mpr ⟨ii, Finset.mem_univ _, ?_⟩
        have := (lcapRow_spec hc ii).trans hii
        exact Fin.succ_injective _ (W.row_strictAnti.injective this)
      have hcol : 0 < D.col j.castSucc := by
        have := D.col_strictAnti (Fin.castSucc_lt_last j)
        rw [hD0] at this; exact this
      have hneg : W.row i'.succ - W.col (lcapCol hc j).castSucc < 0 := by
        rw [lcapCol_spec hc j]; omega
      have h0 : properMatrixOf h W i' (lcapCol hc j) = 0 := by
        unfold properMatrixOf letterOf
        simp only [Matrix.of_apply]
        rw [if_pos hneg]
      rw [h0, mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (lcapRow hc)))
      (fun i' _ hi' => hzero i' hi'),
      Finset.sum_image (fun a _ b _ hab => lcapRow_injective hc hab)] at eqW
    have htop : topRowOf h W (lcapCol hc j) = topRowOf h D j := by
      simp only [topRowOf, lcapCol_spec hc j, hc.top]
      congr 1; omega
    rw [htop] at eqW
    convert eqW using 2
    congr 1
    simp only [properMatrixOf, Matrix.of_apply, lcapRow_spec hc, lcapCol_spec hc]
    congr 1; omega
  have hD : leftVecOf h D ᵥ* properMatrixOf h D = -topRowOf h D := leftVecOf_vecMul h D hDu
  exact congrFun (vecMul_injective_of_isUnit hDu (hD.trans key.symm)) i

omit hWu hDu hc in
theorem coeff_leftCoframeOf {n : ℕ} (K : BetaDiagram (n + 1)) (k : ℕ) :
    (leftCoframeOf h K).coeff k = (if k = 0 then 1 else 0) +
      ∑ i : Fin n, if k = leftExp K i then leftVecOf h K i else 0 := by
  unfold leftCoframeOf capPoly
  rw [Polynomial.coeff_add, Polynomial.finset_sum_coeff, Polynomial.coeff_one]
  have e : ∀ i : Fin n, (C (leftVecOf h K i) * X ^ leftExp K i).coeff k =
      if k = leftExp K i then leftVecOf h K i else 0 := fun i =>
    Polynomial.coeff_C_mul_X_pow _ _ _
  simp only [e]

/-- **`C_D = (C_W)_{<δ}`**: the coefficients agree below the span of `D` and vanish above. -/
theorem leftCoframeOf_cap_coeff (n : ℕ) :
    (leftCoframeOf h D).coeff n =
      if n < (D.row 0).toNat then (leftCoframeOf h W).coeff n else 0 := by
  have hW0 := hc.normW
  have hD0 := hc.normD
  have hδ : 0 < D.row 0 := by
    have := D.row_nonempty 0
    have := D.col_strictAnti.antitone (Fin.zero_le (Fin.last d))
    omega
  rw [coeff_leftCoframeOf, coeff_leftCoframeOf]
  have hpos : ∀ i : Fin d, leftExp D i < (D.row 0).toNat := by
    intro i
    unfold leftExp
    have h1 := row_pos_of_norm' D hD0 i.succ
    have := D.row_strictAnti.antitone (Fin.zero_le i.succ)
    omega
  by_cases hn : n < (D.row 0).toNat
  · rw [if_pos hn]
    congr 1
    have hzero : ∀ i' : Fin m, i' ∉ Finset.univ.image (lcapRow hc) →
        (if n = leftExp W i' then leftVecOf h W i' else 0) = 0 := by
      intro i' hi'
      rw [if_neg]
      intro hnj
      apply hi'
      have hle : W.row i'.succ ≤ W.row 0 := W.row_strictAnti.antitone (Fin.zero_le _)
      have hgt : s < W.row i'.succ := by
        unfold leftExp at hnj
        have := hc.top
        omega
      obtain ⟨ii, hii⟩ := hc.rowsGt i' hgt
      refine Finset.mem_image.mpr ⟨ii, Finset.mem_univ _, ?_⟩
      have := (lcapRow_spec hc ii).trans hii
      exact Fin.succ_injective _ (W.row_strictAnti.injective this)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (lcapRow hc)))
      (fun i' _ hi' => hzero i' hi'),
      Finset.sum_image (fun a _ b _ hab => lcapRow_injective hc hab)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hp : leftExp W (lcapRow hc i) = leftExp D i := by
      unfold leftExp; rw [lcapRow_spec hc i, hc.top]; congr 1; omega
    rw [hp, leftVec_cap h hc hWu hDu i]
  · rw [if_neg hn]
    have hn0 : n ≠ 0 := by omega
    simp only [hn0, if_false, zero_add]
    exact Finset.sum_eq_zero fun i _ => by
      rw [if_neg]; have := hpos i; omega

omit hc hWu hDu in
/-- The coefficients of the right coframe vanish at and above the span. -/
theorem coframeOf_coeff_ge {n : ℕ} (D : BetaDiagram (n + 1)) (hD : D.col (Fin.last n) = 0) (k : ℕ)
    (hk : (D.row 0).toNat ≤ k) : (coframeOf h D).coeff k = 0 := by
  have hδ : 0 < D.row 0 := by
    have := D.row_nonempty 0
    have := D.col_strictAnti.antitone (Fin.zero_le (Fin.last n))
    omega
  rw [coeff_coframeOf]
  have hk0 : k ≠ 0 := by omega
  simp only [hk0, if_false, zero_add]
  exact Finset.sum_eq_zero fun j _ => by
    rw [if_neg]
    unfold colPos
    have := D.row_nonempty j.castSucc
    have := D.row_strictAnti.antitone (Fin.zero_le j.castSucc)
    omega

omit hc hWu hDu in
theorem leftCoframeOf_coeff_ge {n : ℕ} (D : BetaDiagram (n + 1)) (hD : D.col (Fin.last n) = 0)
    (k : ℕ) (hk : (D.row 0).toNat ≤ k) : (leftCoframeOf h D).coeff k = 0 := by
  have hδ : 0 < D.row 0 := by
    have := D.row_nonempty 0
    have := D.col_strictAnti.antitone (Fin.zero_le (Fin.last n))
    omega
  rw [coeff_leftCoframeOf]
  have hk0 : k ≠ 0 := by omega
  simp only [hk0, if_false, zero_add]
  exact Finset.sum_eq_zero fun i _ => by
    rw [if_neg]
    unfold leftExp
    have h1 := row_pos_of_norm' D hD i.succ
    have := D.row_strictAnti.antitone (Fin.zero_le i.succ)
    omega

end Main

end SkewRibbonRecognition.Endpoints
