-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/TwoCopyCoframes.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/TwoCopyCoframes.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/TwoCopyCoframes.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.BorderedAdjugate
import SkewCoframeRigidity.FixedCap.SpliceIdentity

/-!
# The coframes of a diagram read from a two-copy block form

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:ordinary-two-copy`), the step from the whole adjugate of the
bordered two-copy matrix to the actual coframes of `Z`.

* `coframeVecOf_eq_inv`, `leftVecOf_eq_inv`: the right coframe of a beta diagram is the column of
  the inverse of its full Jacobi–Trudi matrix at the top row, normalized at the zero column, and
  the left coframe is the row at the zero column, normalized at the top row.  The common
  normalizer is nonzero whenever the full and proper determinants are.
* `inv_submatrix_adjugate`: reindexing rows and columns by two equivalences keeps the matrix
  invertible, and its adjugate is read off the inverse of the original.
* `coframe_twoCopy_records`: if the full matrix of a beta diagram, after reindexing rows and
  columns into native-plus-returned order, is the bordered two-copy matrix
  `[[D₂, b], [c, d]]` with `D₂ = [[D₀, 0, 0], [D₁, D₀, 0], [E₂, E₁, K₀]]`, the zero column `o`
  native-initial or returned and the top row `τ` native-final or returned, then on the first two
  periods the right coframe is the normalized right null vector `v₀ = (-D₂⁻¹ b, 1)`, and off the
  support of the compensator row the left coframe is the normalized left null vector
  `w₀ = (-c D₂⁻¹, 1)`.  That support lies in the initial block (`borderInv_twoCopy_initial`), and in
  its first piece when the initial block is itself block lower triangular
  (`borderInv_twoCopy_mark`): the initial mark rows at most `v`.  Both
  compensators of `ph:ordinary-two-copy` are retained in the adjugate; they vanish exactly at these
  entries by the block-triangular supports of `D₂⁻¹`.  No nonvanishing of `(v₀)_o` or `(w₀)_τ` is
  assumed: it follows from the nonzero coframe normalizer.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewCofactorIndependence SkewCoframeRigidity.Coframe SkewCoframeRigidity.FixedCap

section Inverse

variable {L : Type*} [Field L] {n : ℕ} (h : ℕ → L) (D : BetaDiagram (n + 1))

/-- **The right coframe from the inverse of the full matrix.** -/
theorem coframeVecOf_eq_inv (hF : IsUnit (fullMatrixOf h D).det)
    (hT : IsUnit (properMatrixOf h D).det) :
    (fullMatrixOf h D)⁻¹ (Fin.last n) 0 ≠ 0 ∧ ∀ j : Fin n,
      coframeVecOf h D j =
        (fullMatrixOf h D)⁻¹ j.castSucc 0 / (fullMatrixOf h D)⁻¹ (Fin.last n) 0 := by
  set F := fullMatrixOf h D with hFdef
  set T := properMatrixOf h D with hTdef
  set u : Fin n → L := fun j : Fin n => F⁻¹ j.castSucc 0 with hudef
  set ul := F⁻¹ (Fin.last n) 0 with huldef
  have hFF : F * F⁻¹ = 1 := mul_nonsing_inv F hF
  have hrow : ∀ i : Fin n, (T *ᵥ u) i + topVecOf h D i * ul = 0 := by
    intro i
    have := congrFun (congrFun hFF i.succ) 0
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.one_apply_ne (Fin.succ_ne_zero i)] at this
    exact this
  have hTu : T *ᵥ u = -(ul • topVecOf h D) := by
    funext i
    have := hrow i
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination this
  have hu : u = -(ul • (T⁻¹ *ᵥ topVecOf h D)) := by
    have : u = T⁻¹ *ᵥ (T *ᵥ u) := by rw [mulVec_mulVec, nonsing_inv_mul T hT, one_mulVec]
    rw [this, hTu, mulVec_neg, mulVec_smul]
  have hul : ul ≠ 0 := by
    intro h0
    have hu0 : ∀ j : Fin n, F⁻¹ j.castSucc 0 = 0 := fun j => by
      have := congrFun hu j
      rw [h0, zero_smul, neg_zero] at this
      exact this
    have := congrFun (congrFun hFF 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.one_apply_eq] at this
    rw [Finset.sum_eq_zero fun j _ => by rw [hu0 j, mul_zero], zero_add] at this
    change F 0 (Fin.last n) * ul = 1 at this
    rw [h0, mul_zero] at this
    exact zero_ne_one this
  refine ⟨hul, fun j => ?_⟩
  have e := congrFun hu j
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at e
  rw [coframeVecOf, eq_div_iff hul]
  change _ = u j
  rw [e]
  simp only [Pi.neg_apply]
  ring

/-- **The left coframe from the inverse of the full matrix.** -/
theorem leftVecOf_eq_inv (hF : IsUnit (fullMatrixOf h D).det)
    (hT : IsUnit (properMatrixOf h D).det) (i : Fin n) :
    leftVecOf h D i =
      (fullMatrixOf h D)⁻¹ (Fin.last n) i.succ / (fullMatrixOf h D)⁻¹ (Fin.last n) 0 := by
  set F := fullMatrixOf h D with hFdef
  set T := properMatrixOf h D with hTdef
  set w : Fin n → L := fun i : Fin n => F⁻¹ (Fin.last n) i.succ with hwdef
  set w0 := F⁻¹ (Fin.last n) 0 with hw0def
  have hul := (coframeVecOf_eq_inv h D hF hT).1
  have hFF : F⁻¹ * F = 1 := nonsing_inv_mul F hF
  have hcol : ∀ j : Fin n, w0 * topRowOf h D j + (w ᵥ* T) j = 0 := by
    intro j
    have := congrFun (congrFun hFF (Fin.last n)) j.castSucc
    rw [Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.one_apply_ne (Fin.castSucc_lt_last j).ne'] at this
    exact this
  have hwT : w ᵥ* T = -(w0 • topRowOf h D) := by
    funext j
    have := hcol j
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination this
  have hw : w = -(w0 • (topRowOf h D ᵥ* T⁻¹)) := by
    have : w = (w ᵥ* T) ᵥ* T⁻¹ := by rw [vecMul_vecMul, mul_nonsing_inv T hT, vecMul_one]
    rw [this, hwT, neg_vecMul, smul_vecMul]
  have e := congrFun hw i
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at e
  rw [leftVecOf, eq_div_iff hul]
  change _ = w i
  rw [e]
  simp only [Pi.neg_apply]
  ring

end Inverse

section Reindex

variable {L : Type*} [Field L] {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m]
  [DecidableEq m]

/-- **Reindexing by two equivalences.**  The reindexed matrix is invertible, and its adjugate is
its determinant times the reindexed inverse. -/
theorem inv_submatrix_adjugate (F : Matrix m m L) (hF : IsUnit F.det) (er ec : ι ≃ m) :
    IsUnit (F.submatrix er ec).det ∧ ∀ x y,
      adjugate (F.submatrix er ec) x y = (F.submatrix er ec).det * F⁻¹ (ec x) (er y) := by
  have hinv : (F.submatrix er ec)⁻¹ = F⁻¹.submatrix ec er := inv_submatrix_equiv F er ec
  have hmul : F.submatrix er ec * F⁻¹.submatrix ec er = 1 := by
    rw [submatrix_mul_equiv, mul_nonsing_inv F hF, submatrix_one_equiv]
  have hu : IsUnit (F.submatrix er ec).det := isUnit_det_of_right_inverse hmul
  refine ⟨hu, fun x y => ?_⟩
  rw [adjugate_eq_det_smul_inv' _ hu, hinv]
  rfl

end Reindex

section Records

variable {L : Type*} [Field L] {N : ℕ} {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
  [DecidableEq k]

theorem borderInv_inl_inr (D : Matrix ((n ⊕ n) ⊕ k) ((n ⊕ n) ⊕ k) L) (p) (q : Unit) :
    borderInv D (Sum.inl p) (Sum.inr q) = 0 := by simp [borderInv]

theorem borderInv_inr (D : Matrix ((n ⊕ n) ⊕ k) ((n ⊕ n) ⊕ k) L) (q : Unit) (p) :
    borderInv D (Sum.inr q) p = 0 := by
  rcases p with p | p <;> simp [borderInv]

theorem borderInv_inl_inl (D : Matrix ((n ⊕ n) ⊕ k) ((n ⊕ n) ⊕ k) L) (p q) :
    borderInv D (Sum.inl p) (Sum.inl q) = D⁻¹ p q := by simp [borderInv]

/-- The compensator row at an initial-block extreme vanishes off the initial block. -/
theorem borderInv_twoCopy_initial (D₀ D₁ : Matrix n n L) (E₂ E₁ : Matrix k n L)
    (K₀ : Matrix k k L) (h₀ : IsUnit D₀.det) (hK : IsUnit K₀.det) (a : n)
    (y : ((n ⊕ n) ⊕ k) ⊕ Unit) (hy : ∀ a', y ≠ Sum.inl (Sum.inl (Sum.inl a'))) :
    borderInv (twoCopyBlocks D₀ D₁ E₂ E₁ K₀) (Sum.inl (Sum.inl (Sum.inl a))) y = 0 := by
  rcases y with ((y | y) | y) | y
  · exact absurd rfl (hy y)
  · rw [borderInv_inl_inl]
    exact (inv_two_copy_blocks_first_row D₀ D₁ E₂ E₁ K₀ h₀ hK a).1 y
  · rw [borderInv_inl_inl]
    exact (inv_two_copy_blocks_first_row D₀ D₁ E₂ E₁ K₀ h₀ hK a).2 y
  · exact borderInv_inl_inr _ _ _

/-- **The compensator row at a mark extreme.**  When the initial block is itself block lower
triangular, `D₀ = [[A, 0], [X, B]]`, the compensator row at an extreme in its first piece vanishes
off that piece. -/
theorem borderInv_twoCopy_mark {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂]
    [DecidableEq n₂] (A : Matrix n₁ n₁ L) (X : Matrix n₂ n₁ L) (B : Matrix n₂ n₂ L)
    (D₁ : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) L) (E₂ E₁ : Matrix k (n₁ ⊕ n₂) L) (K₀ : Matrix k k L)
    (hA : IsUnit A.det) (hB : IsUnit B.det) (hK : IsUnit K₀.det) (a : n₁)
    (y : (((n₁ ⊕ n₂) ⊕ (n₁ ⊕ n₂)) ⊕ k) ⊕ Unit)
    (hy : ∀ a', y ≠ Sum.inl (Sum.inl (Sum.inl (Sum.inl a')))) :
    borderInv (twoCopyBlocks (fromBlocks A 0 X B) D₁ E₂ E₁ K₀)
      (Sum.inl (Sum.inl (Sum.inl (Sum.inl a)))) y = 0 := by
  have h₀ : IsUnit (fromBlocks A 0 X B).det := by
    rw [det_fromBlocks_zero₁₂]; exact hA.mul hB
  rcases y with (((y | y) | y) | y) | y
  · exact absurd rfl (hy y)
  · rw [borderInv_inl_inl]
    have h00 : IsUnit (fromBlocks (fromBlocks A 0 X B) 0 D₁ (fromBlocks A 0 X B)).det := by
      rw [det_fromBlocks_zero₁₂]; exact h₀.mul h₀
    rw [twoCopyBlocks, inv_fromBlocks_zero₁₂_toBlocks₁₂ _ _ _ h00 hK,
      inv_fromBlocks_zero₁₂_toBlocks₁₂ _ _ _ h₀ h₀, inv_fromBlocks_zero₁₂_toBlocks₁₂ _ _ _ hA hB]
    rfl
  · exact borderInv_twoCopy_initial _ _ _ _ _ h₀ hK _ _ (by simp)
  · exact borderInv_twoCopy_initial _ _ _ _ _ h₀ hK _ _ (by simp)
  · exact borderInv_inl_inr _ _ _

/-- **`ph:ordinary-two-copy`, the coframes of a diagram in two-copy block form.**  The right
coframe at a first- or second-period column is `(v₀)_x / (v₀)_o`, and the left coframe at a row
off the support of the compensator row is `(w₀)_y / (w₀)_τ`; both normalizers are nonzero. -/
theorem coframe_twoCopy_records (h : ℕ → L) (D : BetaDiagram (N + 1))
    (hF : IsUnit (fullMatrixOf h D).det) (hT : IsUnit (properMatrixOf h D).det)
    (D₀ D₁ : Matrix n n L) (E₂ E₁ : Matrix k n L) (K₀ : Matrix k k L)
    (h₀ : IsUnit D₀.det) (hK : IsUnit K₀.det) (b c : (n ⊕ n) ⊕ k → L) (d : L)
    (er ec : ((n ⊕ n) ⊕ k) ⊕ Unit ≃ Fin (N + 1))
    (hM : (fullMatrixOf h D).submatrix er ec = bordered (twoCopyBlocks D₀ D₁ E₂ E₁ K₀) b c d)
    (o τ : ((n ⊕ n) ⊕ k) ⊕ Unit) (ho : ec o = Fin.last N) (hτ : er τ = 0)
    (ho' : o = Sum.inr () ∨ ∃ a, o = Sum.inl (Sum.inl (Sum.inl a)))
    (hτ' : τ = Sum.inr () ∨ ∃ e, τ = Sum.inl (Sum.inr e)) :
    borderRight (twoCopyBlocks D₀ D₁ E₂ E₁ K₀) b o ≠ 0 ∧
    borderLeft (twoCopyBlocks D₀ D₁ E₂ E₁ K₀) c τ ≠ 0 ∧
    (∀ (j : Fin N) (x : n ⊕ n), ec (Sum.inl (Sum.inl x)) = j.castSucc →
      coframeVecOf h D j =
        borderRight (twoCopyBlocks D₀ D₁ E₂ E₁ K₀) b (Sum.inl (Sum.inl x)) /
          borderRight (twoCopyBlocks D₀ D₁ E₂ E₁ K₀) b o) ∧
    ∀ (i : Fin N) (y : ((n ⊕ n) ⊕ k) ⊕ Unit), er y = i.succ →
      borderInv (twoCopyBlocks D₀ D₁ E₂ E₁ K₀) o y = 0 →
      leftVecOf h D i =
        borderLeft (twoCopyBlocks D₀ D₁ E₂ E₁ K₀) c y /
          borderLeft (twoCopyBlocks D₀ D₁ E₂ E₁ K₀) c τ := by
  set D₂ := twoCopyBlocks D₀ D₁ E₂ E₁ K₀ with hD₂def
  set F := fullMatrixOf h D
  have hD₂ : IsUnit D₂.det := by
    rw [hD₂def, det_two_copy_blocks]; exact (h₀.pow 2).mul hK
  obtain ⟨hMu, hadjM⟩ := inv_submatrix_adjugate F hF er ec
  rw [hM] at hMu hadjM
  set M := bordered D₂ b c d
  set v := borderRight D₂ b
  set w := borderLeft D₂ c
  set R := borderScalar D₂ b c d
  set K := borderInv D₂ with hKdef
  have hadj := adjugate_bordered D₂ hD₂ b c d
  have entry : ∀ x y, adjugate M x y = D₂.det * (v x * w y + R * K x y) := fun x y => by
    rw [hadj, Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
      smul_eq_mul]
  -- the vanishing compensator entries
  have hKxτ : ∀ x' : n ⊕ n, K (Sum.inl (Sum.inl x')) τ = 0 := by
    intro x'
    rcases hτ' with rfl | ⟨e, rfl⟩
    · exact borderInv_inl_inr _ _ _
    · rw [hKdef, borderInv_inl_inl]
      exact inv_two_copy_blocks_last_col D₀ D₁ E₂ E₁ K₀ h₀ hK e x'
  have hKoτ : K o τ = 0 := by
    rcases ho' with rfl | ⟨a, rfl⟩
    · exact borderInv_inr _ _ _
    · exact hKxτ (Sum.inl a)
  have hnorm := (coframeVecOf_eq_inv h D hF hT).1
  have hAoτ : adjugate M o τ ≠ 0 := by
    rw [hadjM, ho, hτ]; exact mul_ne_zero (isUnit_iff_ne_zero.mp hMu) hnorm
  have hprod : D₂.det * (v o * w τ) ≠ 0 := by
    have := hAoτ; rw [entry, hKoτ, mul_zero, add_zero] at this; exact this
  have hΔ : D₂.det ≠ 0 := left_ne_zero_of_mul hprod
  have hvo : v o ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hprod)
  have hwτ : w τ ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hprod)
  have hdetM := isUnit_iff_ne_zero.mp hMu
  -- the coframes as ratios of the adjugate
  have ratio : ∀ x y x' y', F⁻¹ (ec x) (er y) / F⁻¹ (ec x') (er y') =
      adjugate M x y / adjugate M x' y' := fun x y x' y' => by
    rw [hadjM, hadjM, mul_div_mul_left _ _ hdetM]
  refine ⟨hvo, hwτ, fun j x hx => ?_, fun i y hy hKoy => ?_⟩
  · rw [(coframeVecOf_eq_inv h D hF hT).2 j, ← hx, ← ho, ← hτ, ratio, entry, entry,
      hKxτ, hKoτ]
    simp only [mul_zero, add_zero]
    rw [mul_div_mul_left _ _ hΔ, mul_div_mul_right _ _ hwτ]
  · rw [leftVecOf_eq_inv h D hF hT i, ← hy, ← ho, ← hτ, ratio, entry, entry, hKoy, hKoτ]
    simp only [mul_zero, add_zero]
    rw [mul_div_mul_left _ _ hΔ, mul_div_mul_left _ _ hvo]

end Records

end SkewRibbonRecognition
