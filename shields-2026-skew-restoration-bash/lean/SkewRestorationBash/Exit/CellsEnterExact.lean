/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsEnterEdge
import SkewRestorationBash.Exit.CellsResidue
import SkewRestorationBash.Exit.CellsThreeBandFForm

/-!
# The entering equation of a run, with the decaying terms removed

In the entering equation the grid-1 defect and the deviation of the source's first-grid column from the
zero-reference column have strictly decaying valuation at `χ = ∞`, while the remaining terms lie in the
field omitting the selected raw.  A vector in that field with strictly decaying entries is zero, so the
remaining terms vanish exactly.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

section Small

variable {w : ℕ} (S : ℕ)

theorem mulVec_small_left (M : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hM : ∀ i j, centralInfinity S (M i j) ≤ 1) (u : Fin (w + 1) → CohField)
    (hu : ∀ j, centralInfinity S (u j) < 1) (i : Fin (w + 1)) :
    centralInfinity S ((M *ᵥ u) i) < 1 := by
  rw [Matrix.mulVec, dotProduct]
  refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
  rw [map_mul]
  exact (mul_le_mul' (hM i j) le_rfl).trans_lt (by simpa using hu j)

theorem mulVec_small_right (M : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hM : ∀ i j, centralInfinity S (M i j) < 1) (u : Fin (w + 1) → CohField)
    (hu : ∀ j, centralInfinity S (u j) ≤ 1) (i : Fin (w + 1)) :
    centralInfinity S ((M *ᵥ u) i) < 1 := by
  rw [Matrix.mulVec, dotProduct]
  refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
  rw [map_mul]
  exact (mul_le_mul' le_rfl (hu j)).trans_lt (by simpa using hM i j)

theorem connMat_small (u : Fin (w + 1) → CohField) (hu : ∀ j, centralInfinity S (u j) < 1)
    (i j : Fin (w + 1)) : centralInfinity S (connMat u i j) < 1 := by
  unfold connMat
  rw [Shields.toeplitzLower_apply]
  split_ifs with h
  · rw [columnCoefficients, dif_pos (by have := i.isLt; omega)]
    exact hu _
  · rw [map_zero]; exact zero_lt_one

theorem connMat_mem (K : Subfield CohField) (u : Fin (w + 1) → CohField) (hu : ∀ j, u j ∈ K)
    (i j : Fin (w + 1)) : connMat u i j ∈ K := by
  unfold connMat
  rw [Shields.toeplitzLower_apply]
  split_ifs with h
  · rw [columnCoefficients, dif_pos (by have := i.isLt; omega)]
    exact hu _
  · exact K.zero_mem

theorem mulVec_mem (K : Subfield CohField) (M : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hM : ∀ i j, M i j ∈ K) (u : Fin (w + 1) → CohField) (hu : ∀ j, u j ∈ K) (i : Fin (w + 1)) :
    (M *ᵥ u) i ∈ K := by
  rw [Matrix.mulVec, dotProduct]
  exact K.sum_mem fun j _ => K.mul_mem (hM i j) (hu j)

end Small

section Exact

variable {w : ℕ} (S : ℕ)

theorem entering_exact_abstract
    (X D0 DB T' : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (tt v Δ Dcol e : Fin (w + 1) → CohField)
    (hX : ∀ i j, X i j ∈ centralOtherRaws S) (hD0 : ∀ i j, D0 i j ∈ centralOtherRaws S)
    (hT : ∀ i j, T' i j ∈ centralOtherRaws S) (hv : ∀ j, v j ∈ centralOtherRaws S)
    (htt : ∀ j, tt j ∈ centralOtherRaws S)
    (hΔ : ∀ j, centralInfinity S (Δ j) < 1) (he : ∀ j, centralInfinity S (e j) < 1)
    (hDcol : Dcol = D0 *ᵥ tt + e) (hDB : DB = D0)
    (hE : X *ᵥ (T' *ᵥ (D0 *ᵥ v)) + DB *ᵥ (connMat Δ *ᵥ v) + X *ᵥ (connMat Dcol *ᵥ v) +
        (2 : CohField) • (X *ᵥ (connMat Δ *ᵥ v)) - connMat Δ *ᵥ (D0 *ᵥ v) = 0) :
    X *ᵥ (T' *ᵥ (D0 *ᵥ v)) + X *ᵥ (connMat (D0 *ᵥ tt) *ᵥ v) = 0 := by
  subst hDcol
  rw [hDB] at hE
  have hreg (M : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
      (hM : ∀ i j, M i j ∈ centralOtherRaws S) : ∀ i j, centralInfinity S (M i j) ≤ 1 :=
    fun i j => central_infinity_other (hM i j)
  have hvreg : ∀ j, centralInfinity S (v j) ≤ 1 := fun j => central_infinity_other (hv j)
  have hD0v : ∀ j, (D0 *ᵥ v) j ∈ centralOtherRaws S := mulVec_mem _ D0 hD0 v hv
  have hD0vreg : ∀ j, centralInfinity S ((D0 *ᵥ v) j) ≤ 1 := fun j => central_infinity_other (hD0v j)
  have hcΔ := connMat_small S Δ hΔ
  have hce := connMat_small S e he
  have hs1 : ∀ i, centralInfinity S ((D0 *ᵥ (connMat Δ *ᵥ v)) i) < 1 := fun i =>
    mulVec_small_left S D0 (hreg D0 hD0) _ (fun j => mulVec_small_right S _ hcΔ v hvreg j) i
  have hs2 : ∀ i, centralInfinity S ((X *ᵥ (connMat e *ᵥ v)) i) < 1 := fun i =>
    mulVec_small_left S X (hreg X hX) _ (fun j => mulVec_small_right S _ hce v hvreg j) i
  have hs3 : ∀ i, centralInfinity S ((X *ᵥ (connMat Δ *ᵥ v)) i) < 1 := fun i =>
    mulVec_small_left S X (hreg X hX) _ (fun j => mulVec_small_right S _ hcΔ v hvreg j) i
  have hs4 : ∀ i, centralInfinity S ((connMat Δ *ᵥ (D0 *ᵥ v)) i) < 1 := fun i =>
    mulVec_small_right S _ hcΔ _ hD0vreg i
  -- the exact part
  have hA : ∀ i, (X *ᵥ (T' *ᵥ (D0 *ᵥ v)) + X *ᵥ (connMat (D0 *ᵥ tt) *ᵥ v)) i ∈
      centralOtherRaws S := by
    intro i
    rw [Pi.add_apply]
    refine (centralOtherRaws S).add_mem (mulVec_mem _ X hX _ (mulVec_mem _ T' hT _ hD0v) i)
      (mulVec_mem _ X hX _ (mulVec_mem _ _ (connMat_mem _ _ (mulVec_mem _ D0 hD0 tt htt)) v hv) i)
  have hsum : (X *ᵥ (T' *ᵥ (D0 *ᵥ v)) + X *ᵥ (connMat (D0 *ᵥ tt) *ᵥ v)) =
      -(D0 *ᵥ (connMat Δ *ᵥ v) + X *ᵥ (connMat e *ᵥ v) + (2 : CohField) • (X *ᵥ (connMat Δ *ᵥ v)) -
        connMat Δ *ᵥ (D0 *ᵥ v)) := by
    rw [connMat_add] at hE
    simp only [Matrix.add_mulVec, Matrix.mulVec_add] at hE
    rw [← sub_eq_zero]
    rw [← hE]
    abel
  funext i
  have hi := congrFun hsum i
  have hsmall : centralInfinity S ((-(D0 *ᵥ (connMat Δ *ᵥ v) + X *ᵥ (connMat e *ᵥ v) +
      (2 : CohField) • (X *ᵥ (connMat Δ *ᵥ v)) - connMat Δ *ᵥ (D0 *ᵥ v))) i) < 1 := by
    simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Valuation.map_neg]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ (hs4 i))
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (hs1 i) (hs2 i))
    · rw [map_mul]
      have h2 : centralInfinity S (2 : CohField) ≤ 1 := by
        have : (2 : CohField) = 1 + 1 := by norm_num
        rw [this]
        exact (Valuation.map_add _ _ _).trans (max_le (by simp) (by simp))
      exact (mul_le_mul' h2 le_rfl).trans_lt (by simpa using hs3 i)
  have hz := omit_small_zero S (hA i) (by rw [Pi.add_apply] at hi ⊢; rw [hi]; exact hsmall)
  simpa using hz

end Exact

end SkewRestorationBash
