/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/StarDuality.lean (adjoint of the principal block: blk_projOp_antiT_adj for the source-end action)
import SkewRestorationClock.Operators.HeadBorder
import SkewRestorationClock.Operators.Adjoint
import SkewRestorationClock.Operators.UniqueEndGauge

/-!
# Star duality of the principal blocks

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `eq:head-split`, `lem:transverse`): the minus reading at the index `M - i` is the
adjoint of the plus reading at `i` (`B_{M-i}^- = (B_i^+)^*`).

With the Gram matrix `G` of `W = H U U'` (`U`, `U'` the gauges of `L` and of its reflection), the
adjoint is `Y^* = M_{1/W} (antiT Y) M_W` (`adj_eq_antiT`).  For a window `[a, a + w]` of `L` with
cuts at both ends and the reflected window `[a', a' + w]` of `antiT L` (`a + (w + 1) + a' = m + 1`),
the principal block of the projection of `antiT L` is the adjoint of that of `L`
(`blk_projOp_antiT_adj`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

variable {K : Type*} [Field K] {w : ℕ}

/-- The adjoint for the Gram matrix of `W` is the antidiagonal transpose conjugated by `M_W`. -/
theorem adj_eq_antiT {W : K⟦X⟧} (hW : constantCoeff W ≠ 0)
    (B : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    adj (gram w W) B = mulMat w W⁻¹ * antiT B * mulMat w W := by
  have hGu := isUnit_det_gram (w := w) hW
  have hG : gram w W = (mulMat w W).submatrix Fin.rev id := gram_eq_submatrix W
  have hinv : mulMat w W * mulMat w W⁻¹ = 1 := by
    rw [← mulMat_mul, PowerSeries.mul_inv_cancel W hW, mulMat_one]
  have key : gram w W * (mulMat w W⁻¹ * antiT B * mulMat w W) = B.transpose * gram w W := by
    rw [hG]
    have e1 : ((mulMat w W).submatrix Fin.rev id) * (mulMat w W⁻¹ * antiT B * mulMat w W) =
        ((mulMat w W * (mulMat w W⁻¹ * antiT B * mulMat w W)).submatrix Fin.rev id) := by
      ext i j
      simp [Matrix.mul_apply]
    have e2 : mulMat w W * (mulMat w W⁻¹ * antiT B * mulMat w W) = antiT B * mulMat w W := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
    rw [e1, e2]
    ext i j
    simp only [Matrix.submatrix_apply, id, Matrix.mul_apply, antiT_apply, Matrix.transpose_apply,
      Fin.rev_rev]
    refine Eq.trans ?_ (Equiv.sum_comp Fin.revPerm (fun k => B k i * mulMat w W (Fin.rev k) j))
    exact Finset.sum_congr rfl fun x _ => by simp [Fin.rev_rev]
  have : adj (gram w W) B = (gram w W)⁻¹ * (gram w W * (mulMat w W⁻¹ * antiT B * mulMat w W)) := by
    rw [key]; unfold adj; rw [Matrix.mul_assoc]
  rw [this, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hGu, Matrix.one_mul]


/-- **The block of the projection of the reflection is the adjoint.**  `a + (w + 1) + a' = m + 1`;
both windows are cut in both readings. -/
theorem blk_projOp_antiT_adj {m a a' : ℕ} (hmwa : a + (w + 1) + a' = m + 1)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (c1 : IsCut L a) (c2 : IsCut L (a + (w + 1)))
    (k1 : IsCut (antiT L) a') (k2 : IsCut (antiT L) (a' + (w + 1)))
    (hU : constantCoeff (unitU m L jtSeries) ≠ 0)
    (hU' : constantCoeff (unitU m (antiT L) jtSeries) ≠ 0) :
    blk (projOp m (antiT L) jtSeries) a' a' (w + 1) =
      adj (gram w (jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries))
        (blk (projOp m L jtSeries) a a (w + 1)) := by
  have hH : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by
    rw [constantCoeff_jtSeries]; exact one_ne_zero
  set U := unitU m L jtSeries with hUdef
  set U' := unitU m (antiT L) jtSeries with hU'def
  set W : LambdaField⟦X⟧ := jtSeries * U * U' with hWdef
  have hW : constantCoeff W ≠ 0 := by
    rw [hWdef, map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero hH hU) hU'
  have hGu := isUnit_det_gram (w := w) hW
  have e1 : blk (projOp m L jtSeries) a a (w + 1) =
      mulMat w U⁻¹ * blk L a a (w + 1) * mulMat w (jtSeries * U) :=
    blk_projOpOf L jtSeries U (by omega) c1 c2
  have e2 : blk (projOp m (antiT L) jtSeries) a' a' (w + 1) =
      mulMat w U'⁻¹ * blk (antiT L) a' a' (w + 1) * mulMat w (jtSeries * U') :=
    blk_projOpOf (antiT L) jtSeries U' (by omega) k1 k2
  rw [e1, e2, blk_antiT L hmwa, adj_mul hGu, adj_mul hGu, adj_mulMat hGu, adj_mulMat hGu,
    adj_eq_antiT hW]
  have hHU : constantCoeff (jtSeries * U) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hH hU
  have s1 : jtSeries * U * W⁻¹ = U'⁻¹ := by
    rw [hWdef, PowerSeries.mul_inv_rev, mul_left_comm, PowerSeries.mul_inv_cancel _ hHU, mul_one]
  have s2 : W * U⁻¹ = jtSeries * U' := by
    rw [hWdef, mul_assoc jtSeries U U', mul_comm U U', ← mul_assoc, mul_assoc,
      PowerSeries.mul_inv_cancel _ hU, mul_one]
  have e3 : mulMat w (jtSeries * U) * (mulMat w W⁻¹ * antiT (blk L a a (w + 1)) * mulMat w W *
      mulMat w U⁻¹) = (mulMat w (jtSeries * U) * mulMat w W⁻¹) * antiT (blk L a a (w + 1)) *
        (mulMat w W * mulMat w U⁻¹) := by
    simp only [Matrix.mul_assoc]
  rw [e3, ← mulMat_mul, ← mulMat_mul, s1, s2]


/-- **The last column of a matrix dual to one with a top first row.**  If `D = -D'^*` and the first row
of `D'` vanishes above `d` and not at `d`, the last column of `D` vanishes above row `w - d` and not at
row `w - d` (the order of `D e_w` is exactly `w - d`). -/
theorem lastCol_of_dual {W : K⟦X⟧} (hW : constantCoeff W ≠ 0)
    (D D' : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (hD : D = -adj (gram w W) D') {d : ℕ}
    (hdw : d ≤ w) (hz : ∀ y : Fin (w + 1), d < (y : ℕ) → D' 0 y = 0)
    (hd : D' 0 ⟨d, by omega⟩ ≠ 0) :
    (∀ i : Fin (w + 1), (i : ℕ) < w - d → D i (Fin.last w) = 0) ∧
      D ⟨w - d, by omega⟩ (Fin.last w) ≠ 0 := by
  have hD' : ∀ i : Fin (w + 1), D i (Fin.last w) =
      -(constantCoeff W * ∑ k : Fin (w + 1),
        (if (k : ℕ) ≤ i then coeff ((i : ℕ) - k) W⁻¹ else 0) * D' 0 (Fin.rev k)) := by
    intro i
    rw [hD, adj_eq_antiT hW, Matrix.neg_apply, Matrix.mul_apply]
    congr 1
    rw [Finset.sum_eq_single (Fin.last w)]
    · rw [mulMat_apply, if_pos le_rfl, Fin.val_last, Nat.sub_self, coeff_zero_eq_constantCoeff_apply,
        mul_comm, Matrix.mul_apply]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [antiT_apply]
    · intro l _ hl
      rw [mulMat_apply, if_neg, mul_zero]
      have : (l : ℕ) < w := by
        have := l.2
        have h2 : (l : ℕ) ≠ w := fun h => hl (Fin.ext (by simpa using h))
        omega
      rw [Fin.val_last]; omega
    · intro h; exact absurd (Finset.mem_univ _) h
  have hW0 : constantCoeff W ≠ 0 := hW
  have hi0 : coeff 0 (W⁻¹ : K⟦X⟧) ≠ 0 := by
    rw [coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv]
    exact inv_ne_zero hW
  constructor
  · intro i hi
    rw [hD', Finset.sum_eq_zero, mul_zero, neg_zero]
    intro k _
    by_cases hk : (k : ℕ) ≤ i
    · rw [hz _ (by simp only [Fin.val_rev]; omega), mul_zero]
    · rw [if_neg hk, zero_mul]
  · rw [hD']
    have hsum : ∑ k : Fin (w + 1), (if (k : ℕ) ≤ w - d then coeff (w - d - (k : ℕ)) W⁻¹ else 0) *
        D' 0 (Fin.rev k) = coeff 0 W⁻¹ * D' 0 ⟨d, by omega⟩ := by
      rw [Finset.sum_eq_single (⟨w - d, by omega⟩ : Fin (w + 1))]
      · simp only [le_refl, if_true, Nat.sub_self]
        congr 2
        apply Fin.ext; simp only [Fin.val_rev]; omega
      · intro k _ hk
        by_cases hkl : (k : ℕ) ≤ w - d
        · have : (k : ℕ) < w - d := by
            have : (k : ℕ) ≠ w - d := fun h => hk (Fin.ext h)
            omega
          rw [hz _ (by simp only [Fin.val_rev]; omega), mul_zero]
        · rw [if_neg hkl, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [] at hsum ⊢
    rw [hsum]
    exact neg_ne_zero.mpr (mul_ne_zero hW0 (mul_ne_zero hi0 hd))


/-- **The signed difference of the readings is dual across the reflected index.**  For
`a + (w + 1) + a' = m + 1` and cuts of both readings at both windows,
`D_{a'} = -D_a^*` for `D_a = blk (projOp L) a a - blk (projOp (antiT L)) a a`. -/
theorem diff_dual {m a a' : ℕ} (hmwa : a + (w + 1) + a' = m + 1)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (c1 : IsCut L a) (c2 : IsCut L (a + (w + 1)))
    (k1 : IsCut (antiT L) a') (k2 : IsCut (antiT L) (a' + (w + 1)))
    (c1' : IsCut L a') (c2' : IsCut L (a' + (w + 1)))
    (k1' : IsCut (antiT L) a) (k2' : IsCut (antiT L) (a + (w + 1)))
    (hU : constantCoeff (unitU m L jtSeries) ≠ 0)
    (hU' : constantCoeff (unitU m (antiT L) jtSeries) ≠ 0) :
    blk (projOp m L jtSeries) a' a' (w + 1) - blk (projOp m (antiT L) jtSeries) a' a' (w + 1) =
      -adj (gram w (jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries))
        (blk (projOp m L jtSeries) a a (w + 1) - blk (projOp m (antiT L) jtSeries) a a (w + 1)) := by
  have h1 := blk_projOp_antiT_adj (w := w) hmwa c1 c2 k1 k2 hU hU'
  have h2 := blk_projOp_antiT_adj (w := w) (L := antiT L) (a := a) (a' := a') hmwa
    (by simpa using k1') (by simpa using k2') (by rw [antiT_antiT]; exact c1')
    (by rw [antiT_antiT]; exact c2') hU' (by rw [antiT_antiT]; exact hU)
  rw [antiT_antiT] at h2
  have hW : jtSeries * unitU m (antiT L) jtSeries * unitU m L jtSeries =
      jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries := by ring
  rw [hW] at h2
  rw [h1, h2, adj_sub, neg_sub]


/-- **The block of the projection of `L` at the reflected window is the adjoint of that of the
reflection** (the plus reading at `M - i` is the adjoint of the minus reading at `i`). -/
theorem blk_projOp_adj_antiT {m a a' : ℕ} (hmwa : a + (w + 1) + a' = m + 1)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (c1' : IsCut L a') (c2' : IsCut L (a' + (w + 1)))
    (k1 : IsCut (antiT L) a') (k2 : IsCut (antiT L) (a' + (w + 1)))
    (k1' : IsCut (antiT L) a) (k2' : IsCut (antiT L) (a + (w + 1)))
    (hU : constantCoeff (unitU m L jtSeries) ≠ 0)
    (hU' : constantCoeff (unitU m (antiT L) jtSeries) ≠ 0) :
    blk (projOp m L jtSeries) a' a' (w + 1) =
      adj (gram w (jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries))
        (blk (projOp m (antiT L) jtSeries) a a (w + 1)) := by
  have h2 := blk_projOp_antiT_adj (w := w) (L := antiT L) (a := a) (a' := a') hmwa
    (by simpa using k1') (by simpa using k2') (by rw [antiT_antiT]; exact c1')
    (by rw [antiT_antiT]; exact c2') hU' (by rw [antiT_antiT]; exact hU)
  rw [antiT_antiT] at h2
  have hW : jtSeries * unitU m (antiT L) jtSeries * unitU m L jtSeries =
      jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries := by ring
  rw [hW] at h2
  exact h2

end SkewRestorationClock.Operators
