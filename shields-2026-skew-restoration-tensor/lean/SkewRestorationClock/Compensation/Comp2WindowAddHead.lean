/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2WindowAddHead.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2WindowAdd
import SkewRestorationClock.Compensation.Comp2HeadDevDiff

/-!
# The deviation vanishes at a head with one more column seat and one more row seat

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:include`) for a head whose flags are the initial flags with the column seat `0` restored and
one row seat `k` added: `headDev_zero_of_added_seat`.  The window block is then the first window
block plus the creation column times `(h_k)^{-1} e_k` (`padded_add_seat`), and the creation column
is the coefficient vector of the exterior gauge (`coeffVec_unitU_first_window`).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewAreaInduction SkewRestorationClock.Operators SkewRestorationClock.Cell
  SkewRestorationClock.Domino PowerSeries
open scoped Matrix

section Head

variable {M : ℕ} {L : Matrix (Fin (M + 1)) (Fin (M + 1)) LambdaField}

/-- **The coefficient vector of the exterior gauge is the creation column of the first window.** -/
theorem coeffVec_unitU_first_window {w : ℕ} (hw0 : 0 + (w + 1) ≤ M + 1) (hc1 : IsCut L (w + 1)) :
    coeffVec w (unitU M L jtSeries) =
      creationCol (mulMat w jtSeries) (blk L 0 0 (w + 1)) 0 := by
  ext n
  have hn := n.isLt
  have hnM : (n : ℕ) < M + 1 := by omega
  have hcoef : coeff (n : ℕ) (unitU M L jtSeries) =
      coeff (n : ℕ) (1 : LambdaField⟦X⟧) -
        ∑ j : Fin (M + 1), L ⟨n, hnM⟩ j * coeff (j : ℕ) jtSeries := by
    unfold unitU
    rw [map_sub, coeff_ofVec_of_lt _ hnM]
    simp [Matrix.mulVec, dotProduct, coeffVec]
  have hnE : winEmb 0 w hw0 n = ⟨n, hnM⟩ := Fin.ext (by simp [winEmb])
  have hzero : ∀ x ∈ (Finset.univ : Finset (Fin (M + 1))),
      x ∉ Finset.univ.image (winEmb 0 w hw0) → L ⟨n, hnM⟩ x * coeff (x : ℕ) jtSeries = 0 := by
    intro x _ hx
    have hxw : w + 1 ≤ (x : ℕ) := by
      by_contra hlt
      apply hx
      refine Finset.mem_image.mpr ⟨⟨x, by omega⟩, Finset.mem_univ _, ?_⟩
      exact Fin.ext (by simp [winEmb])
    have h1 := hc1 n x (by omega) hxw
    have h2 : Operators.ext L n x = L ⟨n, hnM⟩ x := ext_fin L ⟨n, hnM⟩ x
    rw [h1] at h2
    rw [← h2, zero_mul]
  have hsum : ∑ j : Fin (M + 1), L ⟨n, hnM⟩ j * coeff (j : ℕ) jtSeries =
      ∑ j : Fin (w + 1), blk L 0 0 (w + 1) n j * coeff (j : ℕ) jtSeries := by
    calc ∑ j : Fin (M + 1), L ⟨n, hnM⟩ j * coeff (j : ℕ) jtSeries
        = ∑ x ∈ Finset.univ.image (winEmb 0 w hw0), L ⟨n, hnM⟩ x * coeff (x : ℕ) jtSeries :=
          (Finset.sum_subset (Finset.subset_univ _) hzero).symm
      _ = ∑ j : Fin (w + 1),
            L ⟨n, hnM⟩ (winEmb 0 w hw0 j) * coeff (winEmb 0 w hw0 j : ℕ) jtSeries :=
          Finset.sum_image fun a _ b _ h => winEmb_injective 0 w hw0 h
      _ = _ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [blk_apply_win L hw0 n j, hnE]
          simp [winEmb]
  simp only [coeffVec_apply, creationCol, mulMat_apply, hcoef, hsum, coeff_one]
  simp

/-- **The window block at an added seat is the first window block plus the creation column times
`(h_k)^{-1} e_k`.** -/
theorem window_eq_of_added_seat {C I : Finset (Fin (M + 1))} {w p j : ℕ}
    (hL : IsPaddedInverse (mulMat M jtSeries) L C I) (h0 : (0 : Fin (M + 1)) ∉ C)
    (hwin : j * p + (w + 1) ≤ M + 1) (hw0 : 0 + (w + 1) ≤ M + 1) (hc1 : IsCut L (w + 1))
    (hca : IsCut L (j * p)) (hcb : IsCut L (j * p + (w + 1))) (k : Fin (w + 1))
    (hC : winSel (j * p) w hwin C = insert 0 (winSel 0 w hw0 C))
    (hI : winSel (j * p) w hwin I = insert k (winSel 0 w hw0 I))
    (hk : k ∉ winSel 0 w hw0 I) (hkc : ∀ c ∈ winSel 0 w hw0 C, (k : ℕ) < c)
    (hak : coeff (k : ℕ) jtSeries ≠ 0) :
    blk L (j * p) (j * p) (w + 1) =
      blk L 0 0 (w + 1) +
        Matrix.vecMulVec (creationCol (mulMat w jtSeries) (blk L 0 0 (w + 1)) 0)
          (seatRow (mulMat w jtSeries) 0 k) := by
  have hb0 := isPaddedInverse_blk hL hw0 (Operators.isCut_zero L) (by rwa [zero_add])
  have hbj := isPaddedInverse_blk hL hwin hca hcb
  change IsPaddedInverse (mulMat w jtSeries) (blk L 0 0 (w + 1)) (winSel 0 w hw0 C)
    (winSel 0 w hw0 I) at hb0
  change IsPaddedInverse (mulMat w jtSeries) (blk L (j * p) (j * p) (w + 1))
    (winSel (j * p) w hwin C) (winSel (j * p) w hwin I) at hbj
  rw [hC, hI] at hbj
  have hz : (0 : Fin (w + 1)) ∉ winSel 0 w hw0 C := by
    unfold winSel
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro h
    apply h0
    have : winEmb 0 w hw0 0 = (0 : Fin (M + 1)) := Fin.ext (by simp [winEmb])
    rwa [this] at h
  have hTk : ∀ c ∈ winSel 0 w hw0 C, mulMat w jtSeries k c = 0 := by
    intro c hc
    have := hkc c hc
    rw [mulMat_apply]
    simp only [ite_eq_right_iff]
    intro h; omega
  have ha : mulMat w jtSeries k 0 ≠ 0 := by
    simpa [mulMat_apply] using hak
  exact hbj.unique (padded_add_seat hb0 0 k hz hk hTk ha)

/-- **A head with the initial flags, the column seat `0` restored and one more row seat `k`, has
zero deviation.** -/
theorem headDev_zero_of_added_seat {C I : Finset (Fin (M + 1))} {w p j : ℕ}
    (hL : IsPaddedInverse (mulMat M jtSeries) L C I) (h0 : (0 : Fin (M + 1)) ∉ C)
    (hwin : j * p + (w + 1) ≤ M + 1) (hw0 : 0 + (w + 1) ≤ M + 1) (hc1 : IsCut L (w + 1))
    (hca : IsCut L (j * p)) (hcb : IsCut L (j * p + (w + 1))) (k : Fin (w + 1))
    (hC : winSel (j * p) w hwin C = insert 0 (winSel 0 w hw0 C))
    (hI : winSel (j * p) w hwin I = insert k (winSel 0 w hw0 I))
    (hk : k ∉ winSel 0 w hw0 I) (hkc : ∀ c ∈ winSel 0 w hw0 C, (k : ℕ) < c)
    (hak : coeff (k : ℕ) jtSeries ≠ 0) :
    headDev L p w j = 0 := by
  have heq := window_eq_of_added_seat hL h0 hwin hw0 hc1 hca hcb k hC hI hk hkc hak
  refine headDev_zero_of_window_diff hL h0 hwin hw0 hc1 hca hcb (seatRow (mulMat w jtSeries) 0 k) ?_
  rw [heq, coeffVec_unitU_first_window hw0 hc1]
  abel

end Head

end SkewRestorationClock.Compensation
