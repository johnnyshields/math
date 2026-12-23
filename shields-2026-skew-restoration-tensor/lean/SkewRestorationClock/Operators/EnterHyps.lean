/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/EnterHyps.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.HeadsEnter
import SkewRestorationClock.Operators.HeadsSourceEq
import SkewRestorationClock.Operators.SourceBlock
import SkewRestorationClock.Ribbon.Paired

/-!
# The hypotheses of `lem:enter` on actual heads: first rows and opposite differences

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:enter`): "The nonfirst differences are opposite since the source satisfies
`lem:include`."

For a board `L` with the inclusions of `lem:include` at the window `a` (both readings), the principal
projection block at `a` differs from the initial one in the first row only (`proj_blk_row_eq`:
`kblock_first_row` and `P_J = 𝒦_J M_{U'(HU)}`).  The initial projection block has a zero first row
(`proj_blk_first_row_zero`).  For the mate, the sum of the two readings is the source sum
(`common_P_sum`), so the mate's nonfirst differences are opposite (`enter_hopp`): the hypotheses `hAp`,
`hAm`, `hopp` of `enter_decomposition` and `lem_enter_comm`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix PowerSeries SkewRestorationClock.Ribbon

section Rows

variable {m w a : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
  {C I C' I' : Finset (Fin (m + 1))}

/-- **The initial projection block has zero first row.** -/
theorem proj_blk_first_row_zero (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (h0 : (0 : Fin (m + 1)) ∉ C) (hwm : 0 + (w + 1) ≤ m + 1) (hc0 : IsCut L (w + 1)) (j : Fin (w + 1)) :
    blk (projOp m L jtSeries) 0 0 (w + 1) 0 j = 0 := by
  have hU : constantCoeff (unitU m L jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL.row_eq_zero 0 h0)]; exact one_ne_zero
  unfold projOp
  rw [blk_projOpOf L _ _ hwm (fun k l hk _ => absurd hk (Nat.not_lt_zero _)) (by simpa using hc0)]
  have h1 : ∀ k, blk L 0 0 (w + 1) 0 k = 0 := fun k => by
    rw [blk_apply_win L hwm]
    exact hL.row_eq_zero _ (by simpa [winEmb] using h0) _
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_zero, zero_mul]
  intro l _
  by_cases hl : l = 0
  · subst hl
    rw [h1 k, mul_zero]
  · have : mulMat w (unitU m L jtSeries)⁻¹ 0 l = 0 := by
      rw [mulMat_apply, if_neg]
      intro h
      exact hl (Fin.ext (by simp at h ⊢; omega))
    rw [this, zero_mul]

/-- **The principal projection block differs from the initial one in the first row only.** -/
theorem proj_blk_row_eq (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (hL' : IsPaddedInverse (mulMat m jtSeries) (antiT L) C' I')
    (h0 : (0 : Fin (m + 1)) ∉ C) (h0' : (0 : Fin (m + 1)) ∉ C') (hwa : a + (w + 1) ≤ m + 1)
    (hc1 : IsCut L a) (hc2 : IsCut L (a + (w + 1))) (hc0 : IsCut L (w + 1))
    (hI : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ I) ⊆
      Finset.univ.filter fun j => winEmb a w hwa j ∈ I)
    (hC : (Finset.univ.filter fun j => winEmb a w hwa j ∈ C) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ C)) :
    ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      blk (projOp m L jtSeries) a a (w + 1) i j = blk (projOp m L jtSeries) 0 0 (w + 1) i j := by
  intro i hi j
  have hwm : w + 1 ≤ m + 1 := by omega
  have hUc : constantCoeff (unitU m L jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL.row_eq_zero 0 h0)]; exact one_ne_zero
  have hUc' : constantCoeff (unitU m (antiT L) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL'.row_eq_zero 0 h0')]; exact one_ne_zero
  have hcut0 : IsCut L 0 := fun k l hk _ => absurd hk (Nat.not_lt_zero _)
  have hagree := unitU_blk_agree (H := jtSeries) L hwm hc0
  have hK := kblock_first_row hL h0 hwa hc1 hc2 hc0 (unitU m L jtSeries)
    (unitU m (antiT L) jtSeries) hagree hI hC i hi
  unfold projOp
  rw [blk_projOpOf_eq_kOp_mul L jtSeries _ (unitU m (antiT L) jtSeries) hwa hc1 hc2 hUc hUc',
    blk_projOpOf_eq_kOp_mul L jtSeries _ (unitU m (antiT L) jtSeries) (by omega) hcut0
      (by simpa using hc0) hUc hUc',
    blk_kOp L _ _ hUc hwa hc1 hc2, blk_kOp L _ _ hUc (by omega) hcut0 (by simpa using hc0),
    Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hK k]

end Rows

/-- **`hAp`, `hAm`, `hopp` of `lem:enter` for the mate.**  The sum of the two readings' principal
projection blocks of the mate is that of the source (`common_P_sum`); the source differences have zero
rows `i ≥ 1` in each reading, so the nonfirst differences of the mate are opposite. -/
theorem enter_hopp {m w a : ℕ} {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hwa : a + (w + 1) ≤ m + 1)
    (cF1 : IsCut LF a) (cF2 : IsCut LF (a + (w + 1))) (cF0 : IsCut LF (w + 1))
    (cG1 : IsCut (antiT LF) a) (cG2 : IsCut (antiT LF) (a + (w + 1)))
    (cG0 : IsCut (antiT LF) (w + 1))
    (cH0 : IsCut LH (w + 1)) (cK0 : IsCut (antiT LH) (w + 1))
    (hIp : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ IF) ⊆
      Finset.univ.filter fun j => winEmb a w hwa j ∈ IF)
    (hCp : (Finset.univ.filter fun j => winEmb a w hwa j ∈ CF) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CF))
    (hIm : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CF.map Fin.revPerm.toEmbedding) ⊆
      Finset.univ.filter fun j => winEmb a w hwa j ∈ CF.map Fin.revPerm.toEmbedding)
    (hCm : (Finset.univ.filter fun j => winEmb a w hwa j ∈ IF.map Fin.revPerm.toEmbedding) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈
        IF.map Fin.revPerm.toEmbedding)) :
    (∀ j, blk (projOp m LH jtSeries) 0 0 (w + 1) 0 j = 0) ∧
      (∀ j, blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1) 0 j = 0) ∧
      ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
        (blk (projOp m LH jtSeries) a a (w + 1) - blk (projOp m LH jtSeries) 0 0 (w + 1)) i j +
          (blk (projOp m (antiT LH) jtSeries) a a (w + 1) -
            blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1)) i j = 0 := by
  obtain ⟨hF', h0F', -⟩ := board_antiT hF h0F hlastF
  obtain ⟨hH', h0H', -⟩ := board_antiT hH h0H hlastH
  have hH0 : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hsum := common_P_sum hF hH h0F h0H hlastF hlastH hH0 hχ (exists_letter_derivation m)
    (exists_variation m)
  have hblk : ∀ c : ℕ, blk (projOp m LH jtSeries) c c (w + 1) +
      blk (projOp m (antiT LH) jtSeries) c c (w + 1) =
      blk (projOp m LF jtSeries) c c (w + 1) + blk (projOp m (antiT LF) jtSeries) c c (w + 1) := by
    intro c
    rw [← blk_add, ← blk_add, hsum]
  have hwm : 0 + (w + 1) ≤ m + 1 := by omega
  refine ⟨proj_blk_first_row_zero hH h0H hwm cH0, proj_blk_first_row_zero hH' h0H' hwm cK0, ?_⟩
  intro i hi j
  have r1 := proj_blk_row_eq hF hF' h0F h0F' hwa cF1 cF2 cF0 hIp hCp i hi j
  have r2 := proj_blk_row_eq (L := antiT LF) (C' := CF) (I' := IF) hF'
    (by rw [antiT_antiT]; exact hF) h0F' h0F hwa cG1 cG2 cG0 hIm hCm i hi j
  have ha := congrFun (congrFun (hblk a) i) j
  have h0 := congrFun (congrFun (hblk 0) i) j
  simp only [Matrix.add_apply, Matrix.sub_apply] at ha h0 ⊢
  linear_combination ha - h0 + r1 + r2

end SkewRestorationClock.Operators
