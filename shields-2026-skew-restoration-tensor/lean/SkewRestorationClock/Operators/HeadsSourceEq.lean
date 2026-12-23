/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsSourceEq.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.HeadsSourceCol

/-!
# Two source heads with the same corner are equal

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:neighbors`): "On the source it vanishes because both end sites there are the one
nonspanning choice."

For a source board `L` with the inclusions of `lem:include` at two windows `a`, `b`, in both
readings, the principal `𝒦`-blocks at `a` and `b` agree off the corner (first row and last column
inclusions, `kblock_first_row`, `kblock_last_col`).  Hence they are equal when the corners agree
(`kblock_eq_of_corner`), and so are the heads of the projection (`head_eq_of_corner`).  Two
nonspanning windows have both corners zero (`corner_zero_of_omit`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon

theorem blk_projOpOf_eq_kOp_mul {K : Type*} [Field K] {m : ℕ}
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (H U U' : K⟦X⟧) {a w : ℕ}
    (hw : a + (w + 1) ≤ m + 1) (hc1 : IsCut L a) (hc2 : IsCut L (a + (w + 1)))
    (hU : constantCoeff U ≠ 0) (hU' : constantCoeff U' ≠ 0) :
    blk (projOpOf L H U) a a (w + 1) =
      blk (kOp L U U') a a (w + 1) * mulMat w (U' * (H * U)) := by
  have hK := blk_kOp L U U' hU hw hc1 hc2
  have hP := blk_projOpOf L H U hw hc1 hc2
  have e2 : mulMat w U'⁻¹ * mulMat w (U' * (H * U)) = mulMat w (H * U) := by
    rw [← mulMat_mul, ← mul_assoc, PowerSeries.inv_mul_cancel U' hU', one_mul]
  rw [hP, hK]
  unfold kOp
  rw [Matrix.mul_assoc (mulMat w U⁻¹ * blk L a a (w + 1)) (mulMat w U'⁻¹), e2, Matrix.mul_assoc]

/-- **The principal `𝒦`-blocks at two windows with the same corner are equal.** -/
theorem kblock_eq_of_corner {m w a b a' b' : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I C' I' : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (hL' : IsPaddedInverse (mulMat m jtSeries) (antiT L) C' I')
    (h0 : (0 : Fin (m + 1)) ∉ C) (h0' : (0 : Fin (m + 1)) ∉ C')
    (ha : a + (w + 1) + a' = m + 1) (hb : b + (w + 1) + b' = m + 1)
    (hca : IsCut L a) (hca' : IsCut L (a + (w + 1))) (hcb : IsCut L b)
    (hcb' : IsCut L (b + (w + 1))) (hc0 : IsCut L (w + 1)) (hc0' : IsCut (antiT L) (w + 1))
    (hIa : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ I) ⊆
      Finset.univ.filter fun j => winEmb a w (by omega) j ∈ I)
    (hCa : (Finset.univ.filter fun j => winEmb a w (by omega) j ∈ C) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ C))
    (hIb : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ I) ⊆
      Finset.univ.filter fun j => winEmb b w (by omega) j ∈ I)
    (hCb : (Finset.univ.filter fun j => winEmb b w (by omega) j ∈ C) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ C))
    (hIa' : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ I') ⊆
      Finset.univ.filter fun j => winEmb a' w (by omega) j ∈ I')
    (hCa' : (Finset.univ.filter fun j => winEmb a' w (by omega) j ∈ C') ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ C'))
    (hIb' : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ I') ⊆
      Finset.univ.filter fun j => winEmb b' w (by omega) j ∈ I')
    (hCb' : (Finset.univ.filter fun j => winEmb b' w (by omega) j ∈ C') ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ C'))
    (hcorner : blk L a a (w + 1) 0 (Fin.last w) = blk L b b (w + 1) 0 (Fin.last w)) :
    kOp (blk L a a (w + 1)) (unitU m L jtSeries) (unitU m (antiT L) jtSeries) =
      kOp (blk L b b (w + 1)) (unitU m L jtSeries) (unitU m (antiT L) jtSeries) := by
  have hUc : constantCoeff (unitU m L jtSeries) = 1 := constantCoeff_unitU _ _ (hL.row_eq_zero 0 h0)
  have hUc' : constantCoeff (unitU m (antiT L) jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hL'.row_eq_zero 0 h0')
  have hagree := unitU_blk_agree (H := jtSeries) L (w := w) (by omega) hc0
  have hagree' := unitU_blk_agree (H := jtSeries) (antiT L) (w := w) (by omega) hc0'
  ext i j
  by_cases hi : i = 0
  · by_cases hj : j = Fin.last w
    · subst hi; subst hj
      rw [kOp_corner _ _ _ hUc hUc', kOp_corner _ _ _ hUc hUc', hcorner]
    · have x1 := kblock_last_col hL' h0' ha hca hca' hc0' (unitU m L jtSeries)
        (unitU m (antiT L) jtSeries) hagree' hIa' hCa' i j hj
      have x2 := kblock_last_col hL' h0' hb hcb hcb' hc0' (unitU m L jtSeries)
        (unitU m (antiT L) jtSeries) hagree' hIb' hCb' i j hj
      rw [x1, x2]
  · have x1 := kblock_first_row hL h0 (by omega) hca hca' hc0 (unitU m L jtSeries)
      (unitU m (antiT L) jtSeries) hagree hIa hCa i hi j
    have x2 := kblock_first_row hL h0 (by omega) hcb hcb' hc0 (unitU m L jtSeries)
      (unitU m (antiT L) jtSeries) hagree hIb hCb i hi j
    rw [x1, x2]

/-- **Two source heads of the projection with the same corner are equal.** -/
theorem head_eq_of_corner {m w a b : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (h0 : (0 : Fin (m + 1)) ∉ C) (hlastI : Fin.last m ∉ I)
    (hwa : a + (w + 1) ≤ m + 1) (hwb : b + (w + 1) ≤ m + 1)
    (hca : IsCut L a) (hca' : IsCut L (a + (w + 1))) (hcb : IsCut L b)
    (hcb' : IsCut L (b + (w + 1)))
    (hK : kOp (blk L a a (w + 1)) (unitU m L jtSeries) (unitU m (antiT L) jtSeries) =
      kOp (blk L b b (w + 1)) (unitU m L jtSeries) (unitU m (antiT L) jtSeries)) :
    blk (projOp m L jtSeries) a a (w + 1) = blk (projOp m L jtSeries) b b (w + 1) := by
  obtain ⟨hL', h0', -⟩ := board_antiT hL h0 hlastI
  have hUc : constantCoeff (unitU m L jtSeries) = 1 := constantCoeff_unitU _ _ (hL.row_eq_zero 0 h0)
  have hUc' : constantCoeff (unitU m (antiT L) jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hL'.row_eq_zero 0 h0')
  have n1 : constantCoeff (unitU m L jtSeries) ≠ 0 := by rw [hUc]; exact one_ne_zero
  have n2 : constantCoeff (unitU m (antiT L) jtSeries) ≠ 0 := by rw [hUc']; exact one_ne_zero
  have ea := blk_projOpOf_eq_kOp_mul L jtSeries (unitU m L jtSeries) (unitU m (antiT L) jtSeries)
    hwa hca hca' n1 n2
  have eb := blk_projOpOf_eq_kOp_mul L jtSeries (unitU m L jtSeries) (unitU m (antiT L) jtSeries)
    hwb hcb hcb' n1 n2
  rw [blk_kOp L _ _ n1 hwa hca hca'] at ea
  rw [blk_kOp L _ _ n1 hwb hcb hcb'] at eb
  change blk (projOpOf L jtSeries (unitU m L jtSeries)) a a (w + 1) =
    blk (projOpOf L jtSeries (unitU m L jtSeries)) b b (w + 1)
  rw [ea, eb, hK]

end SkewRestorationClock.Operators
