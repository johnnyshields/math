/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsCornerStat.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Operators.HeadsSrcCorner
import SkewRestorationClock.Operators.HeadsSourceEq
import SkewRestorationClock.Operators.SpanHeadChart

/-!
# Corners of the projection blocks, and the stationary corner pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`): "Partial fractions in `h_w` determine the two corners at each index as an unordered
pair"; "The paired principal sums agree and are stationary by the source strip".

`corner_projOp_blk`: the corner `(0, w)` of the principal projection block `P = M_{1/U} L M_{HU}` at
a
cut window is the corner of the window block of `L`.  `mate_corner_pair`: at a window with cuts in
the
four boards, the corners of the source heads `(a, b)` and of the mate heads `(c, d)` form the same
unordered pair (`source_mate_corner_data` without the chart).  `source_pair_stat`: if the corner
sums `a + b` of the source heads at two windows agree, so do the unordered pairs (the corners
satisfy
`∂ x = -x²`, `corner_pair_eq`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

theorem mul_mulMat_corner {w : ℕ} (X : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (g : PowerSeries LambdaField) :
    (X * mulMat w g) 0 (Fin.last w) = X 0 (Fin.last w) * PowerSeries.constantCoeff g := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last w)]
  · simp [mulMat_apply]
  · intro j _ hj
    have : ¬ (w ≤ (j : ℕ)) := by
      have h1 := j.2
      have h2 : (j : ℕ) ≠ w := fun h => hj (Fin.ext (by simpa using h))
      omega
    simp [mulMat_apply, this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem corner_projOp_blk {m a w : ℕ} {C I : Finset (Fin (m + 1))}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hw : a + (w + 1) ≤ m + 1) (c1 : IsCut L a) (c2 : IsCut L (a + (w + 1))) :
    blk (projOp m L jtSeries) a a (w + 1) 0 (Fin.last w) = blk L a a (w + 1) 0 (Fin.last w) := by
  have hU : constantCoeff (unitU m L jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hL.row_eq_zero 0 h0)
  have h1 : constantCoeff (1 : PowerSeries LambdaField) ≠ 0 := by simp
  have e := blk_projOpOf_eq_kOp_mul L jtSeries (unitU m L jtSeries) (U' := 1) hw c1 c2
    (by rw [hU]; exact one_ne_zero) h1
  unfold projOp
  rw [e, mul_mulMat_corner, blk_kOp L _ _ (by rw [hU]; exact one_ne_zero) hw c1 c2,
    kOp_corner _ _ _ hU (by simp)]
  simp [hU, constantCoeff_jtSeries]

/-- **The corners of the source heads and of the mate heads at a window form the same unordered
pair** (`source_mate_corner_data` for abstract boards). -/
theorem mate_corner_pair {m a w : ℕ} (hw0 : 0 < w) (hw : a + (w + 1) ≤ m + 1)
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : (0 : Fin (m + 1)) ∉ CF) (h0H : (0 : Fin (m + 1)) ∉ CH)
    (hlF : Fin.last m ∉ IF) (hlH : Fin.last m ∉ IH)
    (hK : kOp LF (unitU m LF jtSeries) (unitU m (antiT LF) jtSeries) +
        kOp (antiT LF) (unitU m (antiT LF) jtSeries) (unitU m LF jtSeries) =
      kOp LH (unitU m LH jtSeries) (unitU m (antiT LH) jtSeries) +
        kOp (antiT LH) (unitU m (antiT LH) jtSeries) (unitU m LH jtSeries))
    (cF : IsCut LF a) (cF' : IsCut LF (a + (w + 1))) (cFa : IsCut (antiT LF) a)
    (cFa' : IsCut (antiT LF) (a + (w + 1)))
    (cH : IsCut LH a) (cH' : IsCut LH (a + (w + 1))) (cHa : IsCut (antiT LH) a)
    (cHa' : IsCut (antiT LH) (a + (w + 1))) :
    ((blk LF a a (w + 1) 0 (Fin.last w) = blk LH a a (w + 1) 0 (Fin.last w) ∧
        blk (antiT LF) a a (w + 1) 0 (Fin.last w) = blk (antiT LH) a a (w + 1) 0 (Fin.last w)) ∨
      (blk LF a a (w + 1) 0 (Fin.last w) = blk (antiT LH) a a (w + 1) 0 (Fin.last w) ∧
        blk (antiT LF) a a (w + 1) 0 (Fin.last w) = blk LH a a (w + 1) 0 (Fin.last w))) := by
  obtain ⟨hF2, h0F2, -⟩ := board_antiT hF h0F hlF
  obtain ⟨hH2, h0H2, -⟩ := board_antiT hH h0H hlH
  obtain ⟨Dr, hDr⟩ := exists_letter_derivation w w hw0 le_rfl
  have hsum := head_common_sum hw hF hH h0F h0H hlF hlH hK cF cF' cFa cFa' cH cH' cHa cHa'
  have hUF : constantCoeff (unitU m LF jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hF.row_eq_zero 0 h0F)
  have hUF' : constantCoeff (unitU m (antiT LF) jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hF2.row_eq_zero 0 h0F2)
  have hUH : constantCoeff (unitU m LH jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)
  have hUH' : constantCoeff (unitU m (antiT LH) jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hH2.row_eq_zero 0 h0H2)
  have hcorner := congrFun (congrFun hsum 0) (Fin.last w)
  simp only [Matrix.add_apply] at hcorner
  rw [kOp_corner _ _ _ hUF hUF', kOp_corner _ _ _ hUF' hUF, kOp_corner _ _ _ hUH hUH',
    kOp_corner _ _ _ hUH' hUH] at hcorner
  exact corner_pair_eq Dr (corner_sq hw0 (isPaddedInverse_blk hF hw cF cF') Dr hDr)
    (corner_sq hw0 (isPaddedInverse_blk hF2 hw cFa cFa') Dr hDr)
    (corner_sq hw0 (isPaddedInverse_blk hH hw cH cH') Dr hDr)
    (corner_sq hw0 (isPaddedInverse_blk hH2 hw cHa cHa') Dr hDr) hcorner

/-- **The unordered corner pair of the source heads is determined by the corner sum.** -/
theorem source_pair_stat {m a a' w : ℕ} (hw0 : 0 < w) (hw : a + (w + 1) ≤ m + 1)
    (hw' : a' + (w + 1) ≤ m + 1)
    {LF : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CF IF : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (h0F : (0 : Fin (m + 1)) ∉ CF) (hlF : Fin.last m ∉ IF)
    (cF : IsCut LF a) (cF' : IsCut LF (a + (w + 1))) (cFa : IsCut (antiT LF) a)
    (cFa' : IsCut (antiT LF) (a + (w + 1)))
    (dF : IsCut LF a') (dF' : IsCut LF (a' + (w + 1))) (dFa : IsCut (antiT LF) a')
    (dFa' : IsCut (antiT LF) (a' + (w + 1)))
    (hs : blk LF a a (w + 1) 0 (Fin.last w) + blk (antiT LF) a a (w + 1) 0 (Fin.last w) =
      blk LF a' a' (w + 1) 0 (Fin.last w) + blk (antiT LF) a' a' (w + 1) 0 (Fin.last w)) :
    (blk LF a a (w + 1) 0 (Fin.last w) = blk LF a' a' (w + 1) 0 (Fin.last w) ∧
        blk (antiT LF) a a (w + 1) 0 (Fin.last w) = blk (antiT LF) a' a' (w + 1) 0 (Fin.last w)) ∨
      (blk LF a a (w + 1) 0 (Fin.last w) = blk (antiT LF) a' a' (w + 1) 0 (Fin.last w) ∧
        blk (antiT LF) a a (w + 1) 0 (Fin.last w) = blk LF a' a' (w + 1) 0 (Fin.last w)) := by
  obtain ⟨hF2, h0F2, -⟩ := board_antiT hF h0F hlF
  obtain ⟨Dr, hDr⟩ := exists_letter_derivation w w hw0 le_rfl
  exact corner_pair_eq Dr (corner_sq hw0 (isPaddedInverse_blk hF hw cF cF') Dr hDr)
    (corner_sq hw0 (isPaddedInverse_blk hF2 hw cFa cFa') Dr hDr)
    (corner_sq hw0 (isPaddedInverse_blk hF hw' dF dF') Dr hDr)
    (corner_sq hw0 (isPaddedInverse_blk hF2 hw' dFa dFa') Dr hDr) hs

end SkewRestorationClock.Operators
