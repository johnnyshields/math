/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairRunLemmas.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2PairRunAbs
import SkewRestorationClock.Compensation.Comp2PairBoardSplitSub
import SkewRestorationClock.Operators.HeadsReflect

/-!
# Board-level lemmas for the run on the head split of a mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`eq:head-split`: the corners `λ_i^±` are the actual corners of the heads).

* `lamP_eq_of_corners`, `lamM_eq_of_corners`: for a head split `S` whose reference has corner `0`, the
  corners `λ_i^+`, `λ_i^-` are the corners of `B_i^+`, `B_i^-` divided by `W(0)`.
* `star_blocks`: the star duality `T_{M-i} = (P_i)^*` of the principal blocks of the two readings, for the
  Gram matrix of the series `W` of `LH`, from `blk_projOp_adj_antiT`.
* `firstRow_of_X_zero`: if `S.X l = 0` and the reference is first-row-only against `P_0`, the plus head is
  first-row-only against `P_0`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon

section Corners

variable {w : ℕ} {W : LambdaField⟦X⟧} {M : ℕ}

theorem lamP_eq_of_corners (hW : constantCoeff W ≠ 0) (S : HeadSplit w W M) (l : ℕ)
    (hA : corner S.A = 0) (hP : corner (S.Bp l) = 0) : S.lamP l = 0 := by
  have h := S.plus l
  have h1 : corner (S.Bp l) = corner S.A + S.lamP l * constantCoeff W := by
    rw [h]
    simp only [corner, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hE : (E0 w W) 0 (Fin.last w) = constantCoeff W := corner_E0 W
    have hX : S.X l 0 (Fin.last w) = 0 := S.corner_X l
    rw [hE, hX]; ring
  rw [hA, hP, zero_add] at h1
  exact (mul_eq_zero.mp h1.symm).resolve_right hW

theorem lamM_eq_of_corners (hW : constantCoeff W ≠ 0) (S : HeadSplit w W M) (l : ℕ)
    (hA : corner S.A = 0) (hM : corner (S.Bm l) = 0) : S.lamM l = 0 := by
  have h := S.minus l
  have hB : corner S.B = 0 := by
    unfold HeadSplit.B
    rw [corner_adj hW, hA]
  have h1 : corner (S.Bm l) = corner S.B + S.lamM l * constantCoeff W := by
    rw [h]
    simp only [corner, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hE : (E0 w W) 0 (Fin.last w) = constantCoeff W := corner_E0 W
    have hX : S.X l 0 (Fin.last w) = 0 := S.corner_X l
    have hB' : (adj (Operators.gram w W) S.A) 0 (Fin.last w) = 0 := hB
    have hB'' : S.B 0 (Fin.last w) = 0 := hB
    rw [hE, hX, hB', hB'']; ring
  rw [hB, hM, zero_add] at h1
  exact (mul_eq_zero.mp h1.symm).resolve_right hW

end Corners

theorem star_blocks {m w a a' : ℕ} (hmwa : a + (w + 1) + a' = m + 1)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I)
    (c1 : IsCut L a) (c2 : IsCut L (a + (w + 1)))
    (k1 : IsCut (antiT L) a') (k2 : IsCut (antiT L) (a' + (w + 1))) :
    blk (projOp m (antiT L) jtSeries) a' a' (w + 1) =
      adj (gram w (jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries))
        (blk (projOp m L jtSeries) a a (w + 1)) := by
  obtain ⟨hL', h0', -⟩ := board_antiT hL h0 hlast
  have hU : constantCoeff (unitU m L jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL.row_eq_zero 0 h0)]; exact one_ne_zero
  have hU' : constantCoeff (unitU m (antiT L) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL'.row_eq_zero 0 h0')]; exact one_ne_zero
  exact blk_projOp_antiT_adj hmwa c1 c2 k1 k2 hU hU'

theorem firstRow_of_X_zero {w : ℕ} {W : LambdaField⟦X⟧} {M : ℕ} (S : HeadSplit w W M) (l : ℕ)
    (P0 : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) (r : Fin (w + 1) → LambdaField)
    (hA : S.A - P0 = Matrix.vecMulVec (e0 w) r) (hX : S.X l = 0) :
    ∃ r' : Fin (w + 1) → LambdaField, S.Bp l - P0 = Matrix.vecMulVec (e0 w) r' := by
  refine ⟨r + S.lamP l • rhoRow w W, ?_⟩
  have h := S.plus l
  rw [hX, add_zero] at h
  have : S.Bp l - P0 = (S.A - P0) + S.lamP l • E0 w W := by rw [h]; abel
  rw [this, hA, E0]
  ext a b
  simp only [Matrix.vecMulVec_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, mul_add]
  ring

end SkewRestorationClock.Compensation
