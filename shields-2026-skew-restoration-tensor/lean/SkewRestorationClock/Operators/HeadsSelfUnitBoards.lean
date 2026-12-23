/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsSelfUnitBoards.lean (restored clock version)
import SkewRestorationClock.Operators.HeadsSelfUnitActual
import SkewRestorationClock.Operators.HeadsMotionActual

/-!
# `eq:self` at the constant driver on the actual boards, from the first-row forms

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:transverse`, unit case).

The first column of the whole projection vanishes (`projOp_mulVec_one`), so the initial block has
`A_0 e = 0` (`blk_init_mulVec_e0`).  A block that differs from the initial one by the first row
`e ⊗ r` has `P e = r_0 e`.  Hence `P e ∈ K e` and `Q e ∈ K e` for the plus block at `a` and the
minus
block at `a'` follow from the first-row forms that `ref_derivatives_blk` already takes, and
`selfExpr_one_boards` has no first-column hypothesis left.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon

/-- **The first column of an initial block vanishes.** -/
theorem blk_init_mulVec_e0 {m w : ℕ} {C I : Finset (Fin (m + 1))}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (hw : w + 1 ≤ m + 1) :
    blk (projOp m L jtSeries) 0 0 (w + 1) *ᵥ e0 w = 0 := by
  have h := projOp_mulVec_one hL
  rw [coeffVec_one_eq_single] at h
  ext i
  have hi := congrFun h ⟨i, by omega⟩
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply] at hi
  have hw0 : 0 + (w + 1) ≤ m + 1 := by omega
  have e1 : blk (projOp m L jtSeries) 0 0 (w + 1) i 0 = projOp m L jtSeries ⟨i, by omega⟩ 0 := by
    rw [blk_apply_win _ hw0]; simp [winEmb]
  simp only [Matrix.mulVec, dotProduct, e0, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply]
  rw [e1]; exact hi

/-- **`P e = r_0 e` for a block that differs from an initial block by the first row `e ⊗ r`.** -/
theorem blk_mulVec_e0_of_firstRow {w : ℕ} (P Ap : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (r : Fin (w + 1) → LambdaField) (hC : P - Ap = Matrix.vecMulVec (e0 w) r)
    (hA : Ap *ᵥ e0 w = 0) : P *ᵥ e0 w = r 0 • e0 w := by
  have hP : P = Ap + Matrix.vecMulVec (e0 w) r := by rw [← hC]; abel
  rw [hP, Matrix.add_mulVec, hA, zero_add, vecMulVec_e0_mulVec]
  simp [dotProduct, e0, Pi.single_apply]

/-- **`eq:self` at the constant driver on the actual boards, with no first-column hypothesis.** -/
theorem selfExpr_one_boards {m w a a' s M i : ℕ} (hmwa : a + (w + 1) + a' = m + 1)
    {C I : Finset (Fin (m + 1))} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I)
    (c1 : IsCut L a) (c2 : IsCut L (a + (w + 1))) (c0 : IsCut L (w + 1))
    (k1 : IsCut (antiT L) a') (k2 : IsCut (antiT L) (a' + (w + 1)))
    (k0 : IsCut (antiT L) (w + 1)) (r₁ r₂ : Fin (w + 1) → LambdaField)
    (hC : blk (projOp m L jtSeries) a a (w + 1) - blk (projOp m L jtSeries) 0 0 (w + 1) =
      Matrix.vecMulVec (e0 w) r₁)
    (hD' : blk (projOp m (antiT L) jtSeries) a' a' (w + 1) -
      blk (projOp m (antiT L) jtSeries) 0 0 (w + 1) = Matrix.vecMulVec (e0 w) r₂)
    (c : LambdaField) (hws : s + (w + 1) ≤ m + 1)
    (cs1 : IsCut L s) (cs2 : IsCut L (s + (w + 1)))
    (ks1 : IsCut (antiT L) s) (ks2 : IsCut (antiT L) (s + (w + 1)))
    (S : HeadSplit w (jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries) M)
    (hSA : S.A = blk (projOp m L jtSeries) a a (w + 1) -
      c • E0 w (jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries))
    (hSBp : S.Bp i = blk (projOp m L jtSeries) s s (w + 1))
    (hSBm : S.Bm i = blk (projOp m (antiT L) jtSeries) s s (w + 1))
    (hP0 : S.lamP i = 0) (hM0 : S.lamM i = 0) :
    ∃ c' : LambdaField, selfExpr S i 1 =
      c' • E0 w (jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries) := by
  obtain ⟨hL', h0', -⟩ := board_antiT hL h0 hlast
  have hw : w + 1 ≤ m + 1 := by omega
  exact selfExpr_one_actual hmwa hL h0 hlast c1 c2 c0 k1 k2 k0 c hws cs1 cs2 ks1 ks2 S hSA hSBp
    hSBm hP0 hM0 (r₁ 0) (r₂ 0)
    (blk_mulVec_e0_of_firstRow _ _ r₁ hC (blk_init_mulVec_e0 hL hw))
    (blk_mulVec_e0_of_firstRow _ _ r₂ hD' (blk_init_mulVec_e0 hL' hw))

end SkewRestorationClock.Operators
