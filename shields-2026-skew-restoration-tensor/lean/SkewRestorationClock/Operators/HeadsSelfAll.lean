/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsSelfAll.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Operators.HeadsSelfUnitBoards
import SkewRestorationClock.Operators.HeadsSelfActual

/-!
# `eq:self` for every driver on the actual boards

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:transverse`, `eq:self`): "`X_i U_u + V_u X_i + 2 X_i T X_i ≡ 0`" for every `u`.

At an internal index `i` with both corners zero, the identity holds for the drivers without constant
term (`selfId_actual`, which needs a variation of the driver) and for the constant driver
(`selfExpr_one_boards`); `selfAll_of_const` gives every driver (`selfAll_actual`).  The inputs are
the
first-row forms of the plus block at `a` and the minus block at `a'`, the cuts, and the existence of
a
variation for each driver without constant term (`hvar`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon

theorem selfAll_actual {m w a a' s M i : ℕ} (hwm : w < m) (hmwa : a + (w + 1) + a' = m + 1)
    {C I : Finset (Fin (m + 1))} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I)
    (hvar : ∀ u : LambdaField⟦X⟧, constantCoeff u = 0 → ∃ D : DerL, IsVariation D m jtSeries u)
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
    ∀ x : LambdaField⟦X⟧, ∃ c' : LambdaField, selfExpr S i x =
      c' • E0 w (jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries) := by
  refine selfAll_of_const S i ?_ ?_
  · intro x hx
    obtain ⟨D, hD⟩ := hvar x hx
    exact selfId_actual hwm hmwa hL h0 hlast hD c1 c2 c0 k1 k2 k0 r₁ r₂ hC hD' c hws cs1 cs2 ks1 ks2
      S hSA hSBp hSBm hP0 hM0
  · exact selfExpr_one_boards hmwa hL h0 hlast c1 c2 c0 k1 k2 k0 r₁ r₂ hC hD' c hws cs1 cs2 ks1 ks2
      S hSA hSBp hSBm hP0 hM0

end SkewRestorationClock.Operators
