/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsSelfActual.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Operators.HeadsMotionActual
import SkewRestorationClock.Operators.HeadsSelf
import SkewRestorationClock.Operators.HeadsStrictLower

/-!
# `eq:self` on the actual boards, for the drivers without constant term

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:transverse`, `eq:self`): "`X_i U_u + V_u X_i + 2 X_i T X_i ≡ 0`".

`selfId_actual`: let `S` be a `HeadSplit` whose reference is `A = P - c E_0` for the plus block `P`
at the
window `a` (the first-row inclusion of `P` and of the minus block `Q` at `a'` with `a + (w + 1) + a'
=
m + 1`) and whose heads at the index `i` are the actual blocks at the window `s` of the mate and of
its
turn, with both corners zero.  For a driver `u` with a variation `D` the self identity holds: the
exact motions of the two heads (`head_low_derivative`), of the reference and of its adjoint
(`ref_derivatives_blk`) and the action of `A - A^*` on `u` (`ref_derivatives_blk`) are the inputs of
`self_identity`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon

theorem selfId_actual {m w a a' s : ℕ} {M i : ℕ} (hwm : w < m) (hmwa : a + (w + 1) + a' = m + 1)
    {C I : Finset (Fin (m + 1))} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I) {D : DerL} {u : LambdaField⟦X⟧}
    (hD : IsVariation D m jtSeries u)
    (c1 : IsCut L a) (c2 : IsCut L (a + (w + 1))) (c0 : IsCut L (w + 1))
    (k1 : IsCut (antiT L) a') (k2 : IsCut (antiT L) (a' + (w + 1)))
    (k0 : IsCut (antiT L) (w + 1)) (r₁ r₂ : Fin (w + 1) → LambdaField)
    (hC : blk (projOp m L jtSeries) a a (w + 1) - blk (projOp m L jtSeries) 0 0 (w + 1) =
      Matrix.vecMulVec (e0 w) r₁)
    (hD' : blk (projOp m (antiT L) jtSeries) a' a' (w + 1) -
      blk (projOp m (antiT L) jtSeries) 0 0 (w + 1) = Matrix.vecMulVec (e0 w) r₂)
    (c : LambdaField)
    (hws : s + (w + 1) ≤ m + 1)
    (cs1 : IsCut L s) (cs2 : IsCut L (s + (w + 1)))
    (ks1 : IsCut (antiT L) s) (ks2 : IsCut (antiT L) (s + (w + 1)))
    (S : HeadSplit w (jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries) M)
    (hSA : S.A = blk (projOp m L jtSeries) a a (w + 1) -
      c • E0 w (jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries))
    (hSBp : S.Bp i = blk (projOp m L jtSeries) s s (w + 1))
    (hSBm : S.Bm i = blk (projOp m (antiT L) jtSeries) s s (w + 1))
    (hP0 : S.lamP i = 0) (hM0 : S.lamM i = 0) :
    ∃ c' : LambdaField, S.X i * S.U u + S.V u * S.X i +
      (2 : LambdaField) • (S.X i * mulMat w u * S.X i) =
        c' • E0 w (jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries) := by
  obtain ⟨hL', h0', hlast'⟩ := board_antiT hL h0 hlast
  obtain ⟨hrefP, hrefM, hDu⟩ := ref_derivatives_blk hwm hmwa hL h0 hlast hD c1 c2 c0 k1 k2 k0 r₁ r₂
    hC hD' c
  obtain ⟨cP, hlowP⟩ := head_low_derivative (a := s) hL h0 hlast hD hws cs1 cs2 c0
    (jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries)
  obtain ⟨cM, hlowM⟩ := head_low_derivative (a := s) hL' h0' hlast' hD hws ks1 ks2 k0
    (jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries)
  have hSB : S.B = adj (gram w (jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries)) S.A :=
    rfl
  refine self_identity S D u (blk (projOp m L jtSeries) 0 0 (w + 1))
    (blk (projOp m (antiT L) jtSeries) 0 0 (w + 1)) i hP0 hM0 ⟨cP, ?_⟩ ⟨cM, ?_⟩ ?_ ?_ ?_
  · rw [hSBp]; exact hlowP
  · rw [hSBm]; exact hlowM
  · rw [hSA]; exact hrefP
  · rw [hSB, hSA]; exact hrefM
  · simp only [HeadSplit.D, hSB, hSA]; exact hDu
end SkewRestorationClock.Operators
