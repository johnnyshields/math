/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadMotion.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Operators.EnterPaired
import SkewRestorationClock.Ribbon.EdgeCommon

/-!
# The motion of a principal block

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:transverse`): "For the actual `C` this is the low derivative".

`blk_matD`: the derivative of a block is the block of the derivative.  `blk_self_motion`: for a
variation `D` of the input `u` and a window `[a, a + w]` of a proper board with the cuts of
`eq:edge`, the principal block `B = P[J, J]` of the projection satisfies
`∂ B = [M_{B u}, B] + B M_u (1 - B)` (the hypothesis `hP` of `low_derivative`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon PowerSeries Matrix

theorem blk_matD {K' : Type*} [Field K'] (D : Derivation ℤ K' K') {m : ℕ}
    (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K') (a a' ℓ : ℕ) :
    blk (matD D P) a a' ℓ = matD D (blk P a a' ℓ) := by
  ext i j
  simp only [blk, Matrix.of_apply, matD_apply, ext]
  split_ifs with h
  · rfl
  · exact (map_zero D).symm

/-- **The self motion of a principal block.**  `A` is the initial block: the driver of the motion is
`M_{A u}`, as in the low derivative of `lem:transverse`. -/
theorem blk_self_motion {m w a : ℕ} {C I : Finset (Fin (m + 1))}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I) {D : DerL} {u : LambdaField⟦X⟧}
    (hD : IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ 0 * u))
    (hws : a + (w + 1) ≤ m + 1) (c : EdgeCuts (projOp m L jtSeries) u 0 (w + 1) a)
    (c0 : EdgeCuts (projOp m L jtSeries) u 0 (w + 1) 0) :
    matD D (blk (projOp m L jtSeries) a a (w + 1)) =
      mulMat w (act (blk (projOp m L jtSeries) 0 0 (w + 1)) u) *
          blk (projOp m L jtSeries) a a (w + 1) -
        blk (projOp m L jtSeries) a a (w + 1) *
          mulMat w (act (blk (projOp m L jtSeries) 0 0 (w + 1)) u) +
      blk (projOp m L jtSeries) a a (w + 1) * mulMat w u *
        (1 - blk (projOp m L jtSeries) a a (w + 1)) := by
  have hmot : matD D (projOp m L jtSeries) = motionExpr (projOp m L jtSeries) u 0 :=
    motion_of_board hL h0 hlast hD
  have e1 := edge_block (projOp m L jtSeries) u c (by omega : a + 0 + (w + 1) ≤ m + 1)
  simp only [add_zero] at e1
  have hZ0 := zmat_eq_act_blk (w := w) (projOp m L jtSeries) u (s := 0) (by omega)
    (fun i k h1 h2 h3 => c0.row i k (by omega) (by omega) (by omega))
  rw [← blk_matD, hmot]
  unfold motionExpr
  rw [e1, hZ0, tmat_eq_mulMat u w]
  noncomm_ring


/-- **`hP` of `low_derivative` for a principal block.**  If `B - A` acts on `u` as a constant multiple
of `e_0` (a first-row difference), the driver `M_{A u}` of the motion may be replaced by `M_{B u}`: the
two differ by a scalar matrix. -/
theorem blk_self_motion_act {m w a : ℕ} {C I : Finset (Fin (m + 1))}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I) {D : DerL} {u : LambdaField⟦X⟧}
    (hD : IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ 0 * u))
    (hws : a + (w + 1) ≤ m + 1) (c : EdgeCuts (projOp m L jtSeries) u 0 (w + 1) a)
    (c0 : EdgeCuts (projOp m L jtSeries) u 0 (w + 1) 0) (φ : LambdaField)
    (hφ : (blk (projOp m L jtSeries) a a (w + 1) - blk (projOp m L jtSeries) 0 0 (w + 1)) *ᵥ
      coeffVec w u = φ • e0 w) :
    matD D (blk (projOp m L jtSeries) a a (w + 1)) =
      mulMat w (act (blk (projOp m L jtSeries) a a (w + 1)) u) *
          blk (projOp m L jtSeries) a a (w + 1) -
        blk (projOp m L jtSeries) a a (w + 1) *
          mulMat w (act (blk (projOp m L jtSeries) a a (w + 1)) u) +
      blk (projOp m L jtSeries) a a (w + 1) * mulMat w u *
        (1 - blk (projOp m L jtSeries) a a (w + 1)) := by
  rw [blk_self_motion hL h0 hlast hD hws c c0]
  set B := blk (projOp m L jtSeries) a a (w + 1)
  set A := blk (projOp m L jtSeries) 0 0 (w + 1)
  have h1 : act B u = act A u + φ • (1 : LambdaField⟦X⟧) := by
    rw [← act_eq_smul_one (B - A) u φ hφ, ← act_add]
    congr 1; abel
  rw [h1]
  have h2 : mulMat w (act A u + φ • (1 : LambdaField⟦X⟧)) = mulMat w (act A u) + φ • 1 := by
    ext i j
    simp [mulMat_apply, Matrix.one_apply, coeff_one]
    split_ifs <;> try simp_all
    all_goals (exfalso; rename_i h1 h2 h3; exact h3 (Fin.ext (by omega)))
  rw [h2]
  noncomm_ring

end SkewRestorationClock.Operators
