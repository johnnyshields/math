/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsMotionActual.lean (restored clock version)
import SkewRestorationClock.Operators.HeadsRefDerivs
import SkewRestorationClock.Operators.HeadMotion
import SkewRestorationClock.Operators.RhoBoard
import SkewRestorationClock.Operators.HeadsPairChart
import SkewRestorationClock.Ribbon.CutsToEdge
import SkewRestorationClock.Ribbon.HeadCuts

/-!
# The self motion and the reference derivatives on the actual heads

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:transverse`, `eq:self`).

`edgeCuts_head`: the cuts of a board at a window give the edge cuts of its projection.
`head_low_derivative`: the self motion of a principal block with the driver of the initial block,
in the form `hlowP`/`hlowM` of `self_identity` (exact, no `K E_0` term).
`ref_derivatives_blk`: for a board `LH` of `M_𝓗` with cuts at the windows `a` (plus) and `a'`
(reflected), whose plus block at `a` and minus block at `a'` differ from the initial blocks in the
first row only, the references `A = B_a^+ - c E_0` and `B = A^*` have the low derivatives modulo
`K E_0` of `self_identity`, and `D u ≡ (A⁺ - A⁻) u` (`ref_derivatives`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon

/-- The cuts of a board at a window are the edge cuts of its projection. -/
theorem edgeCuts_head {m w a : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (u : LambdaField⟦X⟧) (c1 : IsCut L a) (c2 : IsCut L (a + (w + 1))) :
    EdgeCuts (projOp m L jtSeries) u 0 (w + 1) a :=
  edgeCuts_of_cutAt _ u 0 (w + 1) a (fun _ _ h1 _ => absurd h1 (Nat.not_lt_zero _))
    (cutAt_projOp_of_isCut L jtSeries c1) (by simpa using cutAt_projOp_of_isCut L jtSeries c2)

/-- **The self motion of a principal block in the form of `self_identity`** (driver: the initial
block, exact: the `K E_0` term is zero). -/
theorem head_low_derivative {m w a : ℕ} {C I : Finset (Fin (m + 1))}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I) {D : DerL} {u : LambdaField⟦X⟧}
    (hD : IsVariation D m jtSeries u) (hws : a + (w + 1) ≤ m + 1)
    (c1 : IsCut L a) (c2 : IsCut L (a + (w + 1))) (c0 : IsCut L (w + 1))
    (W : LambdaField⟦X⟧) :
    ∃ c : LambdaField, matD D (blk (projOp m L jtSeries) a a (w + 1)) =
      blk (projOp m L jtSeries) a a (w + 1) * mulMat w u *
          (1 - blk (projOp m L jtSeries) a a (w + 1)) +
        (mulMat w (act (blk (projOp m L jtSeries) 0 0 (w + 1)) u) *
            blk (projOp m L jtSeries) a a (w + 1) -
          blk (projOp m L jtSeries) a a (w + 1) *
            mulMat w (act (blk (projOp m L jtSeries) 0 0 (w + 1)) u)) +
        c • E0 w W := by
  have hD' : IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ 0 * u) := by
    simpa using hD
  have c0' : IsCut L (0 + (w + 1)) := by rw [zero_add]; exact c0
  refine ⟨0, ?_⟩
  rw [blk_self_motion hL h0 hlast hD' hws (edgeCuts_head L u c1 c2)
    (edgeCuts_head L u (fun _ _ h => absurd h (Nat.not_lt_zero _)) c0'), zero_smul, add_zero]
  abel

/-- **The reference derivatives on the actual boards.**  `a + (w + 1) + a' = m + 1`; the plus block
at
`a` and the minus block at `a'` differ from the initial blocks in the first row only. -/
theorem ref_derivatives_blk {m w a a' : ℕ} (hwm : w < m) (hmwa : a + (w + 1) + a' = m + 1)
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
    (c : LambdaField) :
    let W := jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries
    let P := blk (projOp m L jtSeries) a a (w + 1)
    let Ap := blk (projOp m L jtSeries) 0 0 (w + 1)
    let Am := blk (projOp m (antiT L) jtSeries) 0 0 (w + 1)
    (∃ c' : LambdaField, matD D (P - c • E0 w W) =
      (P - c • E0 w W) * mulMat w u * (1 - (P - c • E0 w W)) +
        (mulMat w (act Ap u) * (P - c • E0 w W) - (P - c • E0 w W) * mulMat w (act Ap u)) +
        c' • E0 w W) ∧
    (∃ c' : LambdaField, matD D (adj (gram w W) (P - c • E0 w W)) =
      adj (gram w W) (P - c • E0 w W) * mulMat w u * (1 - adj (gram w W) (P - c • E0 w W)) +
        (mulMat w (act Am u) * adj (gram w W) (P - c • E0 w W) -
          adj (gram w W) (P - c • E0 w W) * mulMat w (act Am u)) + c' • E0 w W) ∧
    (∃ s : LambdaField, act ((P - c • E0 w W) - adj (gram w W) (P - c • E0 w W)) u =
      act Ap u - act Am u + s • (1 : LambdaField⟦X⟧)) := by
  intro W P Ap Am
  obtain ⟨hL', h0', hlast'⟩ := board_antiT hL h0 hlast
  have hH : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by
    rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hU : constantCoeff (unitU m L jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL.row_eq_zero 0 h0)]; exact one_ne_zero
  have hU' : constantCoeff (unitU m (antiT L) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL'.row_eq_zero 0 h0')]; exact one_ne_zero
  have hW : constantCoeff W ≠ 0 := by
    simp only [W]; rw [map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero hH hU) hU'
  have hstar := blk_projOp_antiT_adj (w := w) hmwa (L := L) c1 c2 k1 k2 hU hU'
  have hdual : adj (gram w W) P = blk (projOp m (antiT L) jtSeries) a' a' (w + 1) := hstar.symm
  have hφ : (P - Ap) *ᵥ coeffVec w u = (r₁ ⬝ᵥ coeffVec w u) • e0 w := by
    rw [hC, vecMulVec_e0_mulVec]
  have hφ' : (blk (projOp m (antiT L) jtSeries) a' a' (w + 1) - Am) *ᵥ coeffVec w u =
      (r₂ ⬝ᵥ coeffVec w u) • e0 w := by
    rw [hD', vecMulVec_e0_mulVec]
  have hPm := blk_self_motion_act hL h0 hlast (by simpa using hD) (by omega : a + (w + 1) ≤ m + 1)
    (edgeCuts_head L u c1 c2)
    (edgeCuts_head L u (fun _ _ h => absurd h (Nat.not_lt_zero _)) (by simpa using c0)) _ hφ
  have hQm := blk_self_motion_act hL' h0' hlast' (by simpa using hD)
    (by omega : a' + (w + 1) ≤ m + 1)
    (edgeCuts_head (antiT L) u k1 k2)
    (edgeCuts_head (antiT L) u (fun _ _ h => absurd h (Nat.not_lt_zero _)) (by simpa using k0)) _
    hφ'
  have hρ := fun j => rho_motion_board hL h0 hlast hD hwm
    (edgeCuts_head L u (fun _ _ h => absurd h (Nat.not_lt_zero _)) (by simpa using c0))
    (edgeCuts_head (antiT L) u (fun _ _ h => absurd h (Nat.not_lt_zero _)) (by simpa using k0)) j
  exact ref_derivatives hW D u Ap Am P _ r₁ r₂ hdual hPm hQm hρ hC hD' c

end SkewRestorationClock.Operators
