/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/StripSelf2.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Probes.StripSelf
import SkewRestorationClock.Ribbon.Letters
import SkewRestorationClock.Ribbon.EdgeCommon

/-!
# The self windows by differentiating the vanishing rows

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof): "The self test likewise uses `z^v` or idempotence on these columns."

On the self window (`s = 0`) the rows of `P` on `I_i` vanish from the end of `I_i` on, identically in
the letters.  A derivation `D` with `D H = H f` kills a vanishing entry, and `D P = motionExpr P u 0`
(`Ribbon.motion_of_board`), so the rows of the motion on `I_i` vanish on the same columns:
`motionRowsLocal_self_of_derivation`.  No periodicity of the rows is used.  `edge_block_self_of_derivation`
and `readingBlocks_of_board` assemble the reading blocks of a board for the driver `z^v` with the
band periodicity needed only at the columns `y ≥ p` (the edge `a → a + p`).
-/

namespace SkewRestorationClock.Operators

open Matrix Finset PowerSeries SkewRestorationClock.Ribbon

variable {K : Type*} [Field K] {m : ℕ}

theorem ext_matD (D : Derivation ℤ K K) (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (i j : ℕ) :
    ext (matD D P) i j = D (ext P i j) := by
  by_cases h : i < m + 1 ∧ j < m + 1
  · simp [ext, h, matD_apply]
  · unfold ext
    rw [dif_neg h, dif_neg h, map_zero]

/-- **`MotionRowsLocal` on the self window from a derivation.** -/
theorem motionRowsLocal_self_of_derivation (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (u : K⟦X⟧)
    {ℓ a : ℕ} (D : Derivation ℤ K K) (hmot : matD D P = motionExpr P u 0)
    (rows0 : ∀ i k, i < ℓ → a + ℓ ≤ k → ext P (a + i) k = 0) :
    MotionRowsLocal P u 0 ℓ a := by
  intro i k hi hk
  rw [add_zero, ← hmot, ext_matD, rows0 i k hi hk, map_zero]

/-- **`eq:edge` on a self window from a derivation** (no band periodicity). -/
theorem edge_block_self_of_derivation (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (n u : K⟦X⟧)
    (D : Derivation ℤ K K) (hmot : matD D P = motionExpr P u 0)
    {p w M i : ℕ} (hp : 0 < p) (hw : w + 1 ≤ p) (hm : m = M * p + w) (hi : i + 1 ≤ M)
    (H1 : StripRows P p M) (hK : StripColsPriv (P * mulMat m n) p w M)
    (hn : constantCoeff n ≠ 0) :
    EdgeBlockEq P u 0 (p - (w + 1)) (i * p + (w + 1)) := by
  have hM1 : (i + 1) * p ≤ M * p := Nat.mul_le_mul_right p hi
  have hip : (i + 1) * p = i * p + p := by ring
  have cc := compCuts_self_of_strip P n hp hw hm hi H1 hK
  exact edge_block_of_comp P n u cc hn (fun k hk => absurd hk (Nat.not_lt_zero _)) (by omega)
    (motionRowsLocal_self_of_derivation P u D hmot cc.rows0)

/-- **The reading blocks of a board for the driver `z^v`, `1 ≤ v ≤ m`**, from the strip restrictions
with the band periodicity only at the columns `y ≥ p`. -/
theorem readingBlocks_of_board {C I : Finset (Fin (m + 1))}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : 0 ∉ C) (hlast : Fin.last m ∉ I)
    (n : LambdaField⟦X⟧) {v p w M i : ℕ} (hp : 0 < p) (hw : w + 1 ≤ p) (hm : m = M * p + w)
    (hi : i + 2 ≤ M) (H1 : StripRows (projOp m L jtSeries) p M)
    (H2 : StripPeriodicFrom (projOp m L jtSeries) p M p)
    (hK : StripColsPriv (projOp m L jtSeries * mulMat m n) p w M)
    (hrow0 : ∀ l, ext (projOp m L jtSeries) 0 l = 0) (hn : constantCoeff n ≠ 0) (hv : 1 ≤ v)
    (hvm : v ≤ m) :
    ReadingBlocks (projOp m L jtSeries) ((X : LambdaField⟦X⟧) ^ v) p (p - (w + 1))
      (i * p + (w + 1)) := by
  obtain ⟨D, hD⟩ := exists_variation m v hv hvm
  have hD' : IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ 0 * (X : LambdaField⟦X⟧) ^ v) := by
    simpa using hD
  have hmot : matD D (projOp m L jtSeries) =
      motionExpr (projOp m L jtSeries) ((X : LambdaField⟦X⟧) ^ v) 0 :=
    motion_of_board hL h0 hlast hD'
  refine ⟨edge_block_of_strip _ n _ hp hw hm hi H1 H2 hK hrow0 hn,
    edge_block_self_of_derivation _ n _ D hmot hp hw hm (by omega) H1 hK hn, ?_⟩
  have e : i * p + (w + 1) + p = (i + 1) * p + (w + 1) := by ring
  rw [e]
  exact edge_block_self_of_derivation _ n _ D hmot hp hw hm hi H1 hK hn

end SkewRestorationClock.Operators
