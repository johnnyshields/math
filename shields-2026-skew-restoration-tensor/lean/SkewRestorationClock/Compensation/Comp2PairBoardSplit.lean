/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairBoardSplit.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2PairEntrance
import SkewRestorationClock.Operators.HeadsSplitInternal
import SkewRestorationClock.Operators.HeadsPairActual
import SkewRestorationClock.Operators.StarDuality

/-!
# The head split of the actual boards of a mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `eq:head-split`): the plus heads `B_i^+` and minus heads `B_i^-` of the mate, the reference
`A = B_{s_0}^+ - c E_0`, and the series `W = H U U'` of the two gauges with its Gram matrix.

`boardHeadSplit`: for two boards `LF`, `LH` of `M_𝓗` with the cuts of `hpair_actual` at every internal head
window in both readings, and a reference index `s₀` at which the plus block and the minus block at the
reflected index differ from the initial blocks in the first row only, there is a `HeadSplit` over
`W = H U U'` whose reference is `A = B_{s₀}^+ - c E_0`, whose heads at the internal indices are the actual
principal blocks of `proj LH` and `proj (antiT LH)` at `i p`, whose deviations vanish at the two ends and
satisfy `X_{M-i} = -X_i^*`.  The paired sums are `A + A^* + μ_i E_0` (`hpair_actual`) and the star duality
`B_{M-i}^+ = (B_i^-)^*` is `blk_projOp_adj_antiT`.

The first-row differences of the sums are multiples of `E_0` (`hpair_actual`), and the adjoint is the
adjoint of `gram w W`, the one of `blk_projOp_antiT_adj`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon

theorem boardHeadSplit {m w M p : ℕ} (hmM : m = M * p + w) (hp : 1 ≤ p)
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hwin : ∀ i, i < M → i * p + (w + 1) ≤ m + 1)
    (hcutF : ∀ i, 1 ≤ i → i < M → IsCut LF (i * p) ∧ IsCut LF (i * p + (w + 1)) ∧
      IsCut (antiT LF) (i * p) ∧ IsCut (antiT LF) (i * p + (w + 1)))
    (hcutH : ∀ i, 1 ≤ i → i < M → IsCut LH (i * p) ∧ IsCut LH (i * p + (w + 1)) ∧
      IsCut (antiT LH) (i * p) ∧ IsCut (antiT LH) (i * p + (w + 1)))
    (hcut0 : IsCut LF (w + 1) ∧ IsCut (antiT LF) (w + 1) ∧ IsCut LH (w + 1) ∧
      IsCut (antiT LH) (w + 1))
    (hincl : ∀ (i : ℕ) (h1 : 1 ≤ i) (h2 : i < M),
      Incl w (i * p) (by omega) (hwin i h2) CF IF ∧
      Incl w (i * p) (by omega) (hwin i h2) (IF.map Fin.revPerm.toEmbedding)
        (CF.map Fin.revPerm.toEmbedding))
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k))
    {s₀ : ℕ} (hs1 : 1 ≤ s₀) (hs2 : s₀ < M)
    (c : LambdaField) {r₁ r₂ : Fin (w + 1) → LambdaField}
    (hC : blk (projOp m LH jtSeries) (s₀ * p) (s₀ * p) (w + 1) -
        blk (projOp m LH jtSeries) 0 0 (w + 1) = Matrix.vecMulVec (e0 w) r₁)
    (hD : blk (projOp m (antiT LH) jtSeries) ((M - s₀) * p) ((M - s₀) * p) (w + 1) -
        blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1) = Matrix.vecMulVec (e0 w) r₂) :
    ∃ S : HeadSplit w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) M,
      S.A = blk (projOp m LH jtSeries) (s₀ * p) (s₀ * p) (w + 1) -
          c • E0 w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ∧
        (∀ i, 1 ≤ i → i < M →
          S.Bp i = blk (projOp m LH jtSeries) (i * p) (i * p) (w + 1) ∧
          S.Bm i = blk (projOp m (antiT LH) jtSeries) (i * p) (i * p) (w + 1)) ∧
        S.X 0 = 0 ∧ S.X M = 0 ∧
        (∀ i, i ≤ M → S.X (M - i) = -adj (gram w
          (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries)) (S.X i)) := by
  classical
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlastH
  have hU : constantCoeff (unitU m LH jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)]; exact one_ne_zero
  have hU' : constantCoeff (unitU m (antiT LH) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH'.row_eq_zero 0 h0H')]; exact one_ne_zero
  have hW : constantCoeff (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ≠ 0 := by
    rw [map_mul, map_mul, constantCoeff_jtSeries]
    exact mul_ne_zero (mul_ne_zero one_ne_zero hU) hU'
  have hpair := hpair_actual hmM hp hF hH h0F h0H hlastF hlastH hχ hwin hcutF hcutH hcut0 hincl hvar
    hs1 hs2 c hC hD
  choose! μ hμ using hpair
  refine internalSplit hW M
    (blk (projOp m LH jtSeries) (s₀ * p) (s₀ * p) (w + 1) -
      c • E0 w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries))
    (fun i => blk (projOp m LH jtSeries) (i * p) (i * p) (w + 1))
    (fun i => blk (projOp m (antiT LH) jtSeries) (i * p) (i * p) (w + 1)) μ ?_ hμ
  intro i hi1 hi2
  have hmwa : i * p + (w + 1) + (M - i) * p = m + 1 := by
    have : (M - i) * p + i * p = M * p := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  obtain ⟨c1, c2, k1, k2⟩ := hcutH i hi1 hi2
  obtain ⟨d1, d2, l1, l2⟩ := hcutH (M - i) (by omega) (by omega)
  exact blk_projOp_adj_antiT hmwa d1 d2 l1 l2 k1 k2 hU hU'

end SkewRestorationClock.Compensation
