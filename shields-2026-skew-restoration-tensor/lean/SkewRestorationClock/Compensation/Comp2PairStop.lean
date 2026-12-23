/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairStop.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2PairInitial

/-!
# The stop of a run and the vanishing deviation of a native head, on the board split

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`eq:head-split`: "`X_i = 0` when either corner is nonzero") and «Compensated inputs and the last column»
(a run of unreturned pairs terminates at a native or covered head).

* `firstRow_of_headDev`: `headDev L p w j = 0` is the first-row form
  `blk (proj L) (j p) - blk (proj L) 0 = e_0 ⊗ r`.
* `stop_forms_of_npr`: at a head `j` with the four cuts and a nonzero corner, `Cell.NativePairResidue` gives
  the first-row forms of the plus block at `j` and of the minus block at `M - j`, which are the hypotheses
  `hC`, `hD` of `boardHeadSplit` at the reference index `s₀ = j`.
* `headSplit_X_zero_of_firstRows`: for a head split `S`, a head `j` whose plus block and the minus block at
  `M - j` are first-row-only against the initial blocks (`S.Bm (M - j)` the adjoint of `S.Bp j`), with the
  reference first-row-only on both sides, has `S.X j = 0`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators SkewGluing SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Probes SkewRestorationClock.Windows
  SkewRestorationClock.Grid

theorem firstRow_of_headDev {M : ℕ} (L : Matrix (Fin (M + 1)) (Fin (M + 1)) LambdaField)
    (p w j : ℕ) (h : Cell.headDev L p w j = 0) :
    ∃ r : Fin (w + 1) → LambdaField,
      Operators.blk (projOp M L jtSeries) (j * p) (j * p) (w + 1) -
          Operators.blk (projOp M L jtSeries) 0 0 (w + 1) = Matrix.vecMulVec (e0 w) r := by
  have h1 := (Cell.headDev_eq_zero_iff L p w j).mp h
  exact ⟨_, fr_of_coeffVec_one h1⟩

theorem headSplit_X_zero_of_firstRows {K : Type*} [Field K] {w : ℕ} {W : K⟦X⟧}
    (hW : constantCoeff W ≠ 0) {M : ℕ} (S : HeadSplit w W M) (P0 T0 : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (j : ℕ) (r r' ra rb : Fin (w + 1) → K)
    (hstar : S.Bm (M - j) = adj (gram w W) (S.Bp j))
    (h1 : S.Bp j - P0 = Matrix.vecMulVec (e0 w) r)
    (h2 : S.Bm (M - j) - T0 = Matrix.vecMulVec (e0 w) r')
    (h3 : S.A - P0 = Matrix.vecMulVec (e0 w) ra)
    (h4 : adj (gram w W) S.A - T0 = Matrix.vecMulVec (e0 w) rb) : S.X j = 0 := by
  have hz := xzero_of_first_row hW S.A (S.Bp j) (S.Bm (M - j)) P0 T0 r r' ra rb hstar h1 h2 h3 h4
  have hp := S.plus j
  have hc : corner (S.Bp j - S.A) = S.lamP j * constantCoeff W := by
    have : S.Bp j - S.A = S.lamP j • E0 w W + S.X j := by rw [hp]; abel
    rw [this]
    have hE : (E0 w W) 0 (Fin.last w) = constantCoeff W := corner_E0 W
    have hX : S.X j 0 (Fin.last w) = 0 := S.corner_X j
    simp only [corner, Matrix.add_apply, Matrix.smul_apply, hE, hX, smul_eq_mul, add_zero]
  have hl : corner (S.Bp j - S.A) / constantCoeff W = S.lamP j := by
    rw [hc, mul_div_assoc, div_self hW, mul_one]
  rw [hl] at hz
  rw [hp] at hz
  have : S.A + S.lamP j • E0 w W + S.X j - S.A - S.lamP j • E0 w W = S.X j := by abel
  rwa [this] at hz

/-- **The first-row forms at a native head** (the stop of a run): `Cell.NativePairResidue` at a head `j`
with the four cuts and a nonzero corner in some reading gives the first-row forms of the plus block at `j`
and of the minus block at the reflected index. -/
theorem stop_forms_of_npr (hN : Cell.NativePairResidue) {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) (hD : ¬ IsRibbon χ.D) {H : Diagram}
    (hH : IsConnectedSkew H) (hS : cellSchur H = cellSchur F) {r : ℕ} (PH : Profile (r + 1))
    (v : ℤ × ℤ) (hHv : H = SkewGluing.translate v PH.cells) {M' : ℕ} (hM' : span χ.D = M' + 1)
    (j : ℕ) (hj1 : 1 ≤ j) (hjM : j < M' + 1)
    (hcuts : IsCut (Prof.properPaddedInverse PH) (j * p) ∧
      IsCut (Prof.properPaddedInverse PH) (j * p + (χ.ω.width + 1)) ∧
      IsCut (antiT (Prof.properPaddedInverse PH)) ((M' + 1 - j) * p) ∧
      IsCut (antiT (Prof.properPaddedInverse PH)) ((M' + 1 - j) * p + (χ.ω.width + 1)))
    (hcor : Operators.blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          (j * p) (j * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) ≠ 0 ∨
        Operators.blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
          ((M' + 1 - j) * p) ((M' + 1 - j) * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) ≠ 0) :
    (∃ r₁ : Fin (χ.ω.width + 1) → LambdaField,
      Operators.blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) (j * p) (j * p)
          (χ.ω.width + 1) -
        Operators.blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) 0 0
          (χ.ω.width + 1) = Matrix.vecMulVec (e0 χ.ω.width) r₁) ∧
    (∃ r₂ : Fin (χ.ω.width + 1) → LambdaField,
      Operators.blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
          ((M' + 1 - j) * p) ((M' + 1 - j) * p) (χ.ω.width + 1) -
        Operators.blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries) 0 0
          (χ.ω.width + 1) = Matrix.vecMulVec (e0 χ.ω.width) r₂) := by
  obtain ⟨h1, h2⟩ := hN F χ p hχ hF hD H hH hS PH v hHv hM' j hj1 hjM hcuts hcor
  exact ⟨firstRow_of_headDev _ p _ j h1, firstRow_of_headDev _ p _ _ h2⟩

end SkewRestorationClock.Compensation
