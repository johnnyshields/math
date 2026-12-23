/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/IntervalProjection.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Operators.HeadBlocks
import SkewRestorationClock.Operators.Edge

/-!
# The projection of a board on a large interval

Formalizes `shields-2026-skew-restoration-clock.tex`, «Private return» (`lem:private-return`,
proof): "On a whole large interval the bare inverse is that of \(T_K\).  The outside cuts localize
both triangular multiplications, giving the two formulas by `eq:operators`."

Let `L` be a padded inverse of `M_H` with cuts at the ends `A` and `A + (w + 1)` of an interval
(the large interval `[A, A + w]` of a mate, separated from the rest by the cuts at `A` and `B + 1`),
and `LY` the padded inverse of the component, `blk L A A (w + 1) = LY`.  The block of the projection
`P = M_{1/U} L M_{HU}` on the whole interval is `M_{1/U} LY M_{HU}` (`blk_projOpOf`), and the blocks
at the windows inside the interval are its sub-blocks (`blk_sub`).  If the multiplier `U` of the
board is the multiplier `UY` of the component times a series `R` (the ratio of the gauges), then
the block is `M_{1/R} P_Y M_R` (`blk_projOpOf_conj`): the projection of the board on the interval is
the projection of the component conjugated by the Toeplitz matrix of the gauge ratio, and is the
projection of the component itself when `R` is `1` through degree `w` (`blk_projOpOf_of_ratio_one`).

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewRestorationClock.Operators PowerSeries Matrix

variable {K : Type*} [Field K] {m : ℕ}

/-- The extension of a block is the shifted extension. -/
theorem ext_blk_shift {X : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {a n i j : ℕ} (hi : i < n + 1)
    (hj : j < n + 1) : Operators.ext (blk X a a (n + 1)) i j = Operators.ext X (a + i) (a + j) := by
  unfold Operators.ext blk
  simp only [Matrix.of_apply, hi, hj, and_self, dite_true]
  unfold Operators.ext
  simp

/-- **A block inside a block**: an entry of the block of `X` at the window `c`, inside the window
`a`, is the entry of `blk X a a (n + 1)` at the offset `c - a`. -/
theorem blk_sub (X : Matrix (Fin (m + 1)) (Fin (m + 1)) K) {a n c ℓ : ℕ} (hac : a ≤ c)
    (hc : c + ℓ ≤ a + (n + 1)) (i j : Fin ℓ) :
    blk X c c ℓ i j = Operators.ext (blk X a a (n + 1)) ((c - a) + i) ((c - a) + j) := by
  have hi := i.2
  have hj := j.2
  rw [ext_blk_shift (by omega) (by omega)]
  simp only [blk, Matrix.of_apply]
  rw [show a + ((c - a) + (i : ℕ)) = c + i by omega, show a + ((c - a) + (j : ℕ)) = c + j by omega]

/-- **The projection on a large interval is the conjugate of the projection of the component by
the gauge ratio.** -/
theorem blk_projOpOf_conj (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (H U UY R : K⟦X⟧)
    {A w : ℕ} (hw : A + (w + 1) ≤ m + 1) (hc1 : IsCut L A) (hc2 : IsCut L (A + (w + 1)))
    (hU : U = UY * R) :
    blk (projOpOf L H U) A A (w + 1) =
      mulMat w R⁻¹ * projOpOf (blk L A A (w + 1)) H UY * mulMat w R := by
  rw [blk_projOpOf L H U hw hc1 hc2]
  unfold projOpOf
  have e1 : mulMat w U⁻¹ = mulMat w R⁻¹ * mulMat w UY⁻¹ := by
    rw [hU, PowerSeries.mul_inv_rev, mulMat_mul]
  have e2 : mulMat w (H * U) = mulMat w (H * UY) * mulMat w R := by
    rw [hU, ← mul_assoc, mulMat_mul]
  rw [e1, e2]
  simp only [Matrix.mul_assoc]

/-- **With gauge ratio `1` through degree `w` the projection on the interval is the projection of
the component.** -/
theorem blk_projOpOf_of_ratio_one (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (H U UY R : K⟦X⟧)
    {A w : ℕ} (hw : A + (w + 1) ≤ m + 1) (hc1 : IsCut L A) (hc2 : IsCut L (A + (w + 1)))
    (hU : U = UY * R) (hR : ∀ k ≤ w, coeff k R = coeff k 1) :
    blk (projOpOf L H U) A A (w + 1) = projOpOf (blk L A A (w + 1)) H UY := by
  rw [blk_projOpOf_conj L H U UY R hw hc1 hc2 hU]
  have h0 : constantCoeff R ≠ 0 := by
    have := hR 0 (Nat.zero_le _)
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply] at this
    rw [this]; simp
  have h1 : mulMat w R = 1 := by rw [mulMat_congr (g := (1 : K⟦X⟧)) hR, mulMat_one]
  have h2 : mulMat w R⁻¹ = 1 := by
    have := mulMat_mul (m := w) R R⁻¹
    rw [PowerSeries.mul_inv_cancel R h0, mulMat_one, h1, Matrix.one_mul] at this
    exact this.symm
  rw [h1, h2, Matrix.one_mul, Matrix.mul_one]

/-- **The block of the mate's projection on a large interval against the trial's.**  Two boards
`L` (the mate) and `LT` (the trial) with cuts at both ends of the interval and the same block there
(the same component), with multipliers `U` and `UT`: the block of the mate's projection is
`M_{1/R} (trial block) M_R` with the ratio `R = U / UT` of the gauges.  This is the hypothesis `hproj`
of `Operators.CoveredBlock` with `S = R⁻¹`, `S R = 1`. -/
theorem blk_projOpOf_trial (L LT : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (H U UT : K⟦X⟧)
    {A w : ℕ} (hw : A + (w + 1) ≤ m + 1) (hc1 : IsCut L A) (hc2 : IsCut L (A + (w + 1)))
    (hd1 : IsCut LT A) (hd2 : IsCut LT (A + (w + 1)))
    (hL : blk L A A (w + 1) = blk LT A A (w + 1)) (hUT : constantCoeff UT ≠ 0) :
    blk (projOpOf L H U) A A (w + 1) =
      mulMat w (U * UT⁻¹)⁻¹ * blk (projOpOf LT H UT) A A (w + 1) * mulMat w (U * UT⁻¹) := by
  have hU : U = UT * (U * UT⁻¹) := by
    rw [mul_comm U, ← mul_assoc, PowerSeries.mul_inv_cancel UT hUT, one_mul]
  rw [blk_projOpOf_conj L H U UT (U * UT⁻¹) hw hc1 hc2 hU, hL, blk_projOpOf LT H UT hw hd1 hd2]
  rfl

end SkewRestorationClock.Probes
