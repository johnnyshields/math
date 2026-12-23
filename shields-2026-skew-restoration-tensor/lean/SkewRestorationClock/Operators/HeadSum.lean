/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadSum.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.HeadBorder
import SkewRestorationClock.Ribbon.BoardsEqual
import SkewRestorationClock.Ribbon.EdgeCommon

/-!
# The head-restricted common sum

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`): the sum `𝒦⁺ + 𝒦⁻` of the principal blocks of the two readings is
common to mate and source (`lem:paired`, restricted to the head window).

* `blk_kOp_sum_eq`: an equality of full sums `𝒦(L₁) + 𝒦'(L₂) = 𝒦(L₃) + 𝒦'(L₄)` passes to the
  principal blocks of a window with cuts on both sides in each of the four boards.
* `head_common_sum`: for Schur-equal profiles the sum of the principal `𝒦`-blocks of the two readings
  is the same for the source and the mate, given the cuts of the four proper boards at the window
  ends.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix PowerSeries SkewRestorationClock.Ribbon SkewGluing

section Blocks

variable {K : Type*} [Field K] {m : ℕ}

theorem blk_kOp_sum_eq {a w : ℕ} (hw : a + (w + 1) ≤ m + 1)
    (L₁ L₂ L₃ L₄ : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (U₁ U₂ U₃ U₄ : K⟦X⟧)
    (h1 : constantCoeff U₁ ≠ 0) (h2 : constantCoeff U₂ ≠ 0) (h3 : constantCoeff U₃ ≠ 0)
    (h4 : constantCoeff U₄ ≠ 0)
    (hsum : kOp L₁ U₁ U₂ + kOp L₂ U₂ U₁ = kOp L₃ U₃ U₄ + kOp L₄ U₄ U₃)
    (c1 : IsCut L₁ a) (c1' : IsCut L₁ (a + (w + 1))) (c2 : IsCut L₂ a)
    (c2' : IsCut L₂ (a + (w + 1))) (c3 : IsCut L₃ a) (c3' : IsCut L₃ (a + (w + 1)))
    (c4 : IsCut L₄ a) (c4' : IsCut L₄ (a + (w + 1))) :
    kOp (blk L₁ a a (w + 1)) U₁ U₂ + kOp (blk L₂ a a (w + 1)) U₂ U₁ =
      kOp (blk L₃ a a (w + 1)) U₃ U₄ + kOp (blk L₄ a a (w + 1)) U₄ U₃ := by
  have := congrArg (fun N => blk N a a (w + 1)) hsum
  simp only [blk_add, blk_kOp _ _ _ h1 hw c1 c1', blk_kOp _ _ _ h2 hw c2 c2',
    blk_kOp _ _ _ h3 hw c3 c3', blk_kOp _ _ _ h4 hw c4 c4'] at this
  exact this

/-- A cut of `P = M_{1/U} L M_{H U}` at `i` is a cut of `L`. -/
theorem isCut_of_cutAt_projOp (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (H U : K⟦X⟧)
    (hU : constantCoeff U ≠ 0) (hHU : constantCoeff (H * U) ≠ 0) {i : ℕ}
    (h : ∀ a b : Fin (m + 1), (a : ℕ) < i → i ≤ (b : ℕ) → projOpOf L H U a b = 0) :
    IsCut L i := by
  have hL : L = mulMat m U * projOpOf L H U * mulMat m (H * U)⁻¹ := by
    have e1 : mulMat m U * mulMat m U⁻¹ = 1 := mulMat_mul_inv hU
    have e2 : mulMat m (H * U) * mulMat m (H * U)⁻¹ = 1 := mulMat_mul_inv hHU
    unfold projOpOf
    simp only [Matrix.mul_assoc, e2, Matrix.mul_one]
    rw [← Matrix.mul_assoc (mulMat m U), e1, Matrix.one_mul]
  intro k l hk hl
  by_cases hkl : k < m + 1 ∧ l < m + 1
  · have e : ext L k l = L ⟨k, hkl.1⟩ ⟨l, hkl.2⟩ := by simp [ext, hkl]
    rw [e]
    conv_lhs => rw [hL]
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hyk : (y : ℕ) ≤ k
    · by_cases hlx : l ≤ (x : ℕ)
      · rw [h y x (by omega) (by omega), mul_zero, zero_mul]
      · have hg : mulMat m (H * U)⁻¹ x ⟨l, hkl.2⟩ = 0 := by
          rw [mulMat_apply, if_neg (by simpa using hlx)]
        rw [hg, mul_zero]
    · have hg : mulMat m U ⟨k, hkl.1⟩ y = 0 := by
        rw [mulMat_apply, if_neg (by simpa using hyk)]
      rw [hg, zero_mul, zero_mul]
  · rw [ext, dif_neg hkl]

end Blocks

/-- **The head-restricted common sum** (`lem:paired` on the window `[a, a + w]`).  For two proper
boards `L_F`, `L_H` of `M_H` (`H = jtSeries`) with the common full sum `𝒦⁺ + 𝒦⁻`, and cuts of
`L_F`, `antiT L_F`, `L_H`, `antiT L_H` at both window ends, the sums of the principal `𝒦`-blocks
agree. -/
theorem head_common_sum {m a w : ℕ} (hw : a + (w + 1) ≤ m + 1)
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hK : kOp LF (unitU m LF jtSeries) (unitU m (antiT LF) jtSeries) +
        kOp (antiT LF) (unitU m (antiT LF) jtSeries) (unitU m LF jtSeries) =
      kOp LH (unitU m LH jtSeries) (unitU m (antiT LH) jtSeries) +
        kOp (antiT LH) (unitU m (antiT LH) jtSeries) (unitU m LH jtSeries))
    (cF : IsCut LF a) (cF' : IsCut LF (a + (w + 1)))
    (cFa : IsCut (antiT LF) a) (cFa' : IsCut (antiT LF) (a + (w + 1)))
    (cH : IsCut LH a) (cH' : IsCut LH (a + (w + 1)))
    (cHa : IsCut (antiT LH) a) (cHa' : IsCut (antiT LH) (a + (w + 1))) :
    kOp (blk LF a a (w + 1)) (unitU m LF jtSeries) (unitU m (antiT LF) jtSeries) +
        kOp (blk (antiT LF) a a (w + 1)) (unitU m (antiT LF) jtSeries) (unitU m LF jtSeries) =
      kOp (blk LH a a (w + 1)) (unitU m LH jtSeries) (unitU m (antiT LH) jtSeries) +
        kOp (blk (antiT LH) a a (w + 1)) (unitU m (antiT LH) jtSeries) (unitU m LH jtSeries) := by
  obtain ⟨hF', h0F', -⟩ := board_antiT hF h0F hlastF
  obtain ⟨hH', h0H', -⟩ := board_antiT hH h0H hlastH
  have u1 : constantCoeff (unitU m LF jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hF.row_eq_zero 0 h0F)]; exact one_ne_zero
  have u2 : constantCoeff (unitU m (antiT LF) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hF'.row_eq_zero 0 h0F')]; exact one_ne_zero
  have u3 : constantCoeff (unitU m LH jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)]; exact one_ne_zero
  have u4 : constantCoeff (unitU m (antiT LH) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH'.row_eq_zero 0 h0H')]; exact one_ne_zero
  exact blk_kOp_sum_eq hw LF (antiT LF) LH (antiT LH) _ _ _ _ u1 u2 u3 u4 hK cF cF' cFa cFa'
    cH cH' cHa cHa'

end SkewRestorationClock.Operators
