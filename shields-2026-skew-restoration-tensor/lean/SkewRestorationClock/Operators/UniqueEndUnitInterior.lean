/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/UniqueEndUnitInterior.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.UniqueEndInterior
import SkewRestorationClock.Operators.UniqueEndUnitStart
import SkewRestorationClock.Operators.UniqueEndZero
import SkewRestorationClock.Ribbon.DriverChain

/-!
# The energy of an interior edge at span zero

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`, `eq:energy`, `d = 0`): the constant driver `u = 1`, `T = 1`.

`interior_energy_unit`: for the windows `[a, a + w]` and `[a + p, a + p + w]` of a board with a
stationary source, the summed energy of the edge of the two readings at `T = 1`,
`∑_σ (tr N^σ + tr (N^σ)² - 2 tr (Z^σ N^σ))`, `N^σ = B'^σ - B^σ`, `Z^σ = M_{ζ^σ}`, is zero
(`energy_sum_common_zero`, `energy_zero_of_common`, `energy_identity`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon PowerSeries Matrix

theorem edgeReading0_of_fiveCuts {m w a p : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : 0 ∉ C)
    (hlast : Fin.last m ∉ I) (hc : FiveCuts L a p w) {D1 : DerL}
    (hD1 : IsVariation D1 m jtSeries ((X : LambdaField⟦X⟧) ^ p * 1)) :
    EdgeReading0 D1 p (w + 1) a (projOp m L jtSeries) := by
  obtain ⟨cs, ca, caw, cas, casw⟩ := hc
  have z : CutAt (projOp m L jtSeries) 0 := fun a b ha hb => absurd ha (Nat.not_lt_zero _)
  have e1 := cutAt_projOp_of_isCut L jtSeries cs
  have e2 := cutAt_projOp_of_isCut L jtSeries ca
  have e3 := cutAt_projOp_of_isCut L jtSeries caw
  have e4 := cutAt_projOp_of_isCut L jtSeries cas
  have e5 := cutAt_projOp_of_isCut L jtSeries casw
  exact ⟨motion_of_board hL h0 hlast hD1, projOp_idem hL h0,
    edgeCuts_of_cutAt _ 1 p (w + 1) a e1 e2 (by simpa [add_assoc] using e5),
    edgeCuts_of_cutAt _ 1 0 (w + 1) a z e2 (by simpa using e3),
    edgeCuts_of_cutAt _ 1 0 (w + 1) (a + p) z e4 (by simpa [add_assoc] using e5)⟩

/-- The energy expression at `T = 1` in terms of the change `N = B' - B`. -/
theorem energyExpr_one {w : ℕ} (A B Z : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) :
    energyExpr (Tmat (1 : LambdaField⟦X⟧) (w + 1)) A B Z =
      Matrix.trace (B - A) + Matrix.trace ((B - A) * (B - A)) - 2 * Matrix.trace (Z * (B - A)) := by
  have h := Operators.energy_identity (Tmat (1 : LambdaField⟦X⟧) (w + 1)) Z A B
    (by rw [tmat_one, Matrix.one_mul, Matrix.mul_one])
  unfold energyExpr
  rw [h, tmat_one]
  simp only [Matrix.one_mul]

/-- **The summed energy of an interior edge of the mate at `T = 1` vanishes.** -/
theorem interior_energy_unit {m w a p : ℕ}
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hw : a + p + (w + 1) ≤ m + 1)
    (cF : FiveCuts LF a p w) (cG : FiveCuts (antiT LF) a p w)
    (cH : FiveCuts LH a p w) (cK : FiveCuts (antiT LH) a p w)
    (statP : blk (projOp m LF jtSeries) (a + p) (a + p) (w + 1) =
      blk (projOp m LF jtSeries) a a (w + 1))
    (statM : blk (projOp m (antiT LF) jtSeries) (a + p) (a + p) (w + 1) =
      blk (projOp m (antiT LF) jtSeries) a a (w + 1))
    (hp1 : 1 ≤ p) (hpm : p ≤ m)
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k)) :
    (Matrix.trace (blk (projOp m LH jtSeries) (a + p) (a + p) (w + 1) -
          blk (projOp m LH jtSeries) a a (w + 1)) +
        Matrix.trace ((blk (projOp m LH jtSeries) (a + p) (a + p) (w + 1) -
            blk (projOp m LH jtSeries) a a (w + 1)) *
          (blk (projOp m LH jtSeries) (a + p) (a + p) (w + 1) -
            blk (projOp m LH jtSeries) a a (w + 1))) -
        2 * Matrix.trace (Zmat (projOp m LH jtSeries) 1 p (w + 1) *
          (blk (projOp m LH jtSeries) (a + p) (a + p) (w + 1) -
            blk (projOp m LH jtSeries) a a (w + 1)))) +
      (Matrix.trace (blk (projOp m (antiT LH) jtSeries) (a + p) (a + p) (w + 1) -
          blk (projOp m (antiT LH) jtSeries) a a (w + 1)) +
        Matrix.trace ((blk (projOp m (antiT LH) jtSeries) (a + p) (a + p) (w + 1) -
            blk (projOp m (antiT LH) jtSeries) a a (w + 1)) *
          (blk (projOp m (antiT LH) jtSeries) (a + p) (a + p) (w + 1) -
            blk (projOp m (antiT LH) jtSeries) a a (w + 1))) -
        2 * Matrix.trace (Zmat (projOp m (antiT LH) jtSeries) 1 p (w + 1) *
          (blk (projOp m (antiT LH) jtSeries) (a + p) (a + p) (w + 1) -
            blk (projOp m (antiT LH) jtSeries) a a (w + 1)))) = 0 := by
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlastF
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlastH
  have hH0 : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hsum := common_P_sum hF hH h0F h0H hlastF hlastH hH0 hχ (exists_letter_derivation m)
    (exists_variation m)
  obtain ⟨D1, hD1⟩ := hvar p hp1 hpm
  have hD1' : IsVariation D1 m jtSeries ((X : LambdaField⟦X⟧) ^ p * 1) := by
    rw [mul_one]; exact hD1
  have rF := edgeReading0_of_fiveCuts hF h0F hlastF cF hD1'
  have rG := edgeReading0_of_fiveCuts hF' h0F' hlF' cG hD1'
  have rH := edgeReading0_of_fiveCuts hH h0H hlastH cH hD1'
  have rK := edgeReading0_of_fiveCuts hH' h0H' hlH' cK hD1'
  have hcom := energy_sum_common_zero hw rH rK rF rG (by rw [hsum])
  rw [statP, statM] at hcom
  have key := energy_zero_of_common (Tmat (1 : LambdaField⟦X⟧) (w + 1))
    (blk (projOp m LH jtSeries) a a (w + 1))
    (blk (projOp m LH jtSeries) (a + p) (a + p) (w + 1))
    (Zmat (projOp m LH jtSeries) 1 p (w + 1))
    (blk (projOp m (antiT LH) jtSeries) a a (w + 1))
    (blk (projOp m (antiT LH) jtSeries) (a + p) (a + p) (w + 1))
    (Zmat (projOp m (antiT LH) jtSeries) 1 p (w + 1))
    (blk (projOp m LF jtSeries) a a (w + 1)) (blk (projOp m (antiT LF) jtSeries) a a (w + 1))
    (Zmat (projOp m LF jtSeries) 1 p (w + 1))
    (Zmat (projOp m (antiT LF) jtSeries) 1 p (w + 1))
    (tmat_zmat_comm _ _ _ _) (tmat_zmat_comm _ _ _ _) hcom
  rw [energyExpr_one, energyExpr_one] at key
  exact key

/-- **The diagonal of the change of the principal blocks is the change of the unit indicators.** -/
theorem diag_change_unit {m w a a' : ℕ} {C I : Finset (Fin (m + 1))}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hw : a + (w + 1) ≤ m + 1) (hw' : a' + (w + 1) ≤ m + 1)
    (c1 : IsCut L a) (c2 : IsCut L (a + (w + 1))) (c1' : IsCut L a') (c2' : IsCut L (a' + (w + 1)))
    (hvan : ∀ x y : Fin (w + 1), (x : ℕ) + 0 < (y : ℕ) →
      (blk (projOp m L jtSeries) a' a' (w + 1) - blk (projOp m L jtSeries) a a (w + 1)) x y = 0)
    (x : ℕ) (hx : x ≤ w) :
    (blk (projOp m L jtSeries) a' a' (w + 1) - blk (projOp m L jtSeries) a a (w + 1))
        ⟨x, by omega⟩ ⟨x, by omega⟩ =
      (if a' + x ∈ startsColor e 1 then (1 : LambdaField) else 0) -
        (if a + x ∈ startsColor e 1 then 1 else 0) := by
  classical
  set H0 := HeadBoard.ofWindow he hweak hL hw c1 c2 with hH0
  set H1 := HeadBoard.ofWindow he hweak hL hw' c1' c2' with hH1
  have gP : mulMat w (unitU m L jtSeries)⁻¹ * (H1.L - H0.L) * mulMat w (valueV m L jtSeries) =
      blk (projOp m L jtSeries) a' a' (w + 1) - blk (projOp m L jtSeries) a a (w + 1) := by
    rw [projOp_head he hweak hL h0 hw' c1' c2', projOp_head he hweak hL h0 hw c1 c2]
    rw [Matrix.mul_sub, Matrix.sub_mul]
  have peel := gauge_peel (unitU m L jtSeries)⁻¹ (valueV m L jtSeries) (gauge_inv_const hL h0)
    (valueV_const hL h0) 0 (H1.L - H0.L) _ gP.symm hvan
  have hupL : ∀ x y : Fin (w + 1), x < y → H1.L x y = H0.L x y := by
    intro x y h
    have := peel.1 x y (by simpa using h)
    rw [Matrix.sub_apply] at this
    exact sub_eq_zero.mp this
  set xF : Fin (w + 1) := ⟨x, by omega⟩ with hxF
  have e1 : ∀ A : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField, dDiag A 0 x = A xF xF := by
    intro A; unfold dDiag; rw [dif_pos (by omega)]; simp [Fin.ext_iff, hxF]
  have s3 : (blk (projOp m L jtSeries) a' a' (w + 1) - blk (projOp m L jtSeries) a a (w + 1)) xF xF
      = dDiag (blk (projOp m L jtSeries) a' a' (w + 1) -
        blk (projOp m L jtSeries) a a (w + 1)) 0 x := (e1 _).symm
  have s4 := (peel.2 x).symm
  have s5 : dDiag (H1.L - H0.L) 0 x = H1.L xF xF - H0.L xF xF := by
    rw [e1, Matrix.sub_apply]
  have := unit_diff_eq_diag H1 H0 hupL xF
  have hxn : ((xF : Fin (w + 1)) : ℕ) = x := rfl
  rw [hxn] at this
  show (blk (projOp m L jtSeries) a' a' (w + 1) - blk (projOp m L jtSeries) a a (w + 1)) xF xF = _
  rw [s3, s4, s5, ← this]
  have u1 := ofWindow_startUnit he hweak hL hw' c1' c2' x
  have u0 := ofWindow_startUnit he hweak hL hw c1 c2 x
  have k1 : (if x ∈ startsColor H1.e 1 then (1 : LambdaField) else 0) =
      if a' + x ∈ startsColor e 1 then 1 else 0 := by
    by_cases h1 : x ∈ startsColor H1.e 1
    · rw [if_pos h1, if_pos (u1.mp h1).1]
    · have : ¬ a' + x ∈ startsColor e 1 := fun h => h1 (u1.mpr ⟨h, by omega⟩)
      rw [if_neg h1, if_neg this]
  have k0 : (if x ∈ startsColor H0.e 1 then (1 : LambdaField) else 0) =
      if a + x ∈ startsColor e 1 then 1 else 0 := by
    by_cases h1 : x ∈ startsColor H0.e 1
    · rw [if_pos h1, if_pos (u0.mp h1).1]
    · have : ¬ a + x ∈ startsColor e 1 := fun h => h1 (u0.mpr ⟨h, by omega⟩)
      rw [if_neg h1, if_neg this]
  rw [k1, k0]

end SkewRestorationClock.Operators
