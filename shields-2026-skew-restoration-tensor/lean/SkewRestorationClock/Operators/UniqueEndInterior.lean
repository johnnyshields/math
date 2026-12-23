/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/UniqueEndInterior.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.UniqueEndPaired
import SkewRestorationClock.Operators.UniqueEndGauge
import SkewRestorationClock.Operators.EnterObserved
import SkewRestorationClock.Ribbon.CutsToEdge

/-!
# The energy of an interior edge of the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`, `eq:energy`): "On an interior edge take the double pole coefficient in
`eq:energy` at `v = d`; the two moving constants have residues `u_1`, `1 - u_1`".

`interior_energy_zero`: for the windows `[a, a + w]` and `[a + p, a + p + w]` of a board with a
stationary source, the energy `edgeEnergy b ζ (B' - B)` of the edge of the plus reading plus that of
the minus reading is zero, where `ζ` is the series of the moving multiplier of the edge
(`Zmat = M_ζ`), whose constant coefficient is the `(0, b)` entry of the head `1`
(`constantCoeff_zeta`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon PowerSeries Matrix

section Zeta

variable {K : Type*} [Field K] {m : ℕ}

/-- The series of the moving multiplier: `Zmat = M_ζ`. -/
noncomputable def zetaSeries (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (u : K⟦X⟧) (s : ℕ) : K⟦X⟧ :=
  PowerSeries.mk fun n => coeff (n + s) (drive P u s)

theorem zmat_eq_mulMat_zeta (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (u : K⟦X⟧) (s w : ℕ) :
    Zmat P u s (w + 1) = mulMat w (zetaSeries P u s) := by
  ext i j
  simp only [Zmat, mulMat_apply, Matrix.of_apply, zetaSeries, coeff_mk]

end Zeta

theorem constantCoeff_zeta {m w p b : ℕ} (P : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (hpw : p + (w + 1) ≤ m + 1)
    (hrow : ∀ k : ℕ, p + (w + 1) ≤ k → ext P p k = 0) :
    constantCoeff (zetaSeries P ((X : LambdaField⟦X⟧) ^ b) p) =
      dDiag (blk P p p (w + 1)) b 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, zetaSeries, coeff_mk, zero_add]
  unfold drive dDiag
  have hp : p < m + 1 := by omega
  rw [coeff_ofVec_of_lt _ hp]
  simp only [Matrix.mulVec, dotProduct, coeffVec_apply]
  by_cases hb : 0 + b < w + 1
  · rw [dif_pos hb]
    rw [Finset.sum_eq_single (⟨p + b, by omega⟩ : Fin (m + 1))]
    · rw [← pow_add, coeff_X_pow, if_pos rfl, mul_one]
      simp only [blk, Matrix.of_apply]
      rw [← ext_fin P ⟨p, hp⟩ ⟨p + b, by omega⟩]
      simp
    · intro k _ hk
      rw [← pow_add, coeff_X_pow, if_neg (fun h => hk (Fin.ext h)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dif_neg hb]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : (k : ℕ) = p + b
    · have := hrow k (by omega)
      rw [show ext P p (k : ℕ) = P ⟨p, hp⟩ k from ext_fin P ⟨p, hp⟩ k] at this
      rw [this, zero_mul]
    · rw [← pow_add, coeff_X_pow, if_neg hk, mul_zero]

/-- The five cuts of `eq:edge` for the windows `a` and `a + p`. -/
def FiveCuts {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (a p w : ℕ) : Prop :=
  IsCut L p ∧ IsCut L a ∧ IsCut L (a + (w + 1)) ∧ IsCut L (a + p) ∧ IsCut L (a + p + (w + 1))

theorem edgeReading_of_fiveCuts {m w a p : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : 0 ∉ C)
    (hlast : Fin.last m ∉ I) (hc : FiveCuts L a p w) {D1 D0 : DerL} {u : LambdaField⟦X⟧}
    (hD1 : IsVariation D1 m jtSeries ((X : LambdaField⟦X⟧) ^ p * u))
    (hD0 : IsVariation D0 m jtSeries ((X : LambdaField⟦X⟧) ^ 0 * u)) :
    EdgeReading D1 D0 u p (w + 1) a (projOp m L jtSeries) := by
  obtain ⟨cs, ca, caw, cas, casw⟩ := hc
  have z : CutAt (projOp m L jtSeries) 0 := fun a b ha hb => absurd ha (Nat.not_lt_zero _)
  have e1 := cutAt_projOp_of_isCut L jtSeries cs
  have e2 := cutAt_projOp_of_isCut L jtSeries ca
  have e3 := cutAt_projOp_of_isCut L jtSeries caw
  have e4 := cutAt_projOp_of_isCut L jtSeries cas
  have e5 := cutAt_projOp_of_isCut L jtSeries casw
  exact edgeReading_plus hL h0 hlast hD1 hD0
    (edgeCuts_of_cutAt _ u p (w + 1) a e1 e2 (by simpa [add_assoc] using e5))
    (edgeCuts_of_cutAt _ u 0 (w + 1) a z e2 (by simpa using e3))
    (edgeCuts_of_cutAt _ u 0 (w + 1) (a + p) z e4 (by simpa [add_assoc] using e5))

/-- **The summed energy of an interior edge of the mate vanishes.**  The windows `[a, a + w]` and
`[a + p, a + p + w]` are cut in the four readings, the source blocks are stationary, and the variations
`∂_{z^{p + b}}`, `∂_{z^b}` exist; then `edgeEnergy b ζ^+ (B'^+ - B^+) + edgeEnergy b ζ^- (B'^- - B^-) = 0`
for `ζ^± = zetaSeries` of the moving multipliers. -/
theorem interior_energy_zero {m w a p b : ℕ}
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
    (hb : 1 ≤ b) (hbm : p + b ≤ m)
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k)) :
    edgeEnergy b (zetaSeries (projOp m LH jtSeries) ((X : LambdaField⟦X⟧) ^ b) p)
        (blk (projOp m LH jtSeries) (a + p) (a + p) (w + 1) -
          blk (projOp m LH jtSeries) a a (w + 1)) +
      edgeEnergy b (zetaSeries (projOp m (antiT LH) jtSeries) ((X : LambdaField⟦X⟧) ^ b) p)
        (blk (projOp m (antiT LH) jtSeries) (a + p) (a + p) (w + 1) -
          blk (projOp m (antiT LH) jtSeries) a a (w + 1)) = 0 := by
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlastF
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlastH
  have hH0 : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hsum := common_P_sum hF hH h0F h0H hlastF hlastH hH0 hχ (exists_letter_derivation m)
    (exists_variation m)
  obtain ⟨D1, hD1⟩ := hvar (p + b) (by omega) hbm
  obtain ⟨D0, hD0⟩ := hvar b hb (by omega)
  have hD1' : IsVariation D1 m jtSeries ((X : LambdaField⟦X⟧) ^ p * (X : LambdaField⟦X⟧) ^ b) := by
    rw [← pow_add]; exact hD1
  have hD0' : IsVariation D0 m jtSeries ((X : LambdaField⟦X⟧) ^ 0 * (X : LambdaField⟦X⟧) ^ b) := by
    rw [pow_zero, one_mul]; exact hD0
  have rF := edgeReading_of_fiveCuts hF h0F hlastF cF hD1' hD0'
  have rG := edgeReading_of_fiveCuts hF' h0F' hlF' cG hD1' hD0'
  have rH := edgeReading_of_fiveCuts hH h0H hlastH cH hD1' hD0'
  have rK := edgeReading_of_fiveCuts hH' h0H' hlH' cK hD1' hD0'
  have hcom := energy_sum_common hw rH rK rF rG (by rw [hsum])
  rw [statP, statM] at hcom
  have hT := tmat_X_pow (K := LambdaField) b (w + 1)
  have key := energy_zero_of_common (Tmat ((X : LambdaField⟦X⟧) ^ b) (w + 1))
    (blk (projOp m LH jtSeries) a a (w + 1))
    (blk (projOp m LH jtSeries) (a + p) (a + p) (w + 1))
    (Zmat (projOp m LH jtSeries) ((X : LambdaField⟦X⟧) ^ b) p (w + 1))
    (blk (projOp m (antiT LH) jtSeries) a a (w + 1))
    (blk (projOp m (antiT LH) jtSeries) (a + p) (a + p) (w + 1))
    (Zmat (projOp m (antiT LH) jtSeries) ((X : LambdaField⟦X⟧) ^ b) p (w + 1))
    (blk (projOp m LF jtSeries) a a (w + 1)) (blk (projOp m (antiT LF) jtSeries) a a (w + 1))
    (Zmat (projOp m LF jtSeries) ((X : LambdaField⟦X⟧) ^ b) p (w + 1))
    (Zmat (projOp m (antiT LF) jtSeries) ((X : LambdaField⟦X⟧) ^ b) p (w + 1))
    (tmat_zmat_comm _ _ _ _) (tmat_zmat_comm _ _ _ _) hcom
  rw [hT, zmat_eq_mulMat_zeta, zmat_eq_mulMat_zeta] at key
  rw [← edgeEnergy_eq_energyExpr, ← edgeEnergy_eq_energyExpr] at key
  rw [← sub_eq_zero] at key ⊢
  simpa using key

end SkewRestorationClock.Operators
