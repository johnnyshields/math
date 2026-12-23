/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/CopyRatio.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.CopyLog

/-!
# The ratios of a component in two readings

Formalizes `shields-2026-skew-restoration-clock.tex`, «A component enclosing the first active row»
(`lem:ceiling`, `eq:extreme-ratio`): "Thus the two ratios for the red comparison agree through
`U - h - 1`."

For a component `[g, y]` of the `t = 0` inverse of a strip `S`, the ratio `R = U_A / û` has
coefficients `R(m) = C(g + m, y) / (C(g, y) û(0))` (`coeff_compRatio`), where
`C = constM (indOp S S₁ S₂)`.  Hence two readings whose matrices agree on the column `y` through the
rows `g, …, g + d` have ratios agreeing through degree `d` up to the constant `û₃(0) / û₁(0)`
(`compRatio_agree`): the comparison needs only the reach bound of the difference.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators Matrix Finset PowerSeries

variable {p : ℕ}

theorem compU_eq (S : AnyStrip LambdaField p jtSeries) {C I : Finset (Fin p)} {g y : Fin p}
    (h : CompData (toep p jtSeries) (constM S.L) C I g y) :
    compU jtSeries (constM S.L) g y = PowerSeries.C ((constM S.L g y)⁻¹) *
      colSeries (constM S.L) g y := by
  ext k
  rw [coeff_C_mul, compU]
  by_cases hk : (g : ℕ) + k < p
  · rw [coeff_vecSeries _ _ hk]
    by_cases hky : (g : ℕ) + k ≤ y
    · rw [coeff_colSeries _ _ _ hky]
      have hmem : (⟨g + k, hk⟩ : Fin p) ∈ Icc g y :=
        Finset.mem_Icc.mpr ⟨Fin.mk_le_mk.mpr (by omega), Fin.mk_le_mk.mpr hky⟩
      rw [h.compInv_borderU hmem]
      ring
    · have hnm : (⟨g + k, hk⟩ : Fin p) ∉ Icc g y := fun hm =>
        hky (Fin.le_def.mp (Finset.mem_Icc.mp hm).2)
      rw [h.compInv_borderU_of_not_mem hnm]
      simp [colSeries, hky]
  · simp only [vecSeries, coeff_mk, dif_neg hk, colSeries]
    rw [dif_neg (by have := y.2; omega)]
    ring

/-- **The coefficients of the ratio `R = U_A / û`.** -/
theorem coeff_compRatio (hp : 0 < p) (S S₁ S₂ : AnyStrip LambdaField p jtSeries)
    {C I : Finset (Fin p)} {g y : Fin p}
    (h : CompData (toep p jtSeries) (constM S.L) C I g y) {m : ℕ} (hm : (g : ℕ) + m ≤ y) :
    coeff m (compRatio S g y) =
      constM (indOp S S₁ S₂) ⟨g + m, by have := y.2; omega⟩ y /
        (constM (indOp S S₁ S₂) g y * constantCoeff S.û) := by
  have hg : (g : ℕ) + 0 ≤ y := by have := h.hgy; simp only [Fin.le_def] at this; omega
  have e0 := extreme_ratio (S₁ := S₁) (S₂ := S₂) h (n := 0) hg
  have em := extreme_ratio (S₁ := S₁) (S₂ := S₂) h hm
  have hκ := h.ne
  have hgc := gaugeC_ne hp S S₁ S₂ y
  have hu := S.û_const_ne hp
  have hgfin : (⟨(g : ℕ) + 0, by have := y.2; omega⟩ : Fin p) = g := Fin.ext (by simp)
  rw [hgfin] at e0
  have hrat : compRatio S g y = PowerSeries.C ((constM S.L g y)⁻¹) *
      ((S.û)⁻¹ * colSeries (constM S.L) g y) := by
    rw [compRatio, compU_eq S h]; ring
  have c0 : coeff 0 ((S.û)⁻¹ * colSeries (constM S.L) g y) =
      (constantCoeff S.û)⁻¹ * constM S.L g y := by
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp only [coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv]
    congr 1
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_colSeries _ _ _ (by omega)]
    rfl
  rw [c0] at e0
  have em' : coeff m ((S.û)⁻¹ * colSeries (constM S.L) g y) =
      constM (indOp S S₁ S₂) ⟨g + m, by have := y.2; omega⟩ y / gaugeC S S₁ S₂ y := by
    rw [em]; field_simp
  rw [hrat, coeff_C_mul, em', e0]
  field_simp

/-- The corner of the `t = 0` matrix of a strip is the gauge constant times `û(0)⁻¹ (L₀)_{g y}`. -/
theorem indOp_corner (S S₁ S₂ : AnyStrip LambdaField p jtSeries) {C I : Finset (Fin p)}
    {g y : Fin p} (h : CompData (toep p jtSeries) (constM S.L) C I g y) :
    constM (indOp S S₁ S₂) g y =
      gaugeC S S₁ S₂ y * ((constantCoeff S.û)⁻¹ * constM S.L g y) := by
  have hg : (g : ℕ) + 0 ≤ y := by have := h.hgy; simp only [Fin.le_def] at this; omega
  have e0 := extreme_ratio (S₁ := S₁) (S₂ := S₂) h (n := 0) hg
  have hgfin : (⟨(g : ℕ) + 0, by have := y.2; omega⟩ : Fin p) = g := Fin.ext (by simp)
  rw [hgfin] at e0
  rw [e0]
  congr 1
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  simp only [coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv]
  congr 1
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_colSeries _ _ _ (by omega)]
  rfl

theorem indOp_corner_ne (hp : 0 < p) (S S₁ S₂ : AnyStrip LambdaField p jtSeries)
    {C I : Finset (Fin p)} {g y : Fin p} (h : CompData (toep p jtSeries) (constM S.L) C I g y) :
    constM (indOp S S₁ S₂) g y ≠ 0 := by
  rw [indOp_corner S S₁ S₂ h]
  exact mul_ne_zero (gaugeC_ne hp S S₁ S₂ y)
    (mul_ne_zero (inv_ne_zero (S.û_const_ne hp)) h.ne)

/-- **The ratios of two readings agree through degree `d` up to a constant** when the two matrices
agree on the column `y` in the rows `g, …, g + d`. -/
theorem compRatio_agree (hp : 0 < p) (S S' S₁ S₂ : AnyStrip LambdaField p jtSeries)
    {C I C' I' : Finset (Fin p)} {g y : Fin p}
    (h : CompData (toep p jtSeries) (constM S.L) C I g y)
    (h' : CompData (toep p jtSeries) (constM S'.L) C' I' g y) {d : ℕ}
    (hdy : (g : ℕ) + d ≤ y)
    (hag : ∀ m, m ≤ d → ∀ hm : (g : ℕ) + m < p,
      constM (indOp S S₁ S₂) ⟨g + m, hm⟩ y = constM (indOp S' S₁ S₂) ⟨g + m, hm⟩ y) :
    ∀ m, m ≤ d → coeff m (compRatio S g y) =
      (constantCoeff S'.û / constantCoeff S.û) * coeff m (compRatio S' g y) := by
  intro m hmd
  have hm : (g : ℕ) + m ≤ y := by omega
  have hmp : (g : ℕ) + m < p := by have := y.2; omega
  have h0 : constM (indOp S S₁ S₂) g y = constM (indOp S' S₁ S₂) g y := by
    have := hag 0 (Nat.zero_le _) (by have := y.2; omega)
    exact this
  rw [coeff_compRatio hp S S₁ S₂ h hm, coeff_compRatio hp S' S₁ S₂ h' hm, hag m hmd hmp, h0]
  have hc := indOp_corner_ne hp S' S₁ S₂ h'
  have hu := S.û_const_ne hp
  have hu' := S'.û_const_ne hp
  field_simp

end SkewRestorationClock.Domino
