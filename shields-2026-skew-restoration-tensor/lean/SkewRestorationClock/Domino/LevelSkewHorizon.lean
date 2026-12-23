/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/LevelSkewHorizon.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.LevelSkewCore
import SkewRestorationClock.Domino.HorizonTripleOf

/-!
# The level skew of the red and blue matrices of a lift context

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`lem:lift-horizon`, `eq:level-skew`): "A single inverse transform loses at most `p - 1` orders, so
the two-sided skew law holds through degree `p` in the split basis.  Inverting gives
`eq:level-skew` for both differences there."

`levelSkewHorizon_of`: `LevelSkewHorizon` from `thm:pitch` (through the turn relation of the
strips) and the last-head geometry (through the horizon sum and the agreement of the cyclic
products): the adjoint relations of the four projections for the pairings `[z^w] W x y` and the
constancy of `W₃ / W` through degree `2p + w` give the level skew of `(P₁ - P₃) M_{1/W}` and
`(P₁ - P₄) M_{1/W}` (`levelSkew_of_adjoint`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p w : ℕ}

theorem dag_dag_gram (hw : w < p) (M : Matrix (Fin p) (Fin p) (LaurentSeries LambdaField)) :
    dag (reflect p w hw) (gramU p w) (dag (reflect p w hw) (gramU p w) M) = M := by
  ext a b
  simp only [dag_apply]
  have hs : ∀ i, (reflect p w hw).symm i = reflect p w hw i := fun i => rfl
  have hinv : ∀ i, (reflect p w hw).symm ((reflect p w hw).symm i) = i := fun i => by
    rw [hs]
    exact Equiv.symm_apply_apply (reflect p w hw) i
  have hu : ∀ i, gramU p w ((reflect p w hw).symm i) = gramU p w i := fun i => by
    apply Units.ext
    simp only [gramU, Units.val_mk0]
    rw [hs, carry_reflect hw i]
  rw [hinv a, hinv b, hu a, hu b]
  have ha : (gramU p w a : LaurentSeries LambdaField) ≠ 0 := (gramU p w a).ne_zero
  have hb : (gramU p w b : LaurentSeries LambdaField) ≠ 0 := (gramU p w b).ne_zero
  simp only [Units.val_inv_eq_inv_val]
  field_simp

theorem E_const_of_agree {W W₃ : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0) {κ : LambdaField}
    {N : ℕ} (h : ∀ n, n ≤ N → coeff n W₃ = κ * coeff n W) :
    ∀ n, n ≤ N → coeff n (W₃ * W⁻¹) = if n = 0 then κ else 0 := by
  have e : W₃ * W⁻¹ = C κ + (W₃ - C κ * W) * W⁻¹ := by
    have h1 : W * W⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hW
    calc W₃ * W⁻¹ = C κ * (W * W⁻¹) + (W₃ - C κ * W) * W⁻¹ := by ring
      _ = C κ + (W₃ - C κ * W) * W⁻¹ := by rw [h1, mul_one]
  obtain ⟨r, hr⟩ : X ^ (N + 1) ∣ (W₃ - C κ * W) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    rw [map_sub, coeff_C_mul, h n (by omega), sub_self]
  intro n hn
  rw [e, map_add, hr, mul_assoc, coeff_X_pow_mul', if_neg (by omega), coeff_C]
  simp

/-- **`LevelSkewHorizon` from `thm:pitch` and the last-head geometry.** -/
theorem levelSkewHorizon_of (hThm : ThmPitch) (hGeo : LastHeadGeometry) : LevelSkewHorizon := by
  intro p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx
  have hp2 : 2 ≤ p := ctx.setting.hp
  have hp : 0 < p := by omega
  have hw := ctx.setting.hw
  obtain ⟨hχ, hχ', hs⟩ := ctx.base.pair
  have hch : χ.IsChartOf χ.parent := ⟨0, (translate_zero).symm⟩
  have hch' : χ'.IsChartOf χ'.parent := ⟨0, (translate_zero).symm⟩
  have hFc := hχ.1.isConnectedSkew_parent_of hch
  have hHc := hχ'.1.isConnectedSkew_parent_of hch'
  have hVF := varies_le_two hThm hχ
  have hVH := varies_le_two hThm hχ'
  have hNF : span χ.parent = 2 * p + w := by
    have h1 := span_cellProfile hFc
    rw [ctx.base.hcF] at h1
    exact h1.symm.trans ctx.spanF
  have hNH : span χ'.parent = 2 * p + w := by
    have h1 := span_cellProfile hHc
    rw [ctx.base.hcH] at h1
    exact h1.symm.trans ctx.spanH
  obtain ⟨T₃, T₄, hcan, hor⟩ := ctx.strips
  obtain ⟨⟨-, hL1, hL2, hL3, hL4⟩, -⟩ := hcan
  have d12 : dag (reflect p w hw) (gramU p w)
      (S₁.L.map (HahnSeries.ofPowerSeries ℤ LambdaField)) =
        S₂.L.map (HahnSeries.ofPowerSeries ℤ LambdaField) :=
    turnedStrip_L_eq_dag hFc hp2 hw hNF hVF hL1 hL2
      (HahnSeries.ofPowerSeries ℤ LambdaField) laurent_X_ne_zero
  have d34 : dag (reflect p w hw) (gramU p w)
      (T₃.L.map (HahnSeries.ofPowerSeries ℤ LambdaField)) =
        T₄.L.map (HahnSeries.ofPowerSeries ℤ LambdaField) :=
    turnedStrip_L_eq_dag hHc hp2 hw hNH hVH hL3 hL4
      (HahnSeries.ofPowerSeries ℤ LambdaField) laurent_X_ne_zero
  have d43 : dag (reflect p w hw) (gramU p w)
      (T₄.L.map (HahnSeries.ofPowerSeries ℤ LambdaField)) =
        T₃.L.map (HahnSeries.ofPowerSeries ℤ LambdaField) := by
    rw [← d34]; exact dag_dag_gram hw _
  have d34' : dag (reflect p w hw) (gramU p w)
      (S₃.L.map (HahnSeries.ofPowerSeries ℤ LambdaField)) =
        S₄.L.map (HahnSeries.ofPowerSeries ℤ LambdaField) ∧
      dag (reflect p w hw) (gramU p w)
        (S₄.L.map (HahnSeries.ofPowerSeries ℤ LambdaField)) =
          S₃.L.map (HahnSeries.ofPowerSeries ℤ LambdaField) := by
    rcases hor with ⟨e3, e4⟩ | ⟨e3, e4⟩
    · rw [e3, e4]; exact ⟨d34, d43⟩
    · rw [e3, e4]; exact ⟨d43, d34⟩
  have hH : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by simp [constantCoeff_jtSeries]
  have hW : constantCoeff (jtSeries * (S₁.û * S₂.û)) ≠ 0 := by
    rw [map_mul, map_mul]
    exact mul_ne_zero hH (mul_ne_zero (S₁.û_const_ne hp) (S₂.û_const_ne hp))
  have hW₃ : constantCoeff (jtSeries * (S₃.û * S₄.û)) ≠ 0 := by
    rw [map_mul, map_mul]
    exact mul_ne_zero hH (mul_ne_zero (S₃.û_const_ne hp) (S₄.û_const_ne hp))
  have a12 := adjoint_cycProj (HahnSeries.ofPowerSeries ℤ LambdaField) laurent_X_ne_zero hw hH
    (S₁.û_const_ne hp) (S₂.û_const_ne hp) d12
  have a34 := adjoint_cycProj (HahnSeries.ofPowerSeries ℤ LambdaField) laurent_X_ne_zero hw hH
    (S₃.û_const_ne hp) (S₄.û_const_ne hp) d34'.1
  have a43 := adjoint_cycProj (HahnSeries.ofPowerSeries ℤ LambdaField) laurent_X_ne_zero hw hH
    (S₄.û_const_ne hp) (S₃.û_const_ne hp) d34'.2
  rw [show jtSeries * (S₄.û * S₃.û) = jtSeries * (S₃.û * S₄.û) by ring] at a43
  have hPS := horizonPeriodSum_of_geometry hThm hGeo p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx
  have hd : HorizonData w hw S₁ S₂ S₃ S₄ :=
    ⟨(hGeo p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx).1,
      (hGeo p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx).2.1,
      (hGeo p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx).2.2.1,
      (hGeo p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx).2.2.2,
      (turnHead_of_ctx hThm ctx hw).1, (turnHead_of_ctx hThm ctx hw).2,
      (chi_equal_of_ctx ctx).1, (chi_equal_of_ctx ctx).2.1, (chi_equal_of_ctx ctx).2.2⟩
  have hprod := cyc_products_head ctx hw hd
  have ha₁ := S₁.a_ne hp
  have ha₂ := S₂.a_ne hp
  have ha₃ := S₃.a_ne hp
  have ha₄ := S₄.a_ne hp
  have hagree : ∀ n, n ≤ 2 * p + w →
      coeff n (jtSeries * (S₃.û * S₄.û)) =
        (S₁.a * S₂.a / (S₃.a * S₄.a)) * coeff n (jtSeries * (S₁.û * S₂.û)) := by
    intro n hn
    have h1 := hprod n (by omega)
    have e1 : jtSeries * ((C S₁.a * S₁.û) * (C S₂.a * S₂.û)) =
        C (S₁.a * S₂.a) * (jtSeries * (S₁.û * S₂.û)) := by rw [map_mul]; ring
    have e2 : jtSeries * ((C S₃.a * S₃.û) * (C S₄.a * S₄.û)) =
        C (S₃.a * S₄.a) * (jtSeries * (S₃.û * S₄.û)) := by rw [map_mul]; ring
    rw [e1, e2, coeff_C_mul, coeff_C_mul] at h1
    field_simp
    linear_combination (-1 : LambdaField) * h1
  have hE := E_const_of_agree hW hagree
  constructor
  · exact levelSkew_of_adjoint hp hw hW hW₃ hE (fun k n hn => hPS k n hn) a12 a34
  · refine levelSkew_of_adjoint hp hw hW hW₃ hE (fun k n hn => ?_) a12 a43
    have := hPS k n hn
    rw [show cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û - cycProj S₄.L jtSeries S₄.û -
        cycProj S₃.L jtSeries S₃.û = cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û -
        cycProj S₃.L jtSeries S₃.û - cycProj S₄.L jtSeries S₄.û by abel]
    exact this

/-- **`HorizonTriple` from `thm:pitch` and the last-head geometry.** -/
theorem horizonTriple_of_geometry (hThm : ThmPitch) (hGeo : LastHeadGeometry) : HorizonTriple :=
  horizonTriple_of (horizonPeriodSum_of_geometry hThm hGeo)
    (horizonMotion_of (horizonPeriodSum_of_geometry hThm hGeo)) hGeo
    (levelSkewHorizon_of hThm hGeo)

/-- **`HorizonTriple` from `thm:pitch` alone.** -/
theorem horizonTriple_of_pitch (hThm : ThmPitch) : HorizonTriple :=
  horizonTriple_of_geometry hThm lastHeadGeometry

end SkewRestorationClock.Domino
