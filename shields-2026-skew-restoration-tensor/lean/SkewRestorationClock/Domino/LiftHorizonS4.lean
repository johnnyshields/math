/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/LiftHorizonS4.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.LiftHorizonS3
import SkewRestorationClock.Domino.LevelSymm

/-!
# `lem:lift-horizon` over `ShiftContext`, proved from `thm:pitch`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`sec:lifts`, `lem:lift-horizon`): the statement `LiftHorizonS` holds in every `ShiftContext`.

* `levelSymmHorizon_of`: the midpoint `C + C'` satisfies the reflection with positive sign.
* `liftHorizonS_of_pitch`: `ThmPitch → LiftHorizonS`.
* `horizonTriple_ofS_wide`, `levelSkewHorizon_ofS_wide`: the narrower `HorizonTriple`,
  `LevelSkewHorizon` over `SubgroupContext` and `ShiftContext` follow (no `eq:generate`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

theorem levelSymmHorizon_of (hThm : ThmPitch) :
    ∀ (p r w q h b : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
      (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
      ShiftContext p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ →
        LevelSymmTo ((p : ℤ) + w + 1) p w (indOp S₁ S₁ S₂ + indOp S₂ S₁ S₂) := by
  intro p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx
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
  have d21 : dag (reflect p w hw) (gramU p w)
      (S₂.L.map (HahnSeries.ofPowerSeries ℤ LambdaField)) =
        S₁.L.map (HahnSeries.ofPowerSeries ℤ LambdaField) := by
    rw [← d12]; exact dag_dag_gram hw _
  have hH : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by simp [constantCoeff_jtSeries]
  have hW : constantCoeff (jtSeries * (S₁.û * S₂.û)) ≠ 0 := by
    rw [map_mul, map_mul]
    exact mul_ne_zero hH (mul_ne_zero (S₁.û_const_ne hp) (S₂.û_const_ne hp))
  have a12 := adjoint_cycProj (HahnSeries.ofPowerSeries ℤ LambdaField) laurent_X_ne_zero hw hH
    (S₁.û_const_ne hp) (S₂.û_const_ne hp) d12
  have a21 := adjoint_cycProj (HahnSeries.ofPowerSeries ℤ LambdaField) laurent_X_ne_zero hw hH
    (S₂.û_const_ne hp) (S₁.û_const_ne hp) d21
  rw [show jtSeries * (S₂.û * S₁.û) = jtSeries * (S₁.û * S₂.û) by ring] at a21
  unfold indOp normW
  exact levelSymm_of_adjoint hp hw hW a12 a21 _

/-- **`lem:lift-horizon` over `ShiftContext`, from `thm:pitch`.** -/
theorem liftHorizonS_of_pitch (hThm : ThmPitch) : LiftHorizonS := by
  intro p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx
  obtain ⟨b1, b2, b3, b4⟩ := liftHorizonS_basic hThm p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx
  obtain ⟨hZ, hB⟩ := levelSkewHorizon_ofW hThm lastHeadGeometryS p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄
    ctx
  exact ⟨b1, b2, b3, b4, hZ, hB, levelSymmHorizon_of hThm p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx,
    fun τ i j l hijl hτb hτh hlow =>
      horizonTriple_of_pitchW hThm p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx τ i j l hijl hτb hτh hlow⟩

/-- **`eq:triple` over `SubgroupContext`**, in the `Z_v`, `(B₀)_u` form with `sLevel`. -/
theorem SubgroupContext.triple (hThm : ThmPitch) {p r w q h b x : ℕ} {PF PH : Profile (r + 1)}
    {χ χ' : Chart} {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : SubgroupContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄)
    (τ : ℤ) (i j l : ℕ) (hijl : (i : ℤ) + j + l ≡ (w : ℤ) - τ [ZMOD p])
    (hτb : τ + b ≤ (p : ℤ) + w + 1) (hτh : τ + h ≤ (p : ℤ) + w + 1)
    (hlow : (i : ℤ) ≤ p + w + 1 - τ ∨ (j : ℤ) ≤ p + w + 1 - τ ∨ (l : ℤ) ≤ p + w + 1 - τ) :
    ∑ v ∈ Finset.Icc (-(h : ℤ)) (τ + b),
      ysym (sLevel (redMat S₁ S₂ S₃) v) (sLevel (blueMat S₁ S₂ S₄) (τ - v)) i j l = 0 :=
  horizonTriple_of_pitchW hThm p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx.toShift τ i j l hijl hτb hτh
    hlow

/-- **`eq:level-skew` over `SubgroupContext`** through signed degree `p + w + 1`. -/
theorem SubgroupContext.levelSkew (hThm : ThmPitch) {p r w q h b x : ℕ} {PF PH : Profile (r + 1)}
    {χ χ' : Chart} {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : SubgroupContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄) :
    LevelSkewTo ((p : ℤ) + w + 1) p w (redMat S₁ S₂ S₃) ∧
      LevelSkewTo ((p : ℤ) + w + 1) p w (blueMat S₁ S₂ S₄) :=
  levelSkewHorizon_ofW hThm lastHeadGeometryS p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx.toShift

end SkewRestorationClock.Domino
