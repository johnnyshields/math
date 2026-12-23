/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/HorizonTurn.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.HorizonCyclic
import SkewRestorationClock.Domino.TurnRelation
import SkewRestorationClock.Domino.SmallerSlots

/-!
# The turn relation of the strips of a lift context

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, end of the proof of `lem:period-sum`): "The adjoint of `L` is the padded inverse for
the swapped reflected lists".

`turnHead_of_dag`: if the adjoint of the cyclic inverse of `S` over `K((t))` is that of `S'`, the
head blocks satisfy `L'(a, b) = L(w - b, w - a)` for `a, b ≤ w` (`TurnHead`).
`turnHead_of_ctx`: given `thm:pitch`, this holds for the pairs of strips of a lift context.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

theorem turnHead_of_dag {w : ℕ} (hw : w < p) {S S' : AnyStrip LambdaField p jtSeries}
    (h : dag (reflect p w hw)
      (fun i => Units.mk0 ((HahnSeries.ofPowerSeries ℤ LambdaField) X ^ carry w i)
        (pow_ne_zero _ laurent_X_ne_zero))
      (S.L.map (HahnSeries.ofPowerSeries ℤ LambdaField)) =
        S'.L.map (HahnSeries.ofPowerSeries ℤ LambdaField)) : TurnHead w hw S S' := by
  intro a b ha hb
  have h1 := congrFun (congrFun h ⟨a, by omega⟩) ⟨b, by omega⟩
  rw [dag_apply] at h1
  have e1 : (reflect p w hw).symm ⟨b, by omega⟩ = ⟨w - b, by omega⟩ := by
    apply Fin.ext
    show reflectFun p w ⟨b, by omega⟩ = w - b
    simp [reflectFun, hb]
  have e2 : (reflect p w hw).symm ⟨a, by omega⟩ = ⟨w - a, by omega⟩ := by
    apply Fin.ext
    show reflectFun p w ⟨a, by omega⟩ = w - a
    simp [reflectFun, ha]
  rw [e1, e2] at h1
  have c1 : carry w (w - b) = 0 := by simp [carry]
  have c2 : carry w (w - a) = 0 := by simp [carry]
  simp only [Matrix.map_apply, Units.val_mk0, Units.val_inv_eq_inv_val, c1, c2, pow_zero,
    inv_one, one_mul] at h1
  have h2 : S'.L ⟨a, by omega⟩ ⟨b, by omega⟩ = S.L ⟨w - b, by omega⟩ ⟨w - a, by omega⟩ :=
    (HahnSeries.ofPowerSeries_injective h1).symm
  show constantCoeff (S'.L ⟨a, by omega⟩ ⟨b, by omega⟩) =
    constantCoeff (S.L ⟨w - b, by omega⟩ ⟨w - a, by omega⟩)
  rw [h2]

/-- **The turn relation for the strips of a lift context**, given `thm:pitch`. -/
theorem turnHead_of_ctx (hThm : ThmPitch) {r w q h b x : ℕ} {PF PH : Profile (r + 1)}
    {χ χ' : Chart} {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : LiftContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄) (hw : w < p) :
    TurnHead w hw S₁ S₂ ∧ TurnHead w hw S₃ S₄ := by
  obtain ⟨hχ, hχ', hs⟩ := ctx.base.pair
  have hp2 : 2 ≤ p := ctx.setting.hp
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
  have d12 := turnedStrip_L_eq_dag hFc hp2 hw hNF hVF hL1 hL2
    (HahnSeries.ofPowerSeries ℤ LambdaField) laurent_X_ne_zero
  have d34 := turnedStrip_L_eq_dag hHc hp2 hw hNH hVH hL3 hL4
    (HahnSeries.ofPowerSeries ℤ LambdaField) laurent_X_ne_zero
  refine ⟨turnHead_of_dag hw d12, ?_⟩
  rcases hor with ⟨e3, e4⟩ | ⟨e3, e4⟩
  · rw [e3, e4]; exact turnHead_of_dag hw d34
  · rw [e3, e4]; exact (turnHead_of_dag hw d34).symm

end SkewRestorationClock.Domino
