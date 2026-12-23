/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/CeilTurn.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.HorizonTurn

/-!
# The turn relation on the private part

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, end of the proof of `lem:period-sum`): "The adjoint of `L` is the padded inverse for
the swapped reflected lists", read on the entries with both indices beyond `w`.

`TurnTail w S S'`: for `w < a, b < p`, the `t = 0` inverse of `S'` has
`L'(a, b) = L(w + p - b, w + p - a)`.  The carries of the reflection `i ↦ w + p - i` of the private
interval cancel.  `turnTail_of_ctx` gives it for the pairs of strips of a lift context, given
`thm:pitch` (as `turnHead_of_ctx` does for the head).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

/-- The private block of the inverse of the turned strip is the reversed transpose of that of the
source strip. -/
def TurnTail (w : ℕ) (S S' : AnyStrip LambdaField p jtSeries) : Prop :=
  ∀ (a b : ℕ) (ha : w < a) (hap : a < p) (hb : w < b) (hbp : b < p),
    constM S'.L ⟨a, hap⟩ ⟨b, hbp⟩ = constM S.L ⟨w + p - b, by omega⟩ ⟨w + p - a, by omega⟩

theorem TurnTail.symm {w : ℕ} {S S' : AnyStrip LambdaField p jtSeries}
    (h : TurnTail w S S') : TurnTail w S' S := by
  intro a b ha hap hb hbp
  have := h (w + p - b) (w + p - a) (by omega) (by omega) (by omega) (by omega)
  have e1 : w + p - (w + p - a) = a := by omega
  have e2 : w + p - (w + p - b) = b := by omega
  simp only [e1, e2] at this
  exact this.symm

theorem turnTail_of_dag {w : ℕ} (hw : w < p) {S S' : AnyStrip LambdaField p jtSeries}
    (h : dag (reflect p w hw)
      (fun i => Units.mk0 ((HahnSeries.ofPowerSeries ℤ LambdaField) X ^ carry w i)
        (pow_ne_zero _ laurent_X_ne_zero))
      (S.L.map (HahnSeries.ofPowerSeries ℤ LambdaField)) =
        S'.L.map (HahnSeries.ofPowerSeries ℤ LambdaField)) : TurnTail w S S' := by
  intro a b ha hap hb hbp
  have h1 := congrFun (congrFun h ⟨a, hap⟩) ⟨b, hbp⟩
  rw [dag_apply] at h1
  have e1 : (reflect p w hw).symm ⟨b, hbp⟩ = ⟨w + p - b, by omega⟩ := by
    apply Fin.ext
    show reflectFun p w ⟨b, hbp⟩ = w + p - b
    simp only [reflectFun]
    rw [if_neg (by omega)]
  have e2 : (reflect p w hw).symm ⟨a, hap⟩ = ⟨w + p - a, by omega⟩ := by
    apply Fin.ext
    show reflectFun p w ⟨a, hap⟩ = w + p - a
    simp only [reflectFun]
    rw [if_neg (by omega)]
  rw [e1, e2] at h1
  have c1 : carry w (w + p - b) = 1 := by simp only [carry]; rw [if_neg (by omega)]
  have c2 : carry w (w + p - a) = 1 := by simp only [carry]; rw [if_neg (by omega)]
  simp only [Matrix.map_apply, Units.val_mk0, Units.val_inv_eq_inv_val, c1, c2, pow_one] at h1
  rw [mul_inv_cancel₀ laurent_X_ne_zero, one_mul] at h1
  have h2 : S'.L ⟨a, hap⟩ ⟨b, hbp⟩ = S.L ⟨w + p - b, by omega⟩ ⟨w + p - a, by omega⟩ :=
    (HahnSeries.ofPowerSeries_injective h1).symm
  show constantCoeff (S'.L ⟨a, hap⟩ ⟨b, hbp⟩) =
    constantCoeff (S.L ⟨w + p - b, by omega⟩ ⟨w + p - a, by omega⟩)
  rw [h2]

/-- **The turn relation on the private part for the strips of a lift context**, given
`thm:pitch`. -/
theorem turnTail_of_ctx (hThm : ThmPitch) {r w q h b x : ℕ} {PF PH : Profile (r + 1)}
    {χ χ' : Chart} {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : LiftContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄) (hw : w < p) :
    TurnTail w S₁ S₂ ∧ TurnTail w S₃ S₄ := by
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
  refine ⟨turnTail_of_dag hw d12, ?_⟩
  rcases hor with ⟨e3, e4⟩ | ⟨e3, e4⟩
  · rw [e3, e4]; exact turnTail_of_dag hw d34
  · rw [e3, e4]; exact (turnTail_of_dag hw d34).symm

end SkewRestorationClock.Domino
