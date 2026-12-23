/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/OrderedScalar4.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.OrderedScalar3
import SkewRestorationClock.Domino.OrderedFinal

/-!
# `lem:ordered-step` from `thm:pitch`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:ordered-step`).

* `scalarTermReading_of_pitch`: the leading equation at `h = 0`, `n = 0` (`ScalarTermReading`),
  from `ThmPitch`: `lead_equation_zero` with the regularity of `Z`, its level skew and the
  vanishing below `-h` supplied as in `orderedStep_of_lead`.
* `orderedStep_of_pitch''`: `OrderedStep` from `ThmPitch` alone.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

/-- **`ScalarTermReading` from `thm:pitch`.** -/
theorem scalarTermReading_of_pitch (hThm : ThmPitch) : ScalarTermReading := by
  intro p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx hh0 T hreg hU
  have hset := ctx.setting
  have hp : 0 < p := by have := hset.hp; omega
  have hqp : q ∣ p := hset.hqd
  have hq0 : 0 < q := by have := hset.hq; omega
  obtain ⟨hZreg, hBreg⟩ :=
    signedRegular_of_pitch hThm p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx
  obtain ⟨hsZ, hsB⟩ := levelSkewHorizon_of hThm lastHeadGeometry p r w q h b x PF PH χ χ'
    S₁ S₂ S₃ S₄ ctx
  have hP : ∀ v : ℤ, v < -(h : ℤ) → ∀ c, sLevel (redMat S₁ S₂ S₃) v c = 0 := by
    intro v hv c
    refine sLevel_eq_zero_of_reach hp _ (h := h) (fun a ha ha' => ?_) hv c
    exact levelPoly_eq_zero_of_gt (by rw [← hset.hh]; exact ha) ha'
  have hbq := hset.hbq
  have hqltp : q < p := hset.hqp
  have hq2 : 2 < q := hset.hq
  have hwp : w < p := hset.hw
  have hxact := hset.chosen.1
  obtain ⟨hxq, hxh⟩ := hset.shiftMult x hxact.1 hxact.2.1 hxact.2.2
  have h2q : 2 * q ≤ p := by
    obtain ⟨k, hk⟩ := hqp
    have : 2 ≤ k := by
      by_contra hlt
      push_neg at hlt
      interval_cases k <;> omega
    nlinarith
  have hLb : (b : ℤ) ≤ depthL1 p w q h b x := by
    unfold depthL1
    simp only [le_min_iff]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
  have hLp : depthL1 p w q h b x ≤ (p : ℤ) - 1 := by
    unfold depthL1; exact (min_le_left _ _).trans (min_le_left _ _)
  exact lead_equation_zero hp hqp hq0 S₁ S₂ S₃ S₄ (T := T) (n := 0) (depthL1 p w q h b x)
    hset.hhw hP hZreg hsZ hreg hU hLp (by omega) hh0 rfl (by omega)

/-- **`OrderedStep` from `ThmPitch` alone.** -/
theorem orderedStep_of_pitch'' (hThm : ThmPitch) : OrderedStep :=
  orderedStep_of_pitch' hThm (scalarTermReading_of_pitch hThm)

end SkewRestorationClock.Domino
