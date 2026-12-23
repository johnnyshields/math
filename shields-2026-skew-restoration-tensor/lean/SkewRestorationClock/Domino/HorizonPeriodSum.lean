/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/HorizonPeriodSum.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.LiftHorizon
import SkewRestorationClock.Domino.LiftHorizonSum
import SkewRestorationClock.Domino.StripMixed

/-!
# `lem:lift-horizon`: the paired projection identity and its derivative over a lift context

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`sec:lifts`, `lem:lift-horizon`).

* `horizonPeriodSum_lt`, `horizonMotion_lt`: unconditionally, the identity and the motion sum
  (the mixed derivative) through degree `2p - 1`.

The statements `HorizonPeriodSum` and `HorizonMotion` through degree `2p + w` (`SmallerChain`) are
not proved here.  The finite signals of the strips do not agree with `a` times the cyclic signals
through degree `2p + w`: at degree `m = 2p + w` the finite side has `coeff m (𝓗 U) = χ_B`, the
cyclic side `0` when `w` is a prohibited output.  Degrees `2p..2p + w` need the comparison of the
cyclic products at the root of `χ` and of their logarithmic derivatives in `h_m`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

/-- **The paired projection identity through degree `2p - 1`**, in the oriented form of a lift
context. -/
theorem horizonPeriodSum_lt {p r w q h b x : ℕ} {PF PH : Profile (r + 1)} {χ χ' : Chart}
    {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : LiftContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄) (k n : ℕ) (hn : n < 2 * p) :
    coeff n (cycApply (cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û -
      cycProj S₃.L jtSeries S₃.û - cycProj S₄.L jtSeries S₄.û) (X ^ k)) = 0 := by
  have hp : 0 < p := by have := ctx.setting.hp; omega
  have hS : SignalsThrough (2 * p) S₁ S₂ S₃ S₄ := fun S _ m hm => S.U_eq hp m hm
  have key := period_sum_inputs_to hp (N := 2 * p) le_rfl (by omega) S₁ S₂ S₃ S₄ hS
    (fun n hn => horizonProducts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ctx n (by have := ctx.spanF; omega)) k
    (n := n) hn
  rw [cycApply_sub, cycApply_sub, cycApply_add]
  rw [← key]
  congr 1
  ring

/-- **The motion sum through degree `2p - 1`**, in the oriented form of a lift context. -/
theorem horizonMotion_lt {p r w q h b x : ℕ} {PF PH : Profile (r + 1)} {χ χ' : Chart}
    {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : LiftContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄) (f y : LambdaField⟦X⟧) (n : ℕ)
    (hn : n < 2 * p) :
    coeff n (cycApply (motSum (cycProj S₁.L jtSeries S₁.û) (cycProj S₂.L jtSeries S₂.û)
      (cycProj S₃.L jtSeries S₃.û) (cycProj S₄.L jtSeries S₄.û) f) y) = 0 := by
  have hp : 0 < p := by have := ctx.setting.hp; omega
  obtain ⟨T₃, T₄, hcan, hor⟩ := ctx.strips
  obtain ⟨hm, -⟩ := hW_of_schur_eq PF PH ctx.base.hS
  obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := hcan.1
  have hU : ∃ hm : Prof.span PH = Prof.span PF,
      S₁.U = unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries ∧
      S₂.U = unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries ∧
      T₃.U = unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries ∧
      T₄.U = unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries :=
    ⟨hm, by rw [← h1], by rw [← h2], by rw [h3]; exact (unitU_cast hm jtSeries _).symm,
      by rw [h4]; exact (unitU_antiT_cast hm jtSeries _).symm⟩
  have hspan : 2 * p ≤ Prof.span PF + 1 := by have := ctx.spanF; omega
  have key := strip_motSum_dvd2 PF PH ctx.base.hS hp hspan S₁ S₂ T₃ T₄ hU f
  have hd := coeff_cycApply_of_dvd2 hp key y hn
  rcases hor with ⟨e3, e4⟩ | ⟨e3, e4⟩
  · rw [e3, e4]; exact hd
  · rw [e3, e4]
    have : motSum (cycProj S₁.L jtSeries S₁.û) (cycProj S₂.L jtSeries S₂.û)
        (cycProj T₄.L jtSeries T₄.û) (cycProj T₃.L jtSeries T₃.û) f =
      motSum (cycProj S₁.L jtSeries S₁.û) (cycProj S₂.L jtSeries S₂.û)
        (cycProj T₃.L jtSeries T₃.û) (cycProj T₄.L jtSeries T₄.û) f := by
      unfold motSum; rw [add_comm (motMat (cycProj T₄.L jtSeries T₄.û) f)]
    rw [this]; exact hd

end SkewRestorationClock.Domino
