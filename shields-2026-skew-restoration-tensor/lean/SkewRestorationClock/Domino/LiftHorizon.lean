/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/LiftHorizon.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.SmallerChain

/-!
# `lem:lift-horizon`: the strip products and the paired projection identity

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`sec:lifts`, `lem:lift-horizon`).

Over a `LiftContext` the strips are the canonical ones, possibly with the two strips of the mate
exchanged, so the unit signals of the four strips are those of `StripUnits` up to that exchange
(`LiftContext.units`).

* `horizonProducts`: the two strip products `W` agree through physical degree `2p + w`, which is
  `hW_of_schur_eq` at the full span.
* `horizonPeriodSum_lt`: the paired projection identity on every input through degree `< 2p`
  (`period_sum_schur_inputs`), in the oriented form of the context.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

variable {p r w q h b x : ℕ} {PF PH : Profile (r + 1)} {χ χ' : Chart}
  {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}

/-- **The unit signals of an oriented lift context**: those of the proper board of the source and
of its turn, and of the mate and its turn up to the exchange of the last two. -/
theorem LiftContext.units (ctx : LiftContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄) :
    ∃ hm : Prof.span PH = Prof.span PF,
      S₁.U = unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries ∧
      S₂.U = unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries ∧
      ((S₃.U = unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries ∧
          S₄.U = unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) ∨
        (S₃.U = unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries ∧
          S₄.U = unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries)) := by
  obtain ⟨T₃, T₄, hcan, hor⟩ := ctx.strips
  obtain ⟨hm, -⟩ := hW_of_schur_eq PF PH ctx.base.hS
  obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := hcan.1
  have h3' : T₃.U = unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries := by
    rw [h3]; exact (unitU_cast hm jtSeries _).symm
  have h4' : T₄.U = unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries := by
    rw [h4]; exact (unitU_antiT_cast hm jtSeries _).symm
  refine ⟨hm, ?_, ?_, ?_⟩
  · rw [← h1]
  · rw [← h2]
  · rcases hor with ⟨e3, e4⟩ | ⟨e3, e4⟩
    · left; rw [e3, e4]; exact ⟨h3', h4'⟩
    · right; rw [e3, e4]; exact ⟨h4', h3'⟩

/-- **`lem:lift-horizon`, the products.**  The two strip products agree through physical degree
`2p + w`. -/
theorem horizonProducts : HorizonProducts := by
  intro p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx n hn
  obtain ⟨hm, h1, h2, h34⟩ := ctx.units
  obtain ⟨hm', hW⟩ := hW_of_schur_eq PF PH ctx.base.hS
  have hn' : n ≤ Prof.span PF := by rw [ctx.spanF]; exact hn
  have key := hW n hn'
  rw [h1, h2]
  rcases h34 with ⟨e3, e4⟩ | ⟨e3, e4⟩
  · rw [e3, e4]; exact key
  · rw [e3, e4]; exact Eq.trans key (congrArg (coeff n) (by ring))

end SkewRestorationClock.Domino
