/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/FiberFinal.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Statements.FiberNew
import SkewRestorationClock.Domino.FiberBase
import SkewRestorationClock.Domino.MixedPitchChain
import SkewRestorationClock.Statements.FixedMark
import SkewRestorationClock.Statements.Probes
import SkewRestorationClock.Probes.Assembly

/-!
# `thm:fiber`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, proof of `thm:fiber`): "Fix a connected `H` with `s_H = s_F`.  By `thm:pitch` it has
a proper legal pitch-`p` chart.  Take any such chart.  Induct on occupied area at this fixed pitch
for agreement of the two actual inners up to translation and a whole turn. ...  For two domino
outers use `prop:domino-minimum` and `lem:register`.  On the original two charts, `lem:fixed-mark`
now gives the prescribed marked inner ... Both factors have span at least two. ... Conversely the
whole fiber has the same function by composition and reversal."

* `thmFiberNew_of_minimum`: `ThmFiberNew` from `ThmPitch` and `PropDominoMinimum`.  The area
  induction is `settled_of_probes` (with `lemProbes`), the domino base is `innerSettled_of_minimum`,
  the fiber membership is `lemFixedMark`, the converse inclusion is forward composition
  (`markedFiber_subset_connectedClass`), and the areas are `outer_card_lt_of_chartOf`,
  `inner_card_lt_of_chartOf`.
* `thmFiberNew_of_pitch_inputs`: with `PropDominoMinimum` from `propDominoMinimum_of_pitch_inputs`;
  the inputs left are `ThmPitch`, `LemRedSupply`, `LemJointTransfer` and `LemPrivateStep`.
* `thmFiberNew_of_period_inputs`: the inputs left are `ThmPitch`, `LemRedSupply`,
  `LemJointTransfer` and `LemPrivatePeriod`.

Sorry-free.
-/

namespace SkewRestorationClock

open SkewGluing

/-- **`thm:fiber` from `thm:pitch` and `prop:domino-minimum`.** -/
theorem thmFiberNew_of_minimum (hThm : ThmPitch) (hMin : Domino.PropDominoMinimum) :
    ThmFiberNew := by
  intro F χ p hχp hχ
  have hch : χ.IsChartOf F := hχ.2.1
  have hmin : χ.IsSourceMinimal χ.parent := by
    obtain ⟨a, ha⟩ := hch
    have hχ2 := hχ
    rw [ha] at hχ2
    exact (Chart.isSourceMinimal_translate_iff _ _ _).mp hχ2
  -- the inner of every proper legal pitch-`p` chart of a mate (area induction at fixed pitch)
  have hB : ∀ H : Diagram, cellSchur H = cellSchur F →
      ∀ χ' : Chart, IsProperLegalOfPitch χ' p → χ'.IsChartOf H →
        ∃ t : ℤ × ℤ, χ'.ω.E = translate t χ.ω.E ∨ χ'.ω.E = translate t (rotate χ.ω.E) := by
    intro H hHs χ' hχ' hcH
    have hpair : ChartedPair p χ χ' := by
      obtain ⟨a, ha⟩ := hch
      obtain ⟨b, hb⟩ := hcH
      refine ⟨hχp, hχ', ?_⟩
      rw [hb, ha, cellSchur_translate, cellSchur_translate] at hHs
      exact hHs
    exact settled_of_probes lemProbes
      (fun q ψ ψ' hq hm hd hd' => Domino.innerSettled_of_minimum hMin hq hm hd hd')
      p χ χ' hpair hmin
  refine ⟨?_, fun H _ hHs χ' hχ' hcH => hB H hHs χ' hχ' hcH, ?_⟩
  · ext H
    constructor
    · rintro ⟨hHc, hHs⟩
      obtain ⟨-, χ', hχ', hcH, -⟩ := hThm F χ p hχp hch H hHc hHs
      exact lemFixedMark χ χ' p F H hχp hχ' hch hcH hHs (hB H hHs χ' hχ' hcH)
    · intro hH
      have hcl : connectedClass (cellSchur χ.parent) H :=
        markedFiber_subset_connectedClass hχ.1 hH
      obtain ⟨t, ht⟩ := hch
      refine ⟨hcl.1, ?_⟩
      rw [hcl.2, ht, cellSchur_translate]
  · obtain ⟨-, hDc, hEc, -⟩ := hχ.1
    exact ⟨hDc, hχ.1.outer_card_lt_of_chartOf hch, hEc, hχ.1.inner_card_lt_of_chartOf hch⟩

/-- **`thm:fiber` from `thm:pitch` and the three inputs of `prop:domino-minimum`.** -/
theorem thmFiberNew_of_pitch_inputs (hThm : ThmPitch) (hRS : Domino.LemRedSupply)
    (hJT : Domino.LemJointTransfer) (hStep : Domino.LemPrivateStep) : ThmFiberNew :=
  thmFiberNew_of_minimum hThm (Domino.propDominoMinimum_of_pitch_inputs hThm hRS hJT hStep)

/-- **`thm:fiber` from `thm:pitch` and the named inputs of the appendices.**  The inputs are
`ThmPitch`, `LemRedSupply` (`lem:red-supply`), `LemJointTransfer` (`lem:joint-transfer`) and
`LemPrivatePeriod` (`prop:private-period` for the four individual lists); `lem:order-two`
(`lemOrderTwoMixed_of_pitch`) and `lem:smaller` (`lemSmallerG`) are proved. -/
theorem thmFiberNew_of_period_inputs (hThm : ThmPitch) (hRS : Domino.LemRedSupply)
    (hJT : Domino.LemJointTransfer) (hPP : Domino.LemPrivatePeriod) : ThmFiberNew :=
  thmFiberNew_of_minimum hThm
    (Domino.propDominoMinimum_of_period hThm (Domino.lemOrderTwoMixed_of_pitch hThm) hRS hJT
      Domino.lemSmallerG hPP)

end SkewRestorationClock
