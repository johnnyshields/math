/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2FreeSepHnb.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2FreeSepEnds
import SkewRestorationClock.Compensation.Comp2EndDataAll

/-!
# `hnb` of `lem:free-action` for separate source ends

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`): "Thus \eqref{eq:normal-border} holds through degree \(ap+w\)", with the two
source ends of the matched border.

`hnb_of_ends`: for end data `EL`, `ER` with `EL.ω = ω`, `EL.A = D_L`, `ER.ω = ω*`, `ER.A = rot D_R`
and a child `E` of the mate with `E.ω = ω_K*`, `E.A = rot A_K`, the hypothesis `hnb` of
`Strip.free_action_final_strip` (which takes `ER` with only `ER.ω = EL.ω*` and `ER.R = rot EL.R`)
is the congruence of `border_small_ends`.  `D_L` and `D_R` are the outers of the two neighboring
components of the matched border; the closed form of the lemma
(`Strip.free_action_final_strip_closed`) has `D_R = D_L`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Strip SkewRestorationClock.Grid
  PowerSeries

/-- The signals of the end data are the strip signals of the composites. -/
theorem hnb_of_ends {p a : ℕ} {fpr : Lambda} (hf : Prime fpr) {m' : ℕ} {U : LambdaField⟦X⟧}
    {ω ωK : MarkedInner} {DL DR AK : Diagram} (EL ER E : EndData p a)
    (h1 : EL.ω = ω) (h2 : EL.A = DL) (h3 : ER.ω = ω.rotate) (h4 : ER.A = rotate DR)
    (h5 : E.ω = ωK.rotate) (h6 : E.A = rotate AK)
    (h : SmallSeries fpr m'
      (U * diagU (ωK.rotate.compose (rotate AK)) -
        diagU (ω.compose DL) * diagU (ω.rotate.compose (rotate DR)))) :
    SmallSeries fpr m'
      (U * (childOf hf (Sum.inl E : EndData p a ⊕ TermData fpr p a)).U -
        EL.signal * ER.signal) := by
  have e1 : (childOf hf (Sum.inl E : EndData p a ⊕ TermData fpr p a)).U = E.signal := rfl
  rw [e1]
  unfold EndData.signal
  rw [h1, h2, h3, h4, h5, h6]
  exact h

end SkewRestorationClock.Compensation
