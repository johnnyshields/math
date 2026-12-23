/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionStripEndReg.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.FreeActionStripReg
import SkewRestorationClock.Grid.FreeActionStripEnd

/-!
# `hreg` of the strip chain for a `StripEnd`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, "regular there since the strip has only low proper blocks", `lem:strip`).

`StripEnd.stripGammaReg`: for a `StripEnd` over a prime `f = c h_S + r` with `p ≤ S`, every
coefficient of `Γ_{ω ∘ R}` of the end is regular at `f` (`stripGammaReg_strip`), so the `hreg` input
of `actionR0_of_chart_free_head_se` is a theorem for every end of the chain.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows

variable {p a : ℕ} {fpr : Lambda}

theorem StripEnd.stripGammaReg {S : ℕ+} {c r : Lambda} (hf : Prime fpr)
    (hfe : fpr = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars) (hr : S ∉ r.vars)
    (E : StripEnd fpr p a) (hpS : p ≤ (S : ℕ)) {l m : ℕ} :
    StripGammaReg fpr E.ω E.R p l a m :=
  stripGammaReg_strip hf hfe hc hcS hr E.hω E.hp E.hf2 E.hR E.hspR E.hRrow hpS

end SkewRestorationClock.Grid
