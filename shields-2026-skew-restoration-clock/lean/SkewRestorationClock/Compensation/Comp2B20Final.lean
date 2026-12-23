/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2B20Inputs

/-!
# The initial inclusions at the first internal head of the `N = 20b` pair, unconditionally

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:unique-end`).

`b20_incl_final` is `b20_incl_unique` with its eight arguments supplied: the first-row vanishing of
the four heads (`b20_hrP`, `b20_hrM`, `b20_hrS`, `b20_hrT`), the start indicators (`b20_start_eq`)
and the three entries of the projection blocks (`b20_hrd`, `b20_hD0`, `b20_hD1`).  The only
hypotheses left are the data of the board `b20LH hm` (a padded inverse with an order-paired weak
selection) and of the source board (an order-paired weak selection).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows Matrix PowerSeries

/-- **The initial inclusions of both readings of the mate `b20Mate` at the first internal window
`s = 3`**, with no further input. -/
theorem b20_incl_final (hm : Prof.span b20Mate = Prof.span b20Partner)
    {CH IH : Finset (Fin (Prof.span b20Partner + 1))}
    (hH : IsPaddedInverse (mulMat (Prof.span b20Partner) jtSeries) (b20LH hm) CH IH)
    {e : CH ≃ IH}
    (he : ∀ c d : CH, ((c : Fin (Prof.span b20Partner + 1)) : ℕ) <
      (d : Fin (Prof.span b20Partner + 1)) →
      ((e c : Fin (Prof.span b20Partner + 1)) : ℕ) < ((e d : Fin (Prof.span b20Partner + 1)) : ℕ))
    (hweak : ∀ c : CH, ((c : Fin (Prof.span b20Partner + 1)) : ℕ) ≤
      ((e c : Fin (Prof.span b20Partner + 1)) : ℕ))
    {eF : b20C ≃ b20I}
    (heF : ∀ c d : b20C, ((c : Fin (Prof.span b20Partner + 1)) : ℕ) <
      (d : Fin (Prof.span b20Partner + 1)) →
      ((eF c : Fin (Prof.span b20Partner + 1)) : ℕ) <
        ((eF d : Fin (Prof.span b20Partner + 1)) : ℕ))
    (hwF : ∀ c : b20C, ((c : Fin (Prof.span b20Partner + 1)) : ℕ) ≤
      ((eF c : Fin (Prof.span b20Partner + 1)) : ℕ)) :
    Incl 2 3 b20_hw0 b20_hws CH IH ∧
      Incl 2 3 b20_hw0 b20_hws (IH.map Fin.revPerm.toEmbedding) (CH.map Fin.revPerm.toEmbedding) :=
  b20_incl_unique hm hH he hweak heF hwF (b20_hrP hm hH he hweak) (b20_hrM hm hH he hweak)
    (b20_hrS heF hwF) (b20_hrT heF hwF)
    (fun E _ _ l => b20_start_eq hm hH he hweak b20_hws b20_hw0 (b20LH_cuts hm).1
      (b20LH_cuts hm).2.1 (isCut_zero (b20LH hm)) (by simpa using (b20LH_cuts hm).1) E.hirr l)
    (b20_hrd hm) (b20_hD0 hm) (b20_hD1 hm)

end SkewRestorationClock.Cell
