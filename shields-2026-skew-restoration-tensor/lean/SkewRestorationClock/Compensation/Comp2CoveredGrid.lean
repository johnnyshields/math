/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2CoveredGrid.lean (dependency closure of the cell admission)
import SkewRestorationClock.Grid.Calibration

/-!
# `lem:free-action`: grid support through `S` in a read where `J_t` is covered

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, second sentence): "If \(J_t\) is covered, \Cref{lem:extension,lem:calibration}
give grid support through \(S\) in that reading."

`gridded_through_of_covered`: a ratio `R` that is gridded through `t p` (`lem:calibration`,
`GriddedBelow p (t p + 1) R`) and extends through the large intervals of its read
(`ExtendsThrough`, `lem:extension`) is gridded through `S = t p + w` whenever the head
`J_t = [t p, t p + w]` lies in a large interval `[a p, (a + l) p + w]`, that is `a ≤ t ≤ a + l`.
`gridded_through_of_covered_exists` is the same with the covering interval given by existence.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewRestorationClock.Grid PowerSeries

theorem gridded_through_of_covered {K : Type*} [Field K] {p w t a l : ℕ}
    {large : ℕ → ℕ → Prop} {R : K⟦X⟧} (hext : ExtendsThrough p w large R) (hl : large a l)
    (ha0 : 0 < a) (hat : a ≤ t) (hta : t ≤ a + l) (hg : GriddedBelow p (t * p + 1) R) :
    GriddedBelow p (t * p + w + 1) R := by
  have h1 : GriddedBelow p (a * p) R :=
    hg.mono (by nlinarith [Nat.mul_le_mul_right p hat])
  have h2 := hext a l hl ha0 h1
  exact h2.mono (by nlinarith [Nat.mul_le_mul_right p hta])

theorem gridded_through_of_covered_exists {K : Type*} [Field K] {p w t : ℕ}
    {large : ℕ → ℕ → Prop} {R : K⟦X⟧} (hext : ExtendsThrough p w large R)
    (hpos : ∀ a l, large a l → 0 < a)
    (hcov : ∃ a l, large a l ∧ a ≤ t ∧ t ≤ a + l) (hg : GriddedBelow p (t * p + 1) R) :
    GriddedBelow p (t * p + w + 1) R := by
  obtain ⟨a, l, hl, hat, hta⟩ := hcov
  exact gridded_through_of_covered hext hl (hpos a l hl) hat hta hg

end SkewRestorationClock.Compensation
