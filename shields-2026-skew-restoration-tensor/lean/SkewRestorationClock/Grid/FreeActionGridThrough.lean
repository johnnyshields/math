/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionGridThrough.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2CoveredGrid
import SkewRestorationClock.Grid.ExtensionFull

/-!
# `lem:free-action`, second sentence: both ratios are gridded through `S`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`): "If `J_t` is covered in at least one read, both ratios are gridded through
`S`."

In the covered read the grid support through `S = t p + w` is `lem:extension` across the large
interval that contains `J_t` (`Compensation.gridded_through_of_covered`).  In the other read `J_t`
is free, and `lem:extension` across a free cut head already known to be one of the neutral choices
(the first sentence of `lem:free-action`; `Grid.lem_extension_free_chart_source`) is
`ExtendsThrough` for the family `free` with `free t 0`.  `gridded_through_S_both_reads` combines the
two with the ratios gridded through `t p` (`lem:calibration`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewRestorationClock.Compensation PowerSeries

/-- **Across a free native head the ratio is gridded through `S`.** -/
theorem gridded_through_of_free {K : Type*} [Field K] {p w t : ℕ} {free : ℕ → ℕ → Prop}
    {R : K⟦X⟧} (hext : ExtendsThrough p w free R) (hfr : free t 0) (ht0 : 0 < t)
    (hg : GriddedBelow p (t * p + 1) R) : GriddedBelow p (t * p + w + 1) R := by
  have h := hext t 0 hfr ht0 (hg.mono (by omega))
  simpa using h

/-- **Both ratios are gridded through `S = t p + w` when `J_t` is covered in one read and the
other read is free there and native.**  `Rc`: the ratio of the covered read, `Rf` that of the free
read; `hgc`, `hgf`: both gridded through `t p` (`lem:calibration`). -/
theorem gridded_through_S_both_reads {K : Type*} [Field K] {p w t a l : ℕ}
    {large free : ℕ → ℕ → Prop} {Rc Rf : K⟦X⟧} (hextc : ExtendsThrough p w large Rc)
    (hl : large a l) (ha0 : 0 < a) (hat : a ≤ t) (hta : t ≤ a + l)
    (hextf : ExtendsThrough p w free Rf) (hfr : free t 0) (ht0 : 0 < t)
    (hgc : GriddedBelow p (t * p + 1) Rc) (hgf : GriddedBelow p (t * p + 1) Rf) :
    GriddedBelow p (t * p + w + 1) Rc ∧ GriddedBelow p (t * p + w + 1) Rf :=
  ⟨gridded_through_of_covered hextc hl ha0 hat hta hgc,
    gridded_through_of_free hextf hfr ht0 hgf⟩

end SkewRestorationClock.Grid
