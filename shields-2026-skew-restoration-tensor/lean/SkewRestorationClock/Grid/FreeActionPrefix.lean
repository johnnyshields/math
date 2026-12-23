/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionPrefix.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.BorderForward
import SkewRestorationClock.Grid.LocalInverse
import SkewRestorationClock.Grid.PairLayout20
import SkewRestorationClock.Cell.CopyGlue
import SkewRestorationClock.Grid.StripEndsGeneral

/-!
# Regularity at the prime of the input of a board before the first occurrence

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, proof): "For a parent end the ordinary identity specializes on the regular prefix
before the first selected occurrence; no later denominator is needed."

`locSeries_prefix`: for a profile `P` with occurrences of a prime `f` of span `s > 0`, the input
`U_P` of the proper padded inverse of `P` has coefficients regular at `f` through degree `a_1 - 1`,
`a_1` the opening of the first occurrence.  The board `Z_1` of the first border has `U_{Z_1} = U_P`
below `a_1` (`forward_border_agree_profile`), and its sorted minor is the inner minor `0`, prime to
`f` (`border_minor_first_ne`), so its inverse has entries regular at `f`
(`entries_floc_of_padded`).  `locSeries_prefix_le`: the same through any degree `d < a_1`.
The coefficients through degree `a p + w` of the signals of the mate and of a source end are thus
regular whenever `a p + w < a_1` (`head_bounds`), including `a p + w = S`; no letter bound is used.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Strip PowerSeries

/-- **The input of a board is regular at the prime before the first occurrence.** -/
theorem locSeries_prefix {n : ℕ} {P : Profile n} {f : Lambda} {s : ℕ} (hf : Prime f)
    (O : ProfileOcc P f s) (hs : 0 < s) :
    LocSeries f (O.a 1 - 1) (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) := by
  obtain ⟨LZ, CZ, IZ, hZ, hC, hI, hag⟩ := forward_border_agree_profile O hs
  have hne := Cell.border_minor_first_ne O.mate O.flags.a_zero hC hI
  have hU := locSeries_unitU_of_entries hf (entries_floc_of_padded hf hZ hne)
  have hpos : 1 ≤ O.a 1 := isPosComp_start_pos P (O.flags.comp 0 O.r_pos)
  have he : O.mate.e 0 = O.a 1 + s := O.e_eq 0 O.r_pos
  intro d hd
  have hlt : d < O.a 1 := by omega
  rw [hag d hlt]
  exact hU d (by omega)

/-- **The same through any degree below the first opening.** -/
theorem locSeries_prefix_le {n : ℕ} {P : Profile n} {f : Lambda} {s : ℕ} (hf : Prime f)
    (O : ProfileOcc P f s) (hs : 0 < s) {d : ℕ} (hd : d < O.a 1) :
    LocSeries f d (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) :=
  fun k hk => locSeries_prefix hf O hs k (by omega)

/-- **The signal of a source end that is the whole chart is regular before the first occurrence.**
`Q` is the source profile, `Q.cells` a translate of `ω ∘ A`, so that `U_Q` is the signal `diagU (ω ∘ A)`. -/
theorem locSeries_diagU_prefix {n : ℕ} {Q : Profile n} {f : Lambda} {s : ℕ} (hf : Prime f)
    (O : ProfileOcc Q f s) (hs : 0 < s) {ω : MarkedInner} {A : Diagram} {v : ℤ × ℤ}
    (hcells : Q.cells = translate v (ω.compose A)) {d : ℕ} (hd : d < O.a 1) :
    LocSeries f d (diagU (ω.compose A)) := by
  rw [← forwardEnd_eq hcells]
  exact locSeries_prefix_le hf O hs hd

end SkewRestorationClock.Grid
