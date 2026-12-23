/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SelInclWidthZero.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Domino.SelInclAssembly

/-!
# The inclusions of `lem:include` at width zero

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`prop:ribbon-outer`, empty overlap).

At width `0` every window is a single position and `Incl 0 a C I` reads: the position `0` is a row
of the proper board only if the position `a` is (`wordX B 0 = 0` and the row sets are the positions
with `wordX = 1`, so the premise is false), and the column half is trivial on a one-element window.
In the turned reading the premise is that the last position is a column, which needs
`wordY B (span B) = 1`, false.  So both inclusions hold for every connected profile, at every head
and every pitch.

* `selInclConcl_of_width_zero`: `SelInclConcl PH w p M' hw0` for `w = 0`.
* `ribbonSelInclWidthZero`: `RibbonSelInclWidthZero`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words

/-- **The two inclusions at width zero hold for every profile.** -/
theorem selInclConcl_of_width_zero {r : ℕ} (PH : Profile (r + 1)) {w : ℕ} (hw : w = 0) (p M' : ℕ)
    (hw0 : 0 + (w + 1) ≤ Prof.span PH + 1) : SelInclConcl PH w p M' hw0 := by
  subst hw
  classical
  have hX0 : ∀ x : Fin (0 + 1),
      x ∈ winSel 0 0 hw0 (Finset.univ.image (Prof.properRow PH)) → False := by
    intro x hx
    have := ((mem_winSel_rows PH hw0 x).mp hx).1
    have hx0 : (x : ℕ) = 0 := by omega
    rw [hx0, add_zero, wordX_zero] at this
    exact absurd this (by norm_num)
  have hY0 : ∀ x : Fin (0 + 1),
      x ∈ winSel 0 0 hw0 ((Finset.univ.image (Prof.properCol PH)).map Fin.revPerm.toEmbedding) →
        False := by
    intro x hx
    have hrw : (Prof.span PH + 1 - (0 + (0 + 1))) + (0 + 1) ≤ Prof.span PH + 1 := by omega
    rw [mem_winSel_rev hw0 hrw] at hx
    have := ((mem_winSel_cols PH hrw (Fin.rev x)).mp hx).1
    have hx0 : (x : ℕ) = 0 := by omega
    have hidx : Prof.span PH + 1 - (0 + (0 + 1)) + ((Fin.rev x : Fin (0 + 1)) : ℕ) =
        SkewGluing.span PH.cells := by
      have hs : SkewGluing.span PH.cells = Prof.span PH := Prof.span_cells (P := PH)
      rw [Fin.val_rev, hx0]
      omega
    rw [hidx, wordY_span PH.isConnectedSkew_cells] at this
    exact absurd this (by norm_num)
  refine ⟨fun j _ _ hws => ⟨?_, ?_⟩, fun j _ _ hws => ⟨?_, ?_⟩⟩
  · intro x hx; exact (hX0 x hx).elim
  · intro x _; exact Finset.mem_insert.mpr (Or.inl (Fin.ext (by omega)))
  · intro x hx; exact (hY0 x hx).elim
  · intro x _; exact Finset.mem_insert.mpr (Or.inl (Fin.ext (by omega)))

/-- **`RibbonSelIncl` at width zero.** -/
theorem ribbonSelInclWidthZero : RibbonSelInclWidthZero := by
  intro F χ p _ _ _ r PF v _ PH _ M' _ hw0 hw
  exact selInclConcl_of_width_zero PH hw p M' hw0

end SkewRestorationClock.Domino
