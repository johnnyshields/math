/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleCovered
import SkewRestorationBash.Exit.CellsSourceStarts

/-!
# The square cuts a placed high child gives the windows next to it

An interior component `Y` of the mate is a placed positive block of its proper beta diagram: the
cut before its start `c = a p` and the cut after its end, at `c + span Y + 1`, are genuine square
cuts of the mate.  In the grid coordinates of a high child (`span Y = t p + w`) the first is the
right cut of the window at grid `a - 1`, and the second the left cut of the window at grid `a + t`.
So the window next to a child on either side has that cut from the child itself.  The windows of
a gap that are bounded by neither child have no cut source here; they are the cuts that the
nonpacked exit must obtain.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewRibbonPeriod (interior)

/-- The two square cuts of a high child at its two ends. -/
theorem child_square_cuts {H : Diagram} (hH : IsConnectedSkew H) {Y : Diagram}
    (hY : Y ∈ edgeComponents (interior H)) :
    HasPhysicalSquareCutBefore H (minContent Y - minContent H).toNat ∧
      HasPhysicalSquareCutBefore H ((minContent Y - minContent H).toNat + span Y + 1) := by
  obtain ⟨m, E, -, -, ht, hc1, hc2, -⟩ := cells_component_placed hH hY
  exact ⟨hc1, hc2⟩

/-- The window at grid `j` of the mate is bounded by the square cuts at `j p + w + 1` and
`(j + 1) p`. -/
def WindowCuts (H : Diagram) (p w j : ℕ) : Prop :=
  HasPhysicalSquareCutBefore H (j * p + w + 1) ∧ HasPhysicalSquareCutBefore H ((j + 1) * p)

/-- The left cut of the window at the end grid of a child. -/
theorem window_left_cut_of_child_end {H : Diagram} (hH : IsConnectedSkew H) {p w j : ℕ}
    (hj : ∃ Y ∈ edgeComponents (interior H), ∃ a t : ℕ,
      (minContent Y - minContent H).toNat = a * p ∧ span Y = t * p + w ∧ j = a + t) :
    HasPhysicalSquareCutBefore H (j * p + w + 1) := by
  obtain ⟨Y, hY, a, t, e, hs, rfl⟩ := hj
  have := (child_square_cuts hH hY).2
  rw [e, hs] at this
  have h : (a + t) * p + w + 1 = a * p + (t * p + w) + 1 := by ring
  rw [h]; exact this

/-- The right cut of the window just before the start grid of a child. -/
theorem window_right_cut_of_child_start {H : Diagram} (hH : IsConnectedSkew H) {p w j : ℕ}
    (hj : ∃ Y ∈ edgeComponents (interior H), ∃ a : ℕ,
      (minContent Y - minContent H).toNat = a * p ∧ j + 1 = a) :
    HasPhysicalSquareCutBefore H ((j + 1) * p) := by
  obtain ⟨Y, hY, a, e, rfl⟩ := hj
  have := (child_square_cuts hH hY).1
  rw [e] at this
  exact this

/-- **Window next to a child on both sides.**  A window at grid `j` whose left grid is the end of
one child and whose right grid is the start of another (the gap of one grid, as in a packed
source) has both its cuts from the children. -/
theorem window_cuts_of_adjacent_children {H : Diagram} (hH : IsConnectedSkew H) {p w j : ℕ}
    (hl : ∃ Y ∈ edgeComponents (interior H), ∃ a t : ℕ,
      (minContent Y - minContent H).toNat = a * p ∧ span Y = t * p + w ∧ j = a + t)
    (hr : ∃ Y ∈ edgeComponents (interior H), ∃ a : ℕ,
      (minContent Y - minContent H).toNat = a * p ∧ j + 1 = a) :
    WindowCuts H p w j :=
  ⟨window_left_cut_of_child_end hH hl, window_right_cut_of_child_start (w := w) hH hr⟩

end SkewRestorationBash
