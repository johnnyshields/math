/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/PrivateWindows.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.WordFlags

/-!
# Private windows repeat outside the two slots

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `lem:private-count`: "The opposite private square has count `m` by
repetition and reflection"): for a diagram whose varying labeled residues modulo `p` are the slots
`portSlots cs s t` (the output of `Words.prop_two_slots`), two windows with starts congruent modulo
`p` whose positions avoid the slot phases carry the same selected rows and columns of the proper
board (`winSel_repeat_slots`).  Hence, with `starts_repeat_of_sel`, their starts of every color agree.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words

variable {n : ℕ}

/-- **Windows avoiding the slot phases repeat.** -/
theorem winSel_repeat_slots (P : Profile n) {cs : AttachCase} {s t p a a' w : ℕ} (hp : 0 < p)
    (hset : diagramVariesSet P.cells p = portSlots cs s t)
    (hw : a + (w + 1) ≤ Prof.span P + 1) (hw' : a' + (w + 1) ≤ Prof.span P + 1)
    (ha : 0 < a) (ha' : 0 < a') (hl : a + w < Prof.span P) (hl' : a' + w < Prof.span P)
    (haa : a % p = a' % p)
    (hX : ∀ x, x ≤ w → (a + x) % p ∉ rowSlots cs s t)
    (hY : ∀ x, x ≤ w → (a + x) % p ∉ colSlots cs s t) :
    winSel a w hw (Finset.univ.image (Prof.properRow P)) =
        winSel a' w hw' (Finset.univ.image (Prof.properRow P)) ∧
      winSel a w hw (Finset.univ.image (Prof.properCol P)) =
        winSel a' w hw' (Finset.univ.image (Prof.properCol P)) := by
  have hsp : span P.cells = Prof.span P := Prof.span_cells
  refine winSel_repeat_private P hw hw' ha ha' hl hl' haa ?_ ?_ (p := p)
  · intro x hx hv
    have hmem : (Label.X, (a + x) % p) ∈ diagramVariesSet P.cells p := by
      unfold diagramVariesSet
      rw [mem_variesSet]
      refine ⟨Nat.mod_lt _ hp, ?_⟩
      rwa [hsp]
    rw [hset, ← mem_rowSlots_iff] at hmem
    exact hX x hx hmem
  · intro x hx hv
    have hmem : (Label.Y, (a + x) % p) ∈ diagramVariesSet P.cells p := by
      unfold diagramVariesSet
      rw [mem_variesSet]
      refine ⟨Nat.mod_lt _ hp, ?_⟩
      rwa [hsp]
    rw [hset, ← mem_colSlots_iff] at hmem
    exact hY x hx hmem

end SkewRestorationClock.Ribbon
