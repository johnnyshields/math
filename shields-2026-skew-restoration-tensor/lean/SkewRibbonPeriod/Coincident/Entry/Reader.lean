-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Entry/Reader.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Entry/Reader.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Entry/Reader.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Entry.Tail
import SkewRibbonPeriod.Coincident.Entry.Defs
import SkewRibbonPeriod.Coincident.Arithmetic

/-!
# The coincident reader

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`).

The lemma is the synchronization of the boundary words by the whole clock equation
(`ClockSynchronization`) followed by the fold: the bounds `2 A ≤ L`, `2 B ≤ L` of the two regimes
are `ReaderData.two_A_le`, `ReaderData.two_B_le`, the comparison range satisfies `A - 1 ≤ r`
(`ReaderData.range_ge`), and `coincident_tail` turns the synchronized words into the forbidden
finer chart.

**Differs from the paper's route.**  The residue calculation is isolated as `ClockSynchronization`
and consumed as a named argument; the paper's sign analysis of the three graph sums and the
contact rigidity enter only through it.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

variable {S : Diagram} {χ : Chart} {A B g u m j k L r : ℕ}

theorem ReaderData.two_A_le (h : ReaderData S χ A B g u m j k L r) : 2 * A ≤ L := by
  rw [h.L_eq]; nlinarith [h.outer_two]

theorem ReaderData.two_B_le (h : ReaderData S χ A B g u m j k L r) : 2 * B ≤ L := by
  rcases h.regime with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · rw [h1]; nlinarith [h.A_two]
  · rw [h4]; nlinarith

theorem ReaderData.range_ge (h : ReaderData S χ A B g u m j k L r) : A - 1 ≤ r := by
  have hr := h.range_eq
  rcases h.regime with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · obtain ⟨e, ge⟩ := range_two (A := A) (B := B) h.B_two h.A_two
    rw [hr, h1, e]
    exact ge
  · have := range_one (A := A) (B := B) (m := m) (j := j) (k := k) (L := L) h1 h2 h3 h.L_eq h4
    omega

/-- **`lem:coincident-reader`**, from the synchronization of the words. -/
theorem coincidentReader_of_sync (hS : ClockSynchronization) : CoincidentReaderStatement := by
  intro S χ A B g u m j k L r h hc
  obtain ⟨hsA, hsB⟩ := hS S χ A B g u m j k L r h hc
  have hg : 0 < g := by have := h.width_two; have := h.width_lt; omega
  exact coincident_tail h.minimal h.period h.width (by have := h.width_two; omega) h.width_lt
    h.outer_span h.outer_two h.L_eq h.A_two h.B_two h.coprime h.two_B_le h.perA h.perB hsA hsB

end SkewRibbonPeriod
