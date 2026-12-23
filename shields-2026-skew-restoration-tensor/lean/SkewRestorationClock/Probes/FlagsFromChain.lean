/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/FlagsFromChain.lean (spanning ribbon head inclusions: clock import closure)
import SkewRestorationClock.Probes.CompDriver
import SkewRestorationClock.Probes.PrivateGlue

/-!
# Flags of the free private windows from the chain

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof): "On free private squares undo the common gauges and read both flags."

Reading the flags of a window from the principal block of the projection needs the cuts of the board
at both ends of the window (`Ribbon.winSel_eq_of_upper_blk`: the block of `P` is the block of the
local padded inverse only across cuts).  A free private window has them from the cuts that
`lem:private-return` provides: "every free head has both cuts" (`Grid.FreeHeadCuts`) and the cuts at
the ends of the large intervals (`hint`).  `freeWindow_cuts` derives the two cuts of the private
window `I_i`:

* the left end `i p + w + 1` is the end of the head `i`: a cut if the head `i` is free; if the head `i`
  is covered and the window `I_i` is not, the head `i` is the last head of an interval `[a, a + l]` and
  the end of that interval is a cut;
* the right end `(i + 1) p` is the start of the head `i + 1`: a cut if it is free; if it is covered and
  the window `I_i` is not, it is the first head of an interval.

So no cut of `P` next to a covered head is missing, and no compensated version of the flag lemma is
needed: `flags_of_free_chain` reads the flags of two consecutive free windows from the vanishing
upper triangle of the change of the principal blocks (the conclusion of
`Ribbon.mate_blocks_upper_stationary_C`).
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words PowerSeries

/-- **The two cuts of a free private window.** -/
theorem freeWindow_cuts {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {p w M i : ℕ} (large : ℕ → ℕ → Prop)
    (hfree : ∀ j ≤ M, (¬ ∃ a l, large a l ∧ a ≤ j ∧ j ≤ a + l) →
      IsCut L (j * p) ∧ IsCut L (j * p + (w + 1)))
    (hint : ∀ a l, large a l → IsCut L (a * p) ∧ IsCut L (a * p + (l * p + w + 1)))
    (hi : i + 1 ≤ M) (hwin : ¬ ∃ a l, large a l ∧ a ≤ i ∧ i < a + l) :
    IsCut L (i * p + (w + 1)) ∧ IsCut L ((i + 1) * p) := by
  constructor
  · by_cases h : ∃ a l, large a l ∧ a ≤ i ∧ i ≤ a + l
    · obtain ⟨a, l, hl, h1, h2⟩ := h
      have hil : i = a + l := by
        by_contra hne
        exact hwin ⟨a, l, hl, h1, by omega⟩
      subst hil
      have := (hint a l hl).2
      rwa [show a * p + (l * p + w + 1) = (a + l) * p + (w + 1) by ring] at this
    · exact (hfree i (by omega) h).2
  · by_cases h : ∃ a l, large a l ∧ a ≤ i + 1 ∧ i + 1 ≤ a + l
    · obtain ⟨a, l, hl, h1, h2⟩ := h
      have hia : a = i + 1 := by
        by_contra hne
        exact hwin ⟨a, l, hl, by omega, by omega⟩
      subst hia
      exact (hint (i + 1) l hl).1
    · exact (hfree (i + 1) hi h).1

/-- **The flags of two consecutive free private windows agree**, from the vanishing upper triangle of the
change of the principal blocks and the cuts of the free windows. -/
theorem flags_of_free_chain {m : ℕ} {H : LambdaField⟦X⟧}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m H) L C I) (hH : constantCoeff H ≠ 0)
    (hU : constantCoeff (unitU m L H) ≠ 0)
    {p w M i : ℕ} (large : ℕ → ℕ → Prop) (hw2 : w + 2 ≤ p)
    (hfree : ∀ j ≤ M, (¬ ∃ a l, large a l ∧ a ≤ j ∧ j ≤ a + l) →
      IsCut L (j * p) ∧ IsCut L (j * p + (w + 1)))
    (hint : ∀ a l, large a l → IsCut L (a * p) ∧ IsCut L (a * p + (l * p + w + 1)))
    (hi : i + 2 ≤ M) (hwin : ¬ ∃ a l, large a l ∧ a ≤ i ∧ i < a + l)
    (hwin' : ¬ ∃ a l, large a l ∧ a ≤ i + 1 ∧ i + 1 < a + l)
    (hws : (w + 1) + (i + 1) * p + (p - w - 2 + 1) ≤ m + 1)
    (hup : ∀ x y : Fin (p - w - 2 + 1), x ≤ y →
      blk (projOp m L H) ((w + 1) + (i + 1) * p) ((w + 1) + (i + 1) * p) (p - w - 2 + 1) x y =
        blk (projOp m L H) ((w + 1) + i * p) ((w + 1) + i * p) (p - w - 2 + 1) x y) :
    winSel ((w + 1) + (i + 1) * p) (p - w - 2) hws C =
        winSel ((w + 1) + i * p) (p - w - 2) (by
          have := Nat.mul_le_mul_right p (show i ≤ i + 1 by omega)
          omega) C ∧
      winSel ((w + 1) + (i + 1) * p) (p - w - 2) hws I =
        winSel ((w + 1) + i * p) (p - w - 2) (by
          have := Nat.mul_le_mul_right p (show i ≤ i + 1 by omega)
          omega) I := by
  have hc := freeWindow_cuts (L := L) (p := p) (w := w) (M := M) (i := i) large hfree hint
    (by omega) hwin
  have hc' := freeWindow_cuts (L := L) (p := p) (w := w) (M := M) (i := i + 1) large hfree hint
    (by omega) hwin'
  have e1 : (w + 1) + i * p + (p - w - 2 + 1) = (i + 1) * p := by
    have : (i + 1) * p = i * p + p := by ring
    omega
  have e2 : (w + 1) + (i + 1) * p + (p - w - 2 + 1) = (i + 2) * p := by
    have : (i + 2) * p = (i + 1) * p + p := by ring
    omega
  have hcA : IsCut L ((w + 1) + i * p) := by
    have := hc.1; rwa [show i * p + (w + 1) = (w + 1) + i * p by ring] at this
  have hcB : IsCut L ((w + 1) + i * p + (p - w - 2 + 1)) := by rw [e1]; exact hc.2
  have hcA' : IsCut L ((w + 1) + (i + 1) * p) := by
    have := hc'.1; rwa [show (i + 1) * p + (w + 1) = (w + 1) + (i + 1) * p by ring] at this
  have hcB' : IsCut L ((w + 1) + (i + 1) * p + (p - w - 2 + 1)) := by
    rw [e2]; exact hc'.2
  exact winSel_eq_of_upper_blk hL hws _ hcA' hcB' hcA hcB (unitU m L H) hU hH hup

end SkewRestorationClock.Probes
