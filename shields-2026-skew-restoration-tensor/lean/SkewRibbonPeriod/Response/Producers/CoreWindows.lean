-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Response/Producers/CoreWindows.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Response/Producers/CoreWindows.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Response/Producers/CoreWindows.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Geometry.Propagation
import SkewGluing.Coding.Words

/-!
# Word shifts under the periodic-core property

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Periodic cores and actual boundary
comparisons" (`sec:geometry`, `𝒯(D, v)`).

Under `𝒯(g, c)` of a diagram `S` of span `N = L g + c` both boundary words are unchanged by a shift
by `m g` inside the open middle (`hasT_word_shift`).  `prop:whole-structure` asserts `𝒯(g, c)` on
the zero-free whole cores, not on the original parents; on a parent only the increments are
periodic (`HasP`, `hasP_diff_shift`).

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing SkewRibbonPeriod

/-- Both boundary words are unchanged by a shift by `m g`, inside the open middle of `𝒯(g, c)`. -/
theorem hasT_word_shift {S : Diagram} {g c : ℕ} (h : HasT S g c) (m : ℕ) {k : ℕ} (hk : c < k)
    (hkm : k + m * g < (span S / g) * g) :
    wordA S ((k + m * g : ℕ) : ℤ) = wordA S k ∧ wordB S ((k + m * g : ℕ) : ℤ) = wordB S k := by
  obtain ⟨-, -, -, hper, -⟩ := h
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := ih (by nlinarith)
    have h2 := hper (k + m * g) (by omega) (by
      have : k + (m + 1) * g = k + m * g + g := by ring
      omega)
    have e : k + (m + 1) * g = (k + m * g) + g := by ring
    rw [e]
    exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

end SkewRibbonPeriod.Response
