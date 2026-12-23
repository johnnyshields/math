/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/TerminalCopy.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Ribbon.TotalDrop

/-!
# The terminal copy of the unique-end color

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`): "The terminal copy at `c` disappears by `M`, so every change is
nonpositive.  No internal first position gains this color.  By reflection each internal plus head
therefore retains the terminal copy."

For a proper board `e` (column `0` deleted, row `m` deleted) with `m = M p + w`, a color of span
`σ`, `c = w - σ`, and cuts of `e` at the head offsets `i p`:

* `zero_notMem_startsColor`, `zero_notMem_startsColor_turn`: no start at `0` in a board whose column
  `0` is deleted, nor in the turned board of a board whose row `m` is deleted;
* `terminal_copy_lost`: the copy at `c` is gone from the terminal head (`M p + c` is not a start);
* `terminal_copy_retained`: the copy at `c` is kept on every internal head `1 ≤ i < M`, given that no
  internal head has a start at its local position `0` and that, at each internal head, a head without
  a start at local position `0` in the plus reading has one in the opposite reading (the complementary
  indicators at `0`);
* `terminalCopy_of_internal`: `TerminalCopy` from these and the copy at `c` in the initial head.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators

variable {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}

/-- A board with column `0` deleted has no start at `0`. -/
theorem zero_notMem_startsColor (s : Lambda) (h0 : (0 : Fin (m + 1)) ∉ C) :
    0 ∉ startsColor e s := by
  intro h
  rw [mem_startsColor] at h
  obtain ⟨c, -, hc⟩ := h
  have : (c : Fin (m + 1)) = 0 := Fin.ext hc
  exact h0 (this ▸ c.2)

/-- The turned board of a board with row `m` deleted has no start at `0`. -/
theorem zero_notMem_startsColor_turn (s : Lambda) (hlast : Fin.last m ∉ I) :
    0 ∉ startsColor (turnPair e) s := by
  intro h
  rw [mem_startsColor] at h
  obtain ⟨c, -, hc⟩ := h
  obtain ⟨r, hr, hrc⟩ := Finset.mem_map.mp c.2
  apply hlast
  have : r = Fin.last m := by
    apply Fin.ext
    have h1 : ((Fin.revPerm.toEmbedding r : Fin (m + 1)) : ℕ) = m - (r : ℕ) := by
      simp [Fin.revPerm]
    rw [hrc] at h1
    simp only [Fin.val_last]
    omega
  rwa [← this]

/-- **The terminal copy is lost.** -/
theorem terminal_copy_lost
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {s : Lambda} {σ : ℕ}
    (hs : Prime s) (hCS : ColorSpan s σ) {w c M p : ℕ} (hσ : σ + c = w) (hmM : m = M * p + w)
    (hcut : ∀ c' : C, ((c' : Fin (m + 1)) : ℕ) < M * p → ((e c' : Fin (m + 1)) : ℕ) < M * p)
    (hlast : Fin.last m ∉ I) : M * p + c ∉ startsColor e s := fun h =>
  zero_notMem_startsColor_turn s hlast ((terminal_start_iff he hweak hs hCS hσ hmM hcut).mp h)

/-- **The terminal copy is retained on the internal heads.**  `hzero`: no internal head has a start of
the color at its local position `0` in the plus reading; `hcompl`: a head with no start at its local
position `0` in the plus reading has one in the opposite reading. -/
theorem terminal_copy_retained
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {s : Lambda} {σ : ℕ}
    (hs : Prime s) (hCS : ColorSpan s σ) {w c M p : ℕ} (hσ : σ + c = w) (hmM : m = M * p + w)
    (hcut : ∀ i, i < M → ∀ c' : C, ((c' : Fin (m + 1)) : ℕ) < i * p →
      ((e c' : Fin (m + 1)) : ℕ) < i * p)
    (hzero : ∀ i, 1 ≤ i → i < M → i * p ∉ startsColor e s)
    (hcompl : ∀ i, 1 ≤ i → i < M → i * p ∉ startsColor e s → i * p ∈ startsColor (turnPair e) s) :
    ∀ i, 1 ≤ i → i < M → i * p + c ∈ startsColor e s := by
  intro i hi1 hiM
  have h1 := hcompl (M - i) (by omega) (by omega) (hzero (M - i) (by omega) (by omega))
  have := turn_indicator he hweak hs hCS (i := M - i) (j := i) (p := p) (w := w) (l := 0)
    (by
      have : (M - i) * p + i * p = M * p := by rw [← add_mul]; congr 1; omega
      omega) (by omega) (hcut i hiM) (by omega)
  rw [add_zero] at this
  have h2 := (this.mp h1).2
  rwa [show w - σ - 0 = c by omega] at h2

/-- **`TerminalCopy` from the initial copy and the internal-head facts.** -/
theorem terminalCopy_of_internal
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {s : Lambda} {σ : ℕ}
    (hs : Prime s) (hCS : ColorSpan s σ) {w c M p : ℕ} (hσ : σ + c = w) (hmM : m = M * p + w)
    (hcut : ∀ i, i ≤ M → ∀ c' : C, ((c' : Fin (m + 1)) : ℕ) < i * p →
      ((e c' : Fin (m + 1)) : ℕ) < i * p)
    (hlast : Fin.last m ∉ I) (hown : c ∈ startsColor e s)
    (hzero : ∀ i, 1 ≤ i → i < M → i * p ∉ startsColor e s)
    (hcompl : ∀ i, 1 ≤ i → i < M → i * p ∉ startsColor e s → i * p ∈ startsColor (turnPair e) s) :
    TerminalCopy e s p M c :=
  ⟨by simpa using hown, terminal_copy_lost he hweak hs hCS hσ hmM (hcut M le_rfl) hlast,
    terminal_copy_retained he hweak hs hCS hσ hmM (fun i hi => hcut i hi.le) hzero hcompl⟩

end SkewRestorationClock.Ribbon
