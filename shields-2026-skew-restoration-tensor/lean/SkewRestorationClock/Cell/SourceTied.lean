/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/SourceTied.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.SourceFacts
import SkewRestorationClock.Cell.TiedCuts

/-!
# The word-level facts of a tied source, bundled

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`) and «Admitting a mark on a single copy» (`prop:admission`, tied case).

`SourceTiedWords PF p M w d` bundles everything the tied case reads off the source word `PF`, a
strip of span `M p + w`: the slot structure, and the head lists of the initial, internal and
terminal heads against the neutral head.

`TiedHeights`: the fourteen heights of the source word at the ends of the leading, middle and
trailing windows of the heads `0`, `1`, `M - 1`, `M`.  `middle_sel_eq`: the selections of the middle
windows of the heads `0` and `M` agree (from the head lists).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words
  SkewRestorationClock.Ribbon Matrix PowerSeries

/-- **What the tied case reads off the source word.**  The source is a strip `PF` of span `M p + w`
(the composite `ω ∘ R` of a row outer `R`), `d` the span of the tied color, `2 d < w`.

* `slots`: "just two varying labeled residues" (`lem:admit-test`, `prop:two-slots`), as the slot
  structure of `eq:ports`: every head repeats the initial window outside the slot residues;
* `neutral`: "On the source all these heads are then one neutral choice" (internal heads one
  neutral choice), "The source neutral head has separate components `[0, d]`, `[w - d, w]`, so
  `2 d < w`.  Clipping at one end only shortens that component" (the initial head agrees with the
  neutral head from position `d + 1` and the terminal head up to position `w - d - 1`: the slot
  positions);

The crossing counts of the leading and trailing windows (`lem:tied`, "Use the pole of the shorter
whole at `h_d` on the leading interval") are not part of the structure: they follow from the tied
signature (`cross_of_signature`). -/
structure SourceTiedWords {r : ℕ} (PF : Profile (r + 1)) (p M w d : ℕ) : Prop where
  slots : ∃ R C : Finset ℕ, SlotWords (wordX PF.cells) (wordY PF.cells) p M w R C
  neutral : SourceNeutral PF p M w d

/-- **The heights of the source word** at the ends of the windows of the heads `0`, `1`,
`M - 1`, `M` (`prop:admission`: "The first and reflected last internal heads are free; the required
subcuts transfer at those sites").  Each is `H(q) = 1`, a cut of the source board and of its
turn. -/
structure TiedHeights {r : ℕ} (PF : Profile (r + 1)) (p M w d : ℕ) : Prop where
  d_ : heightB PF.cells d = 1
  dL : heightB PF.cells (w - d - 1) = 1
  J : heightB PF.cells (M * p + d) = 1
  JL : heightB PF.cells (M * p + (w - d - 1)) = 1
  w_ : heightB PF.cells w = 1
  Mp : heightB PF.cells (M * p - 1) = 1
  p1 : heightB PF.cells (p - 1) = 1
  p2 : heightB PF.cells (M * p + w - p) = 1
  pd : heightB PF.cells (p + d) = 1
  pd' : heightB PF.cells (M * p + w - (p + d + 1)) = 1
  pdL : heightB PF.cells (p + (w - d - 1)) = 1
  Mpd : heightB PF.cells (M * p - p + d) = 1
  pw : heightB PF.cells (p + w) = 1
  Mpp : heightB PF.cells (M * p - p - 1) = 1

/-- **The middle windows of the heads `0` and `M` of the source have the same selections.** -/
theorem middle_sel_eq {r : ℕ} (PF : Profile (r + 1)) {p M w d L : ℕ}
    (hSN : SourceNeutral PF p M w d)
    (hL : w = 2 * d + 2 + L) (hspan : Prof.span PF = M * p + w)
    (hwa : d + 1 + (L + 1) ≤ Prof.span PF + 1)
    (hwb : M * p + (d + 1) + (L + 1) ≤ Prof.span PF + 1) :
    winSel (d + 1) L hwa (Finset.univ.image (Prof.properCol PF)) =
        winSel (M * p + (d + 1)) L hwb (Finset.univ.image (Prof.properCol PF)) ∧
      winSel (d + 1) L hwa (Finset.univ.image (Prof.properRow PF)) =
        winSel (M * p + (d + 1)) L hwb (Finset.univ.image (Prof.properRow PF)) := by
  have hlist : ∀ q, d + 1 ≤ q → q ≤ w - d - 1 →
      ((q ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w M).1 ↔
          q ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w 0).1) ∧
        (q ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w M).2 ↔
          q ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w 0).2)) := by
    intro q h1 h2
    obtain ⟨a0, a1⟩ := hSN.initial q h1
    obtain ⟨b0, b1⟩ := hSN.terminal q h2
    exact ⟨b0.trans a0.symm, b1.trans a1.symm⟩
  constructor
  · ext x
    rw [mem_winSel_cols PF hwb x, mem_winSel_cols PF hwa x]
    have hr := (hlist (d + 1 + x) (by omega) (by omega)).2
    simp only [headLists, Finset.mem_filter, Finset.mem_range, zero_mul, zero_add] at hr
    have e1 : M * p + (d + 1) + (x : ℕ) = M * p + (d + 1 + x) := by ring
    rw [e1]
    constructor
    · rintro ⟨h1, -⟩; exact ⟨(hr.mpr ⟨by omega, h1⟩).2, by omega⟩
    · rintro ⟨h1, -⟩; exact ⟨(hr.mp ⟨by omega, h1⟩).2, by omega⟩
  · ext x
    rw [mem_winSel_rows PF hwb x, mem_winSel_rows PF hwa x]
    have hr := (hlist (d + 1 + x) (by omega) (by omega)).1
    simp only [headLists, Finset.mem_filter, Finset.mem_range, zero_mul, zero_add] at hr
    have e1 : M * p + (d + 1) + (x : ℕ) = M * p + (d + 1 + x) := by ring
    rw [e1]
    constructor
    · rintro ⟨h1, -⟩; exact ⟨(hr.mpr ⟨by omega, h1⟩).2, by omega⟩
    · rintro ⟨h1, -⟩; exact ⟨(hr.mp ⟨by omega, h1⟩).2, by omega⟩

end SkewRestorationClock.Cell
