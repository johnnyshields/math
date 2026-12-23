/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/TiedLists.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.TiedEndsFull
import SkewRestorationClock.Ribbon.WindowLists

/-!
# Window selections from the head lists

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`eq:cap-table`): the selected rows and columns of the window `[j p + r₀, j p + r₀ + len]`
of the proper board are the head lists `headLists` of the head `j` restricted to the phases
`r₀ ≤ r ≤ r₀ + len`.  If two heads have the same lists on those phases their windows have the same
selections (`winSel_eq_of_headLists`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **Heads with the same lists on a range of phases have the same window selections there.** -/
theorem winSel_eq_of_headLists {r : ℕ} (PF : Profile (r + 1)) {p w j j' r₀ len : ℕ}
    (hw : j * p + r₀ + (len + 1) ≤ Prof.span PF + 1)
    (hw' : j' * p + r₀ + (len + 1) ≤ Prof.span PF + 1)
    (hpos : 0 < j * p + r₀) (hpos' : 0 < j' * p + r₀)
    (hlt : j * p + r₀ + len < Prof.span PF) (hlt' : j' * p + r₀ + len < Prof.span PF)
    (hlen : r₀ + len ≤ w)
    (hlist : ∀ q, r₀ ≤ q → q ≤ r₀ + len →
      ((q ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w j).1 ↔
          q ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w j').1) ∧
        (q ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w j).2 ↔
          q ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w j').2))) :
    winSel (j * p + r₀) len hw (Finset.univ.image (Prof.properCol PF)) =
        winSel (j' * p + r₀) len hw' (Finset.univ.image (Prof.properCol PF)) ∧
      winSel (j * p + r₀) len hw (Finset.univ.image (Prof.properRow PF)) =
        winSel (j' * p + r₀) len hw' (Finset.univ.image (Prof.properRow PF)) := by
  constructor
  · ext x
    rw [mem_winSel_cols PF hw x, mem_winSel_cols PF hw' x]
    have hr := (hlist (r₀ + x) (by omega) (by omega)).2
    simp only [headLists, Finset.mem_filter, Finset.mem_range] at hr
    have e1 : j * p + r₀ + (x : ℕ) = j * p + (r₀ + x) := by ring
    have e2 : j' * p + r₀ + (x : ℕ) = j' * p + (r₀ + x) := by ring
    rw [e1, e2]
    constructor
    · rintro ⟨h1, -⟩; exact ⟨(hr.mp ⟨by omega, h1⟩).2, by omega⟩
    · rintro ⟨h1, -⟩; exact ⟨(hr.mpr ⟨by omega, h1⟩).2, by omega⟩
  · ext x
    rw [mem_winSel_rows PF hw x, mem_winSel_rows PF hw' x]
    have hr := (hlist (r₀ + x) (by omega) (by omega)).1
    simp only [headLists, Finset.mem_filter, Finset.mem_range] at hr
    have e1 : j * p + r₀ + (x : ℕ) = j * p + (r₀ + x) := by ring
    have e2 : j' * p + r₀ + (x : ℕ) = j' * p + (r₀ + x) := by ring
    rw [e1, e2]
    constructor
    · rintro ⟨h1, -⟩; exact ⟨(hr.mp ⟨by omega, h1⟩).2, by omega⟩
    · rintro ⟨h1, -⟩; exact ⟨(hr.mpr ⟨by omega, h1⟩).2, by omega⟩

end SkewRestorationClock.Operators
