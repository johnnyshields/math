/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/UniqTotalsEnter.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.UniqFirstInputs
import SkewRestorationClock.Cell.UniqTotalsCount
import SkewRestorationClock.Cell.UniqSourceOff

/-!
# The totals of the mate from the counts of the paper, on board data

Formalizes `shields-2026-skew-restoration-clock.tex`, «Heads» (`lem:unique-end`): "No mate initial list can have
`m + 1` starts before `c`, and their total is `2m + 1`. Hence the owning list has `m + 1` and the other `m`."

`mateTotals_of_counts`: for board data `D` of the mate and a color `E` of span `d`, `c = w - d ≥ 1`, the totals
hypothesis of `startCountsOff_of_cell_noWords` follows from three counts of the mate's initial heads:

* the copy at `c` lies in exactly one of the plain and the turned initial heads (`hone`);
* the two lists have `2m + 1` starts in all (`hsum`);
* neither has more than `m` starts strictly between `0` and `c` (`hAm`, `hBm`).

The two other inputs of `totals_of_counts` hold on any board: neither initial head starts a color at the local
position `0` (`initial_start_zero`) and no start lies beyond `c` (`colorStart_lt`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words

/-- **The totals of the mate on `(0, c)` from the counts of the paper.** -/
theorem mateTotals_of_counts {r p w d c m' : ℕ} {P₁ P₂ : Profile (r + 1)}
    (D : EnterBoardData (Prof.span P₁) w p) (hcd : c + d = w) (hc : 1 ≤ c)
    (e : D.CH ≃ D.IH)
    (he : ∀ c d : D.CH, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
      ((e c : Fin (Prof.span P₁ + 1)) : ℕ) < ((e d : Fin (Prof.span P₁ + 1)) : ℕ))
    (hweak : ∀ c : D.CH, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
      ((e c : Fin (Prof.span P₁ + 1)) : ℕ))
    (E : PoleExp) (hE : (E.b : ℕ) = d)
    (hone : (c ∈ startsColor e E.s ∧ c ∉ startsColor (turnPair e) E.s) ∨
      (c ∉ startsColor e E.s ∧ c ∈ startsColor (turnPair e) E.s))
    (hsum : ((startsColor e E.s).filter (· < w + 1)).card +
      ((startsColor (turnPair e) E.s).filter (· < w + 1)).card = 2 * m' + 1)
    (hAm : ((Finset.Ioo 0 c).filter (· ∈ startsColor e E.s)).card ≤ m')
    (hBm : ((Finset.Ioo 0 c).filter (· ∈ startsColor (turnPair e) E.s)).card ≤ m') :
    ((Finset.Ioo 0 c).filter (· ∈ startsColor e E.s)).card =
      ((Finset.Ioo 0 c).filter (· ∈ startsColor (turnPair e) E.s)).card := by
  classical
  have hw0 : 0 + (w + 1) ≤ Prof.span P₁ + 1 := by have := D.hws; omega
  have hc1 : IsCut D.LH 0 := Strip.isCut_zero' D.LH
  have hc2 : IsCut D.LH (0 + (w + 1)) := by simpa using D.cH0
  obtain ⟨hL', h0', hlast'⟩ := board_antiT D.hH D.h0H D.hlastH
  have hc1T : IsCut (antiT D.LH) 0 := Strip.isCut_zero' (antiT D.LH)
  have hc2T : IsCut (antiT D.LH) (0 + (w + 1)) := by simpa using D.cK0
  have hHP := HeadBoard.ofWindow he hweak D.hH hw0 hc1 hc2
  have hHM := HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak) hL' hw0 hc1T hc2T
  -- the starts of the two initial heads, within the window
  have hstart : ∀ (H : HeadBoard w) {S : Finset ℕ},
      (∀ x, H.start E.s x = 1 ↔ (x ∈ S ∧ x < w + 1)) → ∀ x ∈ S.filter (· < w + 1), x ≤ c := by
    intro H S hH x hx
    rw [Finset.mem_filter] at hx
    have h1 := (hH x).mpr hx
    unfold HeadBoard.start at h1
    have hcs : ColorStart H.e E.s x := by
      by_contra hn
      rw [if_neg hn] at h1
      exact absurd h1 (by norm_num)
    have := colorStart_lt H E.hs hcs
    omega
  have hP : ∀ x, (HeadBoard.ofWindow he hweak D.hH hw0 hc1 hc2).start E.s x = 1 ↔
      (x ∈ startsColor e E.s ∧ x < w + 1) := fun x => by
    have := ofWindow_start he hweak D.hH hw0 hc1 hc2 E.hirr x
    rwa [zero_add] at this
  have hM : ∀ x, (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak) hL' hw0 hc1T
      hc2T).start E.s x = 1 ↔ (x ∈ startsColor (turnPair e) E.s ∧ x < w + 1) := fun x => by
    have := ofWindow_start (turnPair_mono e he) (turnPair_weak e hweak) hL' hw0 hc1T hc2T E.hirr x
    rwa [zero_add] at this
  have hP0 := initial_start_zero he hweak D.hH D.h0H hw0 hc1 hc2 E.hirr
  have hM0 := initial_start_zero (turnPair_mono e he) (turnPair_weak e hweak) hL' h0' hw0 hc1T hc2T
    E.hirr
  have hA0 : 0 ∉ (startsColor e E.s).filter (· < w + 1) := by
    intro h
    rw [Finset.mem_filter] at h
    have := (hP 0).mpr h
    omega
  have hB0 : 0 ∉ (startsColor (turnPair e) E.s).filter (· < w + 1) := by
    intro h
    rw [Finset.mem_filter] at h
    have := (hM 0).mpr h
    omega
  have key := totals_of_counts (A := (startsColor e E.s).filter (· < w + 1))
    (B := (startsColor (turnPair e) E.s).filter (· < w + 1)) (c := c) (m := m') hc hA0 hB0
    (hstart _ hP) (hstart _ hM)
    (by
      rcases hone with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        exact ⟨Finset.mem_filter.mpr ⟨h1, by omega⟩, fun h => h2 (Finset.mem_filter.mp h).1⟩
      · right
        exact ⟨fun h => h1 (Finset.mem_filter.mp h).1, Finset.mem_filter.mpr ⟨h2, by omega⟩⟩)
    hsum
    (by
      have : (Finset.Ioo 0 c).filter (· ∈ (startsColor e E.s).filter (· < w + 1)) =
          (Finset.Ioo 0 c).filter (· ∈ startsColor e E.s) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_Ioo]
        constructor
        · rintro ⟨h, h2, -⟩; exact ⟨h, h2⟩
        · rintro ⟨h, h2⟩; exact ⟨h, h2, by omega⟩
      rw [this]; exact hAm)
    (by
      have : (Finset.Ioo 0 c).filter (· ∈ (startsColor (turnPair e) E.s).filter (· < w + 1)) =
          (Finset.Ioo 0 c).filter (· ∈ startsColor (turnPair e) E.s) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_Ioo]
        constructor
        · rintro ⟨h, h2, -⟩; exact ⟨h, h2⟩
        · rintro ⟨h, h2⟩; exact ⟨h, h2, by omega⟩
      rw [this]; exact hBm)
  have e1 : (Finset.Ioo 0 c).filter (· ∈ (startsColor e E.s).filter (· < w + 1)) =
      (Finset.Ioo 0 c).filter (· ∈ startsColor e E.s) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ioo]
    constructor
    · rintro ⟨h, h2, -⟩; exact ⟨h, h2⟩
    · rintro ⟨h, h2⟩; exact ⟨h, h2, by omega⟩
  have e2 : (Finset.Ioo 0 c).filter (· ∈ (startsColor (turnPair e) E.s).filter (· < w + 1)) =
      (Finset.Ioo 0 c).filter (· ∈ startsColor (turnPair e) E.s) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ioo]
    constructor
    · rintro ⟨h, h2, -⟩; exact ⟨h, h2⟩
    · rintro ⟨h, h2⟩; exact ⟨h, h2, by omega⟩
  rwa [e1, e2] at key

end SkewRestorationClock.Cell
