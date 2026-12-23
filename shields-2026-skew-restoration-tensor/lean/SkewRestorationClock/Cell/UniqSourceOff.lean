/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/UniqSourceOff.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.UniqPoleOff
import SkewRestorationClock.Cell.AdmCellMain

/-!
# The counts of `lem:unique-end` off the first row, and the orientation of `StartCounts`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Heads» (`lem:unique-end`): "Use the mate
direction owning that terminal occurrence as plus" and «Admitting a mark on a single copy»
(`prop:admission`): "Neither list contains zero, so the changes off the first row sum to zero."

* `initial_start_zero`: the initial head never starts a color at the local position `0` (column `0` is
  not selected).
* `startCounts_plus_no_start`, `startCounts_turned_start`: `StartCounts` at a color whose source pair
  starts it once at `0` forces the plus reading of the mate to have no start there and the turned
  reading to have it.  The reading that owns the terminal occurrence has no start at `0` of the first
  head; the other reading has one.  So `StartCounts` (the totals and the indicator at `0` agree for the
  plus reading) describes the plus reading only when it owns the terminal occurrence.
* `StartCountsOff`: the counts of starts of the colors of span `d` over the positions `1, …, w` agree
  between the first head and the initial head of the plus reading, at the colors that the source pair
  starts once at `0`.  It holds for either orientation.
* `startCountsOff_of_startCounts`: `StartCounts` implies `StartCountsOff`.
* `uniqueEndDiag_of_source_once_off` is `uniqueEndDiag_of_source_once` with the counts replaced by
  `StartCountsOff`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Operators PowerSeries Matrix
  Finset

variable {m w s : ℕ}

open Classical in
/-- **The initial head starts no color at the local position `0`.** -/
theorem initial_start_zero {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hw : 0 + (w + 1) ≤ m + 1) (hc1 : IsCut L 0) (hc2 : IsCut L (0 + (w + 1))) {t : Lambda}
    (ht : Irreducible t) :
    (HeadBoard.ofWindow he hweak hL hw hc1 hc2).start t 0 = 0 := by
  rcases headBoard_start_cases (HeadBoard.ofWindow he hweak hL hw hc1 hc2) t 0 with h | h
  · exact h
  · exfalso
    have hmem := ((ofWindow_start he hweak hL hw hc1 hc2 ht 0).mp h).1
    rw [zero_add] at hmem
    obtain ⟨c0, -, hc0⟩ := (mem_startsColor e t 0).mp hmem
    have h3 : (c0 : Fin (m + 1)) = 0 := Fin.ext (by simpa using hc0)
    exact h0 (h3 ▸ c0.2)

/-- **`StartCounts` forces the plus reading to have no start at the local position `0`** of the first
head, at a color whose source pair starts it once there. -/
theorem startCounts_plus_no_start (D : EnterBoardData m w s) {d : ℕ}
    {eF : D.CF ≃ D.IF}
    (heF : ∀ c d : D.CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF : ∀ c : D.CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ))
    (hSC : StartCounts D heF hwF d)
    {e : D.CH ≃ D.IH}
    (he : ∀ c d : D.CH, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : D.CH, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (E : PoleExp) (hE : (E.b : ℕ) = d)
    (hsum : (HeadBoard.ofWindow heF hwF D.hF D.hws D.cF1 D.cF2).start E.s 0 +
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
        (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).start E.s 0 = 1) :
    (HeadBoard.ofWindow he hweak D.hH D.hws D.cH1 D.cH2).start E.s 0 = 0 := by
  have h2 := (hSC e he hweak E hE hsum).2
  rw [h2]
  exact initial_start_zero he hweak D.hH D.h0H (by have := D.hws; omega)
    (Strip.isCut_zero' D.LH) (by simpa using D.cH0) E.hirr

/-- **`StartCounts` forces the turned reading to start the color at the local position `0`.** -/
theorem startCounts_turned_start (D : EnterBoardData m w s) {d : ℕ}
    {eF : D.CF ≃ D.IF}
    (heF : ∀ c d : D.CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF : ∀ c : D.CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ))
    (hSC : StartCounts D heF hwF d)
    {e : D.CH ≃ D.IH}
    (he : ∀ c d : D.CH, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : D.CH, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (hrS : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow heF hwF D.hF D.hws D.cF1 D.cF2).L 0 y = 0)
    (hrT : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
        (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 y = 0)
    (E : PoleExp) (hE : (E.b : ℕ) = d) (hdw : d ≤ w)
    (hsum : (HeadBoard.ofWindow heF hwF D.hF D.hws D.cF1 D.cF2).start E.s 0 +
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
        (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).start E.s 0 = 1) :
    (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak)
      (board_antiT D.hH D.h0H D.hlastH).1 D.hws D.cK1 D.cK2).start E.s 0 = 1 := by
  have h1 := startCounts_plus_no_start D heF hwF hSC he hweak E hE hsum
  have h2 := startSum_of_data D he hweak heF hwF hrS hrT E hE hdw
  rw [h1, zero_add] at h2
  rw [h2]
  exact hsum

/-- The counts of starts of the colors of span `d` over the positions `1, …, w` (`lem:unique-end`,
`prop:admission`): at a color that the source pair starts once at the local position `0`, the first
head and the initial head of the plus reading of the mate start it equally often at the local positions
`1, …, w`.  Unlike `StartCounts` it does not depend on which reading owns the terminal occurrence. -/
def StartCountsOff {m w s : ℕ} (D : EnterBoardData m w s) {eF : D.CF ≃ D.IF}
    (heF : ∀ c d : D.CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF : ∀ c : D.CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ)) (d : ℕ) : Prop :=
  ∀ (e : D.CH ≃ D.IH)
    (he : ∀ c d : D.CH, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : D.CH, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)),
    ∀ E : PoleExp, (E.b : ℕ) = d →
    (HeadBoard.ofWindow heF hwF D.hF D.hws D.cF1 D.cF2).start E.s 0 +
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
        (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).start E.s 0 = 1 →
    ∑ k ∈ range w, (HeadBoard.ofWindow he hweak D.hH D.hws D.cH1 D.cH2).start E.s (k + 1) =
      ∑ k ∈ range w, (HeadBoard.ofWindow he hweak D.hH
        (by have := D.hws; omega : 0 + (w + 1) ≤ m + 1)
        (Strip.isCut_zero' D.LH) (by simpa using D.cH0)).start E.s (k + 1)

/-- **`StartCounts` implies `StartCountsOff`.** -/
theorem startCountsOff_of_startCounts (D : EnterBoardData m w s) {d : ℕ}
    {eF : D.CF ≃ D.IF}
    (heF : ∀ c d : D.CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF : ∀ c : D.CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ))
    (hSC : StartCounts D heF hwF d) : StartCountsOff D heF hwF d := by
  intro e he hweak E hE hsum
  obtain ⟨h1, h2⟩ := hSC e he hweak E hE hsum
  rw [Finset.sum_range_succ', Finset.sum_range_succ'] at h1
  linarith

/-- **`UniqueEndDiag` from the counts of starts off the first row at the colors that the source pair
starts once at `0`.** -/
theorem uniqueEndDiag_of_source_once_off (D : EnterBoardData m w s) (hw0 : 0 + (w + 1) ≤ m + 1)
    {d : ℕ} (hd : 0 < d) (hdw : d < w + 1)
    {e : D.CH ≃ D.IH}
    (he : ∀ c d : D.CH, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : D.CH, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {eF : D.CF ≃ D.IF}
    (heF : ∀ c d : D.CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF : ∀ c : D.CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ))
    (hrS : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow heF hwF D.hF D.hws D.cF1 D.cF2).L 0 y = 0)
    (hrT : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
        (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 y = 0)
    (honce : ∀ E : PoleExp, (E.b : ℕ) = d →
      (HeadBoard.ofWindow heF hwF D.hF D.hws D.cF1 D.cF2).start E.s 0 +
        (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
          (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).start E.s 0 = 1 →
      ∑ k ∈ range w, (HeadBoard.ofWindow he hweak D.hH D.hws D.cH1 D.cH2).start E.s (k + 1) =
        ∑ k ∈ range w, (HeadBoard.ofWindow he hweak D.hH hw0 (Strip.isCut_zero' D.LH)
          (by simpa using D.cH0)).start E.s (k + 1)) :
    UniqueEndDiag D d := by
  have hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k) :=
    fun k hk1 hkm => by
      obtain ⟨Dk, hD⟩ := Ribbon.exists_variation m k hk1 hkm
      exact ⟨Dk, hD⟩
  obtain ⟨hrowP, hrowM⟩ := mate_row0_vanish he hweak D.hH D.h0H D.hlastH heF hwF D.hF D.h0F
    D.hlastF D.hχ D.hws D.hs1 D.cH1 D.cH2 D.cK1 D.cK2 D.cF1 D.cF2 D.cG1 D.cG2 D.cH0 D.cK0 D.cF0
    D.cG0 hvar hrS hrT
  refine uniqueEndDiag_of_counts_pole_off D hw0 hd hdw he hweak (turnPair_mono e he)
    (turnPair_weak e hweak) hrowP hrowM (fun E hE hne => honce E hE ?_)
  rw [← startSum_of_data D he hweak heF hwF hrS hrT E hE (by omega)]
  rcases headBoard_start_cases (HeadBoard.ofWindow he hweak D.hH D.hws D.cH1 D.cH2) E.s 0 with
    h1 | h1 <;>
  rcases headBoard_start_cases (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak)
    (board_antiT D.hH D.h0H D.hlastH).1 D.hws D.cK1 D.cK2) E.s 0 with h2 | h2 <;>
  omega

end SkewRestorationClock.Cell
