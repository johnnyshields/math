/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CountsGlue.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.FirstHeadCounts
import SkewRestorationClock.Cell.StartsFirstTerminal
import SkewRestorationClock.Ribbon.TotalDrop

/-!
# The count of starts of a window head, and the total drop in head form

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`): "This is the same total `m + 1` as in the owning initial cap" with
`lem:unique-end`: "the owning list has `m + 1` and the other `m`".

* `sum_ofWindow_start`: the sum of the start indicators of the head of the window `[a, a + w]` of a
  board is the number of starts of the color in that window.
* `sum_drop_of_totalDrop`: `TotalDrop eH s p M w` (the heads lane's `mate_total_drop`) reads, for
  the heads at `0` and `M p`, `∑ HT.start + 1 = ∑ H0P.start`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Operators PowerSeries Matrix
  Finset

open Classical in
/-- **The sum of the start indicators of a head is the number of starts in its window.** -/
theorem sum_ofWindow_start {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) {a w : ℕ} (hw : a + (w + 1) ≤ m + 1)
    (hc1 : IsCut L a) (hc2 : IsCut L (a + (w + 1))) {s : Lambda} (hs : Irreducible s) :
    ∑ x ∈ range (w + 1), (HeadBoard.ofWindow he hweak hL hw hc1 hc2).start s x =
      (((startsColor e s).filter fun t => a ≤ t ∧ t < a + (w + 1)).card : ℤ) := by
  have h01 : ∀ x, (HeadBoard.ofWindow he hweak hL hw hc1 hc2).start s x =
      if a + x ∈ startsColor e s ∧ x < w + 1 then 1 else 0 := by
    intro x
    have h := ofWindow_start he hweak hL hw hc1 hc2 hs x
    rcases headBoard_start_cases (HeadBoard.ofWindow he hweak hL hw hc1 hc2) s x with h0 | h0
    · rw [h0]
      rw [if_neg]
      intro hh
      have := h.mpr hh
      omega
    · rw [h0, if_pos (h.mp h0)]
  rw [Finset.sum_congr rfl fun x _ => h01 x]
  rw [Finset.sum_boole]
  congr 1
  refine Finset.card_bij (fun x _ => a + x) (fun x hx => ?_) (fun x _ x' _ h => by omega)
    (fun t ht => ?_)
  · simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨hx.2.1, by omega, by omega⟩
  · simp only [Finset.mem_filter] at ht
    refine ⟨t - a, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_, by omega⟩
    rw [show a + (t - a) = t by omega]
    exact ht.1

/-- **The total drop in head form.**  For the heads of the plus reading at `0` and `M p` of the
board `e` (with `m = M p + w`): `∑ HT.start + 1 = ∑ H0P.start` when `TotalDrop e s p M w`. -/
theorem sum_drop_of_totalDrop {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) {w M p : ℕ}
    (hwT : M * p + (w + 1) ≤ m + 1) (hw0 : 0 + (w + 1) ≤ m + 1)
    (cT : IsCut L (M * p)) (cTw : IsCut L (M * p + (w + 1)))
    (c0 : IsCut L 0) (c0w : IsCut L (0 + (w + 1))) {s : Lambda} (hs : Irreducible s)
    (hdrop : TotalDrop e s p M w) :
    ∑ x ∈ range (w + 1), (HeadBoard.ofWindow he hweak hL hwT cT cTw).start s x + 1 =
      ∑ x ∈ range (w + 1), (HeadBoard.ofWindow he hweak hL hw0 c0 c0w).start s x := by
  rw [sum_ofWindow_start he hweak hL hwT cT cTw hs, sum_ofWindow_start he hweak hL hw0 c0 c0w hs]
  unfold TotalDrop at hdrop
  exact_mod_cast hdrop

end SkewRestorationClock.Cell
