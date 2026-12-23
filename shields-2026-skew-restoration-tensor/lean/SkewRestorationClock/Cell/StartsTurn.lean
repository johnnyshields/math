/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/StartsTurn.lean (dependency closure of the cell admission)
import SkewRestorationClock.Operators.UniqueEndWindow
import SkewRestorationClock.Ribbon.TurnSpan
import SkewRestorationClock.Ribbon.HeadCuts

/-!
# The starts of the terminal head are the reflected starts of the opposite initial head

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`): "the owning first head thus has `m` copies before `c`, from the reflected
opposite cap"; with «The two readings of the Jacobi--Trudi determinant» (`T^σ = (A^{-σ})^*`: the
terminal head of one reading is the reflection of the initial head of the other).

For a board `L` over `Frac Λ` with selection `(C, I)`, sorted pairing `e`, of span `m = b + w`, cut
at `b`, let `HT` be the head of the window `[b, m]` (the terminal head of the plus reading) and `H0`
the head of the window `[0, w]` of the turned board `antiT L` (the initial head of the minus
reading), with the turned pairing `turnPair e`.  For a color `s` of span `σ`, `c = w - σ`:

* `start_terminal_turn`: `HT` has a start of `s` at the local position `x ≤ c` if and only if
  `H0` has a start of `s` at `c - x`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Operators PowerSeries Matrix

variable {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}

open Classical in
/-- **The terminal head starts are the reflected starts of the opposite initial head.** -/
theorem start_terminal_turn
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I) {b w : ℕ} (hbm : b + w = m)
    (hwb : b + (w + 1) ≤ m + 1) (cb : IsCut L b) (cbw : IsCut L (b + (w + 1)))
    (hw0 : 0 + (w + 1) ≤ m + 1) (c0 : IsCut (antiT L) 0) (c0w : IsCut (antiT L) (0 + (w + 1)))
    {s : Lambda} (hs : Irreducible s) {σ c : ℕ} (hCS : ColorSpan s σ) (hσc : σ + c = w)
    {x : ℕ} (hx : x ≤ c) :
    (HeadBoard.ofWindow he hweak hL hwb cb cbw).start s x = 1 ↔
      (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak)
        (board_antiT hL h0 hlast).1 hw0 c0 c0w).start s (c - x) = 1 := by
  rw [ofWindow_start he hweak hL hwb cb cbw hs x,
    ofWindow_start (turnPair_mono e he) (turnPair_weak e hweak) (board_antiT hL h0 hlast).1 hw0 c0
      c0w hs (c - x)]
  rw [startsColor_turn_iff he hweak hs.prime hCS]
  constructor
  · rintro ⟨hmem, -⟩
    refine ⟨⟨b + x, hmem, by omega, by omega⟩, by omega⟩
  · rintro ⟨⟨a, ha, haσ, hax⟩, -⟩
    have : a = b + x := by omega
    subst this
    exact ⟨ha, by omega⟩

end SkewRestorationClock.Cell
