/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/TiedHendBoard.lean (dependency closure of the cell admission)
import SkewRestorationClock.Ribbon.Homog.UnitMiddle
import SkewRestorationClock.Operators.MiddleCount
import SkewRestorationClock.Ribbon.HeadCuts
import SkewRestorationClock.Ribbon.ChartStationary

/-!
# The end traces of the middle windows at the board level

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "The same paired totals `2m, r` hold on the mate. [...] Thus
`lem:threshold` excludes the excess, also for units.  The first and last middle determinants and
ranks agree."

`tied_hend_board` is the chain of `Tied2Rank`/`Tied2Delta` with the chart facts replaced by their
board-level conclusions: for the source board `LF` and the mate board `LH` of one span
`m = J + (d + 1 + L + 1 + d)`, with cuts of the source and of the mate at the ends of the middle
window `[d + 1, d + L + 2)` in both readings, a cut of the source at the window `J + d + 1`, the
repetition of the middle starts of the source between the first and the last window, and the
threshold bounds `hBX`, `hBY` after the middle (prime colors and units), the traces `tr (S_v B)` of
the principal blocks of the mate's projection at the two middle windows agree for every `v ≤ L`.
No chart structure and no ribbon outer enters.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon
  SkewRestorationClock.Operators SkewRestorationClock.Words SkewRestorationClock.Ribbon.Homog

theorem isCut_of_antiT {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) {d : ℕ}
    (hd : d ≤ m + 1) (h : IsCut (antiT L) (m + 1 - d)) : IsCut L d := by
  have := isCut_antiT_of (antiT L) hd h
  rwa [antiT_antiT] at this

/-- **The end traces of the middle windows of the mate agree.** -/
theorem tied_hend_board {m : ℕ} {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (eF : CF ≃ IF)
    (heF : ∀ c d : CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ))
    {d L J : ℕ} (hm : m = J + (d + 1 + L + 1 + d))
    (cF1 : IsCut LF (d + 1)) (cFP : IsCut LF (d + 1 + L + 1))
    (cF1' : IsCut (antiT LF) (d + 1)) (cFP' : IsCut (antiT LF) (d + 1 + L + 1))
    (cH1 : IsCut LH (d + 1)) (cHP : IsCut LH (d + 1 + L + 1))
    (cH1' : IsCut (antiT LH) (d + 1)) (cHP' : IsCut (antiT LH) (d + 1 + L + 1))
    (cFJ : IsCut LF (J + (d + 1)))
    (hrep : ∀ s : Lambda, ∀ y, y < L + 1 →
      (d + 1 + y ∈ startsColor eF s ↔ J + (d + 1) + y ∈ startsColor eF s))
    (hBX : ∀ (s : Lambda) (σ : ℕ), Prime s → ColorSpan s σ → ∀ u ∈ startsColor eF s,
      d + 1 + L + 1 ≤ u → d + 1 + L + 1 + d - σ ≤ u)
    (hBY : ∀ (s : Lambda) (σ : ℕ), Prime s → ColorSpan s σ → ∀ t ∈ startsColor (turnPair eF) s,
      d + 1 + L + 1 ≤ t → d + 1 + L + 1 + d - σ ≤ t)
    (hBXu : ∀ u ∈ startsColor eF 1, d + 1 + L + 1 ≤ u → d + 1 + L + 1 + d - 0 ≤ u)
    (hBYu : ∀ t ∈ startsColor (turnPair eF) 1, d + 1 + L + 1 ≤ t → d + 1 + L + 1 + d - 0 ≤ t) :
    ∀ v, v < L + 1 →
      Matrix.trace (shiftMat (L + 1) v *
          blk (projOp m LH jtSeries) (d + 1 + J) (d + 1 + J) (L + 1)) =
        Matrix.trace (shiftMat (L + 1) v *
          blk (projOp m LH jtSeries) (d + 1) (d + 1) (L + 1)) := by
  obtain ⟨eH, heH⟩ := exists_sorted_pairing (padded_card_eq hH)
  have hwH := padded_col_le_row hH eH heH
  have hcnt := mate_middle_counts_all hF hH h0F h0H hlastF hlastH hχ eF eH heF hwF heH hwH hm
    cF1 cFP cF1' cFP' cH1 cHP cH1' cHP' cFJ hrep hBX hBY
  have hcntU := mate_middle_counts_unit hF hH h0F h0H hlastF hlastH hχ eF eH heF hwF heH hwH hm
    cF1 cFP cF1' cFP' cH1 cHP cH1' cHP' cFJ (hrep 1) hBXu hBYu
  have c3 : IsCut LH (d + 1 + J) :=
    isCut_of_antiT LH (by omega) (by
      rw [show m + 1 - (d + 1 + J) = d + 1 + L + 1 by omega]; exact cHP')
  have c4 : IsCut LH (d + 1 + J + (L + 1)) :=
    isCut_of_antiT LH (by omega) (by
      rw [show m + 1 - (d + 1 + J + (L + 1)) = d + 1 by omega]; exact cH1')
  have hb1 := fun c => balanced_of_isCut heH hwH hH cH1 c
  have cHP2 : IsCut LH (d + 1 + (L + 1)) := by
    rw [show d + 1 + (L + 1) = d + 1 + L + 1 by omega]; exact cHP
  have hb2 := fun c => balanced_of_isCut heH hwH hH cHP2 c
  have hb3 := fun c => balanced_of_isCut heH hwH hH c3 c
  have hb4 := fun c => balanced_of_isCut heH hwH hH c4 c
  have hw1 : d + 1 + (L + 1) ≤ m + 1 := by omega
  have hw2 : d + 1 + J + (L + 1) ≤ m + 1 := by omega
  have hcountP : ∀ s : Lambda, Prime s →
      ((startsColor eH s).filter fun t => d + 1 ≤ t ∧ t < d + 1 + (L + 1)).card =
        ((startsColor eH s).filter fun t => d + 1 + J ≤ t ∧ t < d + 1 + J + (L + 1)).card := by
    intro s hs0
    obtain ⟨n, hn, h1, h2⟩ := hcnt s hs0
    have hturn := card_turn_window_any heH hwH hs0 (x₀ := d + 1 + J)
      (x₁ := d + 1 + J + (L + 1)) (by omega) (by omega)
      (fun c hc => hb3 c hc) (fun c hc => hb4 c hc)
    rw [show m + 1 - (d + 1 + J + (L + 1)) = d + 1 by omega,
      show m + 1 - (d + 1 + J) = d + 1 + (L + 1) by omega] at hturn
    rw [← hturn, show d + 1 + L + 1 = d + 1 + (L + 1) by omega] at *
    rw [h1, h2]
  have hcountU :
      ((startsColor eH 1).filter fun t => d + 1 ≤ t ∧ t < d + 1 + (L + 1)).card =
        ((startsColor eH 1).filter fun t => d + 1 + J ≤ t ∧ t < d + 1 + J + (L + 1)).card := by
    obtain ⟨n, hn, h1, h2⟩ := hcntU
    have hturn := card_turn_window_unit heH hwH (x₀ := d + 1 + J)
      (x₁ := d + 1 + J + (L + 1)) (by omega) (by omega)
      (fun c hc => hb3 c hc) (fun c hc => hb4 c hc)
    rw [show m + 1 - (d + 1 + J + (L + 1)) = d + 1 by omega,
      show m + 1 - (d + 1 + J) = d + 1 + (L + 1) by omega] at hturn
    rw [← hturn, show d + 1 + L + 1 = d + 1 + (L + 1) by omega] at *
    rw [h1, h2]
  have hrank : Matrix.trace (blk (projOp m LH jtSeries) (d + 1 + J) (d + 1 + J) (L + 1)) =
      Matrix.trace (blk (projOp m LH jtSeries) (d + 1) (d + 1) (L + 1)) := by
    have hcard := winSel_card_eq_of_counts eH heH hwH (a := d + 1) (a' := d + 1 + J) (w := L)
      hw1 hw2 hb1 hb2 hb3 hb4 hcountP hcountU
    rw [window_trace_card hH h0H hw2 c3 c4, window_trace_card hH h0H hw1 cH1 cHP2]
    exact congrArg (Nat.cast : ℕ → LambdaField) hcard.symm
  exact blk_trace_shift_eq_of_counts hH h0H hlastH eH heH hwH (a := d + 1) (a' := d + 1 + J)
    (w := L) hw1 hw2 cH1 cHP2 c3 c4 hcountP hrank

end SkewRestorationClock.Cell
