/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Domino.ThinUnit
import SkewRestorationClock.Operators.Tied2SigS
import SkewRestorationClock.Operators.UniqueEndSpanBoard

/-!
# The first rows of the mate heads from the source, at a cut window

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`, `d = 0`).

`unitWindowData_of_noPosSig`: at a window `s` with cuts at `s`, `s + w + 1` and `w + 1` on the
source board and its half-turn, when neither read of the source has a positive signature at the window
(`¬ HasPosSig`), the first rows of the head boards of the mate at the window vanish off the corner
in both readings (`row0_vanish_of_noPosSig` for the source, `mate_row0_vanish` for the mate).  So
`UnitWindowData` for the mate reduces to the agreement of the unit start indicators at the local
positions \(x \ge 1\).  No chart and no ribbon hypothesis enters: only the four boards, the cuts and
the common value of `χ`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words PowerSeries
  SkewRestorationClock

/-- **The first rows of the mate heads at a window without a positive source signature.** -/
theorem unit_rows_of_noPosSig {m w s : ℕ}
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hws : s + (w + 1) ≤ m + 1) (hs1 : 1 ≤ s)
    (cF1 : IsCut LF s) (cF2 : IsCut LF (s + (w + 1))) (cF0 : IsCut LF (w + 1))
    (cG1 : IsCut (antiT LF) s) (cG2 : IsCut (antiT LF) (s + (w + 1)))
    (cG0 : IsCut (antiT LF) (w + 1))
    (hno : ¬ HasPosSig LF s w ∧ ¬ HasPosSig (antiT LF) s w)
    (e : CH ≃ IH)
    (he : ∀ c d : CH, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : CH, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (cH1 : IsCut LH s) (cH2 : IsCut LH (s + (w + 1)))
    (cK1 : IsCut (antiT LH) s) (cK2 : IsCut (antiT LH) (s + (w + 1))) :
    (∀ y : Fin (w + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow he hweak hH hws cH1 cH2).L 0 y = 0) ∧
    (∀ y : Fin (w + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak)
        (board_antiT hH h0H hlastH).1 hws cK1 cK2).L 0 y = 0) := by
  obtain ⟨eF, heF⟩ := exists_sorted_pairing (padded_card_eq hF)
  have hwF := padded_col_le_row hF eF heF
  obtain ⟨-, t0'⟩ := isCut_transfer hF hH h0F h0H hlastF hlastH hχ cF0 cG0
  obtain ⟨t0, -⟩ := isCut_transfer hF hH h0F h0H hlastF hlastH hχ cF0 cG0
  obtain ⟨hF2, h0F2, hlF2⟩ := board_antiT hF h0F hlastF
  have r1 := row0_vanish_of_noPosSig heF hwF hF cF1 cF2 hno.1
  have r2 := row0_vanish_of_noPosSig (turnPair_mono eF heF) (turnPair_weak eF hwF) hF2 cG1 cG2
    hno.2
  exact mate_row0_vanish (d := 0) he hweak hH h0H hlastH heF hwF hF h0F hlastF hχ hws hs1 cH1 cH2
    cK1 cK2 cF1 cF2 cG1 cG2 t0 t0' cF0 cG0 (exists_variation m) (fun y hy => r1 y (by omega))
    (fun y hy => r2 y (by omega))

/-- **`UnitWindowData` from the absence of a positive source signature and the unit indicators.**
For the mate board `(LH, CH, IH)` at a window `s` with the cuts of the source board and its
half-turn, when neither read of the source has a positive signature at the window, the first-row
conditions of `UnitWindowData` hold, and `UnitWindowData` is the agreement of the unit start
indicators of the plain reading at the windows `0` and `s` for the local positions \(x \ge 1\). -/
theorem unitWindowData_of_noPosSig {m w s : ℕ}
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hws : s + (w + 1) ≤ m + 1) (hs1 : 1 ≤ s)
    (cF1 : IsCut LF s) (cF2 : IsCut LF (s + (w + 1))) (cF0 : IsCut LF (w + 1))
    (cG1 : IsCut (antiT LF) s) (cG2 : IsCut (antiT LF) (s + (w + 1)))
    (cG0 : IsCut (antiT LF) (w + 1))
    (hno : ¬ HasPosSig LF s w ∧ ¬ HasPosSig (antiT LF) s w)
    (hunit : ∀ (e : CH ≃ IH)
      (_ : ∀ c d : CH, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
        ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
      (_ : ∀ c : CH, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)),
      ∀ x, 1 ≤ x → x ≤ w → (s + x ∈ startsColor e 1 ↔ 0 + x ∈ startsColor e 1)) :
    UnitWindowData LH CH IH s w := by
  intro e he hweak hL h0 hlast hws' cH1 cH2 cK1 cK2
  obtain ⟨r1, r2⟩ := unit_rows_of_noPosSig hF hH h0F h0H hlastF hlastH hχ hws hs1 cF1 cF2 cF0 cG1
    cG2 cG0 hno e he hweak cH1 cH2 cK1 cK2
  exact ⟨r1, r2, hunit e he hweak⟩

end SkewRestorationClock.Ribbon
