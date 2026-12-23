/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AllEastTurnedDefect
import SkewRestorationBash.Exit.GapBoardRowsSubset

/-!
# The cap row words sit inside the interior row words, in both readings

If the first-row-removed defect of the forward reading is zero, so is that of the turned reading,
and in each reading every positive row flag of the first window is a row flag of the window at the
first pin.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction

/-- **The cap row words are interior row words, in both readings.** -/
theorem all_east_cap_rows_both {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hAE : OneTailAllEast χ) (hM3 : 2 ≤ span χ.D)
    (hE : dropFirstRow (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat
        χ.ω.width 1 - oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat
        χ.ω.width 0) = 0) :
    ∀ (σ : Bool) (x : ℕ), 1 ≤ x → x ≤ χ.ω.width →
      Xw (oneTailOriginalRead H hH hNH σ).diagram (x : ℤ) = 1 →
        Xw (oneTailOriginalRead H hH hNH σ).diagram ((1 * χ.ω.period.toNat + x : ℕ) : ℤ) = 1 := by
  obtain ⟨hM, hw, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hturn := all_east_turned_defect_neg hχ hW hHH hI hph hshort hF hNF hH hs hNH hAE hM3
  intro σ
  cases σ
  · exact cap_rows_in_first_pin hH (oneTailOriginalRead H hH hNH false).top hN hwp (by omega) cH hE
  · have hE' : dropFirstRow (oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat
        χ.ω.width 1 - oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat
        χ.ω.width 0) = 0 := by rw [hturn, hE, neg_zero]
    exact cap_rows_in_first_pin (isConnectedSkew_rotate hH)
      (oneTailOriginalRead H hH hNH true).top hN hwp (by omega) cHr hE'

end SkewRestorationBash
