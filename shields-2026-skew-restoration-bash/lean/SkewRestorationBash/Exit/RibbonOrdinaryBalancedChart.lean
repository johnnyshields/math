/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymChart
import SkewRestorationBash.Exit.RibbonOrdinaryAsymOneTail

/-!
# The chart of the mate from calibration, pin words and private stationarity

The chart of the specified mate follows from three statements about its words, each of which a
sector of the ordinary case supplies in its own way: a calibration, a connected overlap \(U\) and
slots \((x,y)\) whose first and last windows delete one row and one column (the marked return of
the two true caps); the interior pin words against every calibrated overlap (the marked return at
the pins); and the stationarity of the private residues.  Nothing here depends on the bit inventory,
the number of tails or the position of the zero board.
-/

namespace SkewRestorationBash

open SkewGluing

/-- **The chart from the three word statements.**  The returned chart has the period of the source
and a nonempty mark. -/
theorem ordinary_chart_of_calibration_pin_private {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hH : IsConnectedSkew H) (hEq : cellSchur F = cellSchur H)
    (hcal : ∃ (U : Diagram) (x y : ℤ), IsConnectedSkew U ∧ span U = χ.ω.width ∧
      0 < x ∧ x ≤ χ.ω.width ∧ 0 ≤ y ∧ y < χ.ω.width ∧
      OrdinaryCapCalibratedWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y)
    (hpins : ∀ (U : Diagram) (x y : ℤ), IsConnectedSkew U → span U = χ.ω.width →
      OrdinaryCapCalibratedWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y →
      OrdinaryPinWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y)
    (hpriv : OrdinaryPrivateStationary H χ.ω.period.toNat χ.ω.width) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.ω.W.Nonempty ∧
      ψ.period = (χ.ω.period.toNat : ℤ) := by
  have hgrid := ordinary_one_tail_original_grid hχ hW hI hH hEq
  dsimp only at hgrid
  obtain ⟨hM, hw, hp, -, hN, -, -, hc, -⟩ := hgrid
  obtain ⟨U, x, y, hU, hUw, hx0, hxw, hy0, hyw, hlo, hhi⟩ := hcal
  obtain ⟨η, hη, hηH, hper, hWeq, -⟩ := ordinary_chart_of_cap_head_private_words hH hU hM hw hp hN
    hUw hc hx0 hxw hy0 hyw hlo hhi (hpins U x y hU hUw ⟨hlo, hhi⟩) hpriv
  refine ⟨η, hη, hηH, ?_, hper⟩
  rw [hWeq]
  exact hU.2.1.image _

end SkewRestorationBash
