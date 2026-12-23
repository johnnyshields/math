/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2InstFinal
import SkewRestorationClock.Operators.Tied2InclSig

/-!
# Non-vacuity of `lem_tied_chart_incl_sig`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`).

At the smallest tied instance (`tiedChart`, `tiedProfile`, `M = 2`, `p = 4`, `w = 3`, `t = 1`, `d = 1`,
mate equal to the source) the hypotheses of `lem_tied_chart_incl_sig` hold: the source heights at `5`, the
nonzero corners of the source windows (the corner of a window with the spanning selections is nonzero,
`corner_ne_zero_of_span`) and their equality (`mate_corner_eq_of_assoc`: profiles of span one are one
row).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock SkewRestorationClock.Ribbon
  SkewRestorationClock.Words

theorem tied_wct : WinCuts tiedProfile tiedProfile rfl (1 * 4) (1 * 4 + (1 + 1)) := by
  have h5 : heightB tiedProfile.cells 5 = 1 := tiedProfile_height
  have h3 : heightB tiedProfile.cells 3 = 1 := by decide +kernel
  have h7 : heightB tiedProfile.cells 7 = 1 := by decide +kernel
  refine winCuts_of_heights tiedProfile tiedProfile rfl rfl
    (Or.inr ⟨by omega, by rw [tiedProfile_span]; omega, h3, by rw [tiedProfile_span]; exact h7⟩)
    ⟨by omega, by rw [tiedProfile_span]; omega, h5, by rw [tiedProfile_span]; exact h5⟩

/-- **The hypotheses of `lem_tied_chart_incl_sig` hold at the smallest tied instance.** -/
theorem tied_instance_sig :
    ∃ CH IH : Finset (Fin (Prof.span tiedProfile + 1)),
      IsPaddedInverse (mulMat (Prof.span tiedProfile) jtSeries)
        (Prof.properPaddedInverse tiedProfile) CH IH := by
  have hw3 := tiedChart_numbers.2.1
  have hM2 := tiedChart_numbers.1
  have hb : 1 * 4 + (1 + 1) ≤ Prof.span tiedProfile + 1 := by rw [tiedProfile_span]; omega
  obtain ⟨hct, hctm⟩ := corner_ne_zero_of_span tiedProfile tiedProfile rfl rfl (p := 4) (t := 1)
    (d := 1) (by omega) hb tied_wct (tied_spanp hb) (tied_spanm hb)
  have hcor := mate_corner_eq_of_assoc tiedProfile tiedProfile rfl rfl (p := 4) (t := 1) (d := 1)
    (by omega) hb tied_wct hct hctm (fun P P' hs hs' _ _ => tied_hassoc P P' hs hs')
  obtain ⟨CH, IH, hH, -⟩ := lem_tied_chart_incl_sig (χ := tiedChart) (p := 4)
    tiedChart_isProperLegalOfPitch tiedChart_isChartOf tiedChart_isRibbon tiedProfile tiedProfile
    (-2, 2) tiedChart_parent rfl rfl (t := 1) (d := 1) le_rfl (by rw [hM2]; omega) (by omega)
    (by rw [hw3]; omega)
    (fun t h1 h2 => by
      have : t = 1 := by rw [hM2] at h2; omega
      subst this
      exact tiedProfile_nosp _ hw3)
    ⟨tiedProfile_height, by rw [tiedProfile_span]; exact tiedProfile_height⟩
    hct hctm hcor
  exact ⟨CH, IH, hH⟩

end SkewRestorationClock.Operators
