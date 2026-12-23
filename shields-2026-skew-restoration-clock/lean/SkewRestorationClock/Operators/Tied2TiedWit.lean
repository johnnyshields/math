/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2InstSig
import SkewRestorationClock.Operators.Tied2CaseSplit

/-!
# `lem:tied` for a ribbon chart: all hypotheses hold at one instance

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "If both largest signatures are the same positive color of span `d`, the
internal support pairs are contained in the initial ones."

`ribbonSelIncl_tied_branch` states this for a ribbon chart: the outer is a ribbon (`hD`), the source is the
parent of a proper legal chart (`hchart`, `hF'`, `hFeq`), the mate has the same Schur function (`hS`, `hm`),
no internal head of the mate spans (`hnosp`, the standing hypothesis of the section), and the two source
reads carry a signature of the same positive span `d ≤ w` with equal corners (`TiedSig`, the same color).
The conclusion is the inclusion of the support pairs, in both readings, at every internal head.  No other
hypothesis enters: the heights of the source word at the signature are derived from the two cuts of
`ReadSig` (`source_heights_of_mate_cuts`).

`tied_witness_branch` applies it at `tiedChart` (the outer domino, an inner of period `4` and width `3`,
`M = 2`, `d = 1`, the mate equal to the source): every hypothesis is discharged by the instance, so the
statement is about a nonempty family.  The "largest" in the paper's hypothesis is not used by the Lean
statement, which is therefore the stronger one.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock SkewRestorationClock.Ribbon
  SkewRestorationClock.Words

theorem tied_witness_branch
    (hwz : 0 + (tiedChart.ω.width + 1) ≤ Prof.span tiedProfile + 1) :
    (∀ j, 1 ≤ j → j < 1 + 1 → ∀ hws : j * 4 + (tiedChart.ω.width + 1) ≤ Prof.span tiedProfile + 1,
        Incl tiedChart.ω.width (j * 4) hwz hws
          (Finset.univ.image (Prof.properCol tiedProfile))
          (Finset.univ.image (Prof.properRow tiedProfile))) ∧
      (∀ j, 1 ≤ j → j < 1 + 1 →
        ∀ hws : (1 + 1 - j) * 4 + (tiedChart.ω.width + 1) ≤ Prof.span tiedProfile + 1,
        Incl tiedChart.ω.width ((1 + 1 - j) * 4) hwz hws
          ((Finset.univ.image (Prof.properRow tiedProfile)).map Fin.revPerm.toEmbedding)
          ((Finset.univ.image (Prof.properCol tiedProfile)).map Fin.revPerm.toEmbedding)) := by
  have hw3 := tiedChart_numbers.2.1
  have hM2 := tiedChart_numbers.1
  have hb : 1 * 4 + (1 + 1) ≤ Prof.span tiedProfile + 1 := by rw [tiedProfile_span]; omega
  obtain ⟨hct, hctm⟩ := corner_ne_zero_of_span tiedProfile tiedProfile rfl rfl (p := 4) (t := 1)
    (d := 1) (by omega) hb tied_wct (tied_spanp hb) (tied_spanm hb)
  have hcor := mate_corner_eq_of_assoc tiedProfile tiedProfile rfl rfl (p := 4) (t := 1) (d := 1)
    (by omega) hb tied_wct hct hctm (fun P P' hs hs' _ _ => tied_hassoc P P' hs hs')
  exact ribbonSelIncl_tied_branch (χ := tiedChart) (p := 4) tiedChart_isProperLegalOfPitch
    tiedChart_isChartOf tiedChart_isRibbon tiedProfile tiedProfile (-2, 2) tiedChart_parent rfl rfl
    (M' := 1) (t := 1) (by rw [hM2]) hwz le_rfl (by rw [hM2]; omega)
    (fun t h1 h2 => by
      have : t = 1 := by rw [hM2] at h2; omega
      subst this
      exact tiedProfile_nosp _ hw3)
    ⟨1, by omega, by rw [hw3]; omega, ⟨tied_wct.1.2.1, hct⟩, ⟨tied_wct.1.2.2.2, hctm⟩, hcor⟩

end SkewRestorationClock.Operators
