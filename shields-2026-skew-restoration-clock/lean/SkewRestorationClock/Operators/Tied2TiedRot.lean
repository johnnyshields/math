/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2TiedWit
import SkewRestorationClock.Operators.Tied2RotCast

/-!
# `lem:tied` for a ribbon chart with a mate different from the source

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): `tied_rot_witness_branch` applies `ribbonSelIncl_tied_branch` at `tiedChart`
with the source `tiedProfile` and the mate `tiedProfile.rotate` (the half-turn: the same Schur function
and the same span, a different profile).  The proper board of the mate is the turned board of the source
(`properPaddedInverse_rotate`), so the corners of the end windows are those of the source in the opposite
readings.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock SkewRestorationClock.Ribbon
  SkewRestorationClock.Words

theorem tied_rot_witness_branch
    (hwz : 0 + (tiedChart.ω.width + 1) ≤ Prof.span tiedProfile.rotate + 1) :
    (∀ j, 1 ≤ j → j < 1 + 1 →
        ∀ hws : j * 4 + (tiedChart.ω.width + 1) ≤ Prof.span tiedProfile.rotate + 1,
        Incl tiedChart.ω.width (j * 4) hwz hws
          (Finset.univ.image (Prof.properCol tiedProfile.rotate))
          (Finset.univ.image (Prof.properRow tiedProfile.rotate))) ∧
      (∀ j, 1 ≤ j → j < 1 + 1 →
        ∀ hws : (1 + 1 - j) * 4 + (tiedChart.ω.width + 1) ≤ Prof.span tiedProfile.rotate + 1,
        Incl tiedChart.ω.width ((1 + 1 - j) * 4) hwz hws
          ((Finset.univ.image (Prof.properRow tiedProfile.rotate)).map Fin.revPerm.toEmbedding)
          ((Finset.univ.image (Prof.properCol tiedProfile.rotate)).map Fin.revPerm.toEmbedding)) := by
  have hw3 := tiedChart_numbers.2.1
  have hM2 := tiedChart_numbers.1
  have hm : Prof.span tiedProfile.rotate = Prof.span tiedProfile :=
    SkewRestorationClock.Domino.span_rotate_eq tiedProfile
  have hb : 1 * 4 + (1 + 1) ≤ Prof.span tiedProfile + 1 := by rw [tiedProfile_span]; omega
  obtain ⟨hct, hctm⟩ := corner_ne_zero_of_span tiedProfile tiedProfile rfl rfl (p := 4) (t := 1)
    (d := 1) (by omega) hb tied_wct (tied_spanp hb) (tied_spanm hb)
  have hcor := mate_corner_eq_of_assoc tiedProfile tiedProfile rfl rfl (p := 4) (t := 1) (d := 1)
    (by omega) hb tied_wct hct hctm (fun P P' hs hs' _ _ => tied_hassoc P P' hs hs')
  exact ribbonSelIncl_tied_branch (χ := tiedChart) (p := 4) tiedChart_isProperLegalOfPitch
    tiedChart_isChartOf tiedChart_isRibbon tiedProfile tiedProfile.rotate (-2, 2) tiedChart_parent
    (Profile.schur_rotate tiedProfile).symm hm
    (M' := 1) (t := 1) (by rw [hM2]) hwz le_rfl (by rw [hM2]; omega)
    (fun t h1 h2 => by
      have : t = 1 := by rw [hM2] at h2; omega
      subst this
      rw [hw3]
      have h := tiedProfile_nosp 3 rfl
      refine ⟨?_, ?_⟩
      · rw [blk_cast hm, blk_rot]; exact h.2
      · rw [antiT_cast hm, blk_cast hm, blk_rot_anti]; exact h.1)
    ⟨1, by omega, by rw [hw3]; omega, ⟨tied_wct.1.2.1, hct⟩, ⟨tied_wct.1.2.2.2, hctm⟩, hcor⟩

end SkewRestorationClock.Operators
