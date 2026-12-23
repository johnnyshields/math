/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairMarkChoice.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2PairTurned

/-!
# The fixed-mark choice gives the case-one window agreement of a mate or of its half-turn

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`lem:fixed-mark`, `lem:windows`).

`MateMarkChoice` says that a Schur mate `H` of a chart source has the windows of `χ.ω.E` or those of
`χ.ω.rotate.E`.  For a profile `PH` of the mate:

* `windowsAgree_rotate_iff`: `WindowsAgree p χ.ω.rotate.E PH.cells` is equivalent to
  `WindowsAgree p χ.ω.E PH.rotate.cells` (the two forms used by the free-action lemmas).
* `markChoice_profile`: from `MateMarkChoice`, `WindowsAgree p χ.ω.E PH.cells` (the hypothesis `hwinE` of
  the theorems on a chart source) or `WindowsAgree p χ.ω.E PH.rotate.cells`, the same hypothesis for the
  half-turned mate `PH.rotate`, whose boards are the turned boards (`properPaddedInverse_rotate`).  So the
  theorems of `lem:native-pair` apply to `PH` or to `PH.rotate`; in the second case their statements are
  statements on the turned boards of `PH`.  No hypothesis on both mates is needed.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing SkewRestorationClock.Operators SkewAreaInduction SkewRestorationClock.Windows

theorem windowsAgree_rotate_iff {p : ℕ} {χ : Chart} (hχ : χ.IsProperLegal) {r : ℕ}
    (PH : Profile (r + 1)) :
    WindowsAgree p χ.ω.rotate.E PH.cells ↔ WindowsAgree p χ.ω.E PH.rotate.cells := by
  have hEc : IsConnectedSkew χ.ω.E := (hχ.2.2.2).1.1
  have hEr : IsConnectedSkew χ.ω.rotate.E := isConnectedSkew_rotate hEc
  obtain ⟨c, hc⟩ : ∃ c, SkewGluing.rotate PH.cells = translate c PH.rotate.cells :=
    ⟨_, Windows.rotate_cells_eq PH⟩
  have hne := (isConnectedSkew_rotate PH.isConnectedSkew_cells).2.1
  have hne' := PH.rotate.isConnectedSkew_cells.2.1
  constructor
  · intro h
    have h1 := windowsAgree_rotate hEr PH.isConnectedSkew_cells h
    have h1' : WindowsAgree p χ.ω.E (SkewGluing.rotate PH.cells) := by
      change WindowsAgree p (SkewGluing.rotate (SkewGluing.rotate χ.ω.E)) _ at h1
      rwa [SkewGluing.rotate_rotate] at h1
    have h2 := Domino.windowsAgree_translate_right hne (-c) h1'
    rwa [hc, translate_translate_eq, neg_add_cancel, translate_zero] at h2
  · intro h
    have h1 : WindowsAgree p χ.ω.E (SkewGluing.rotate PH.cells) := by
      rw [hc]
      have := Domino.windowsAgree_translate_right hne' c h
      exact this
    have h2 := windowsAgree_rotate hEc (isConnectedSkew_rotate PH.isConnectedSkew_cells) h1
    rwa [SkewGluing.rotate_rotate] at h2

theorem markChoice_profile (hMC : MateMarkChoice) {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) (hD : ¬ Ribbon.IsRibbon χ.D)
    {r : ℕ} (PH : Profile (r + 1)) (hS : cellSchur PH.cells = cellSchur F) :
    WindowsAgree p χ.ω.E PH.cells ∨ WindowsAgree p χ.ω.E PH.rotate.cells := by
  rcases hMC F χ p hχ hF hD PH.cells PH.isConnectedSkew_cells hS with h | h
  · exact Or.inl h
  · exact Or.inr ((windowsAgree_rotate_iff hχ.1 PH).mp h)

end SkewRestorationClock.Compensation
