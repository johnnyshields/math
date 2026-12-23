/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2ThinCutsGiven.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.ThinCuts
import SkewRestorationClock.Grid.ThinHeights

/-!
# The cuts at a thin head for a given profile of the source

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:enter`): the twelve cuts at a thin head, for any profile of the source diagram.

`Grid.thin_cuts` produces some profile of the source.  A profile is determined by its cell diagram
up to translation (`SkewGluing.sigma_eq_of_translate_cells`), so the cuts hold for every profile
`PF` with `F = translate u PF.cells`: `thin_cuts_of_profile`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words

/-- **The twelve cuts of `lem:enter` at a thin head, for a given profile `PF` of the source.** -/
theorem thin_cuts_of_profile {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) {H : Diagram} (hH : IsConnectedSkew H) (hS : cellSchur H = cellSchur F)
    {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ) (hHeq : H = translate v PH.cells) {M' : ℕ}
    (hM' : span χ.D = M' + 1) {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < M' + 1) (hth : ThinAt χ.D j)
    (PF : Profile (r + 1)) (u : ℤ × ℤ) (hFeq : F = translate u PF.cells) :
    ∃ hm : Prof.span PF = Prof.span PH, PF.schur = PH.schur ∧
      ∀ d, (d = j * p ∨ d = j * p + (χ.ω.width + 1) ∨ d = (M' + 1 - j) * p ∨
          d = (M' + 1 - j) * p + (χ.ω.width + 1) ∨ d = χ.ω.width + 1) →
        IsCut (hm ▸ Prof.properPaddedInverse PF) d ∧
          IsCut (antiT (hm ▸ Prof.properPaddedInverse PF)) d ∧
          IsCut (Prof.properPaddedInverse PH) d ∧
          IsCut (antiT (Prof.properPaddedInverse PH)) d := by
  obtain ⟨PF', u', hm, hFeq', hSch, hcuts⟩ := thin_cuts hχ hF hH hS PH v hHeq hM' hj1 hjM hth
  have hid : (⟨r + 1, PF⟩ : AnyProfile) = ⟨r + 1, PF'⟩ :=
    sigma_eq_of_translate_cells (hFeq.symm.trans hFeq')
  have hPF : PF = PF' := eq_of_heq (Sigma.mk.inj_iff.mp hid).2
  subst hPF
  exact ⟨hm, hSch, hcuts⟩

end SkewRestorationClock.Grid
