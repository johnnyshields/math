/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/MateProfile.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.HeadPop
import SkewRestorationClock.Operators.ChartVaries

/-!
# The profile of a connected mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Introduction» (`thm:pitch`): every connected
Schur mate `H` of `F` is, up to translation, the cell diagram of a profile `PH` with the same number
of rows as `F` and `s_{PF} = s_{PH}` (`exists_mate_profile`); the varying labeled residues of `H`
are those of `PH.cells` (`diagramVariesSet_translate`).  `atMostTwoVary_mate` is
`atMostTwoVary_of_incl` for such a mate `H`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words

/-- **Every connected mate of `F` is a translate of the cells of a profile with the rows of `F`.** -/
theorem exists_mate_profile {F H : Diagram} {r : ℕ} (PF : Profile (r + 1)) (v : ℤ × ℤ)
    (hFeq : F = translate v PF.cells) (hH : IsConnectedSkew H) (hS : cellSchur H = cellSchur F) :
    ∃ (PH : Profile (r + 1)) (v' : ℤ × ℤ), H = translate v' PH.cells ∧ PF.schur = PH.schur := by
  obtain ⟨n, PH, v', hHeq⟩ := hH.exists_profile
  have hFc : IsConnectedSkew F := by
    rw [hFeq]; exact isConnectedSkew_translate v PF.isConnectedSkew_cells
  have hrows := numRows_eq_of_cellSchur_eq hH hFc hS
  rw [hHeq, numRows_translate_cells, hFeq, numRows_translate_cells] at hrows
  have hn : n = r + 1 := by omega
  subst hn
  refine ⟨PH, v', hHeq, ?_⟩
  rw [← cellSchur_cells, ← cellSchur_cells, ← cellSchur_translate v' PH.cells,
    ← cellSchur_translate v PF.cells, ← hHeq, ← hFeq, hS]

/-- **At most two labeled residues of every connected mate vary, from the head inclusions and the
rank.**  For a proper legal ribbon chart `F`, every connected Schur mate `H` has a profile `PH` such
that, if the rank equality and the head inclusions hold for `PH`, then `H` has at most two varying
labeled residues. -/
theorem atMostTwoVary_mate {F H : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) (hD : IsRibbon χ.D) {r : ℕ} (PF : Profile (r + 1)) (v : ℤ × ℤ)
    (hFeq : F = translate v PF.cells) (hH : IsConnectedSkew H) (hS : cellSchur H = cellSchur F)
    (hw2 : χ.ω.width + 2 ≤ p) {L M' : ℕ} (hL : p = χ.ω.width + 1 + L + 1)
    (hM' : span χ.D = M' + 1)
    (e : (Finset.univ.image (Prof.properCol PF)) ≃ (Finset.univ.image (Prof.properRow PF)))
    (he : ∀ c d : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
          ((e c : Fin (Prof.span PF + 1)) : ℕ) < ((e d : Fin (Prof.span PF + 1)) : ℕ))
    (hweak : ∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((e c : Fin (Prof.span PF + 1)) : ℕ)) :
    ∃ (PH : Profile (r + 1)) (v' : ℤ × ℤ), H = translate v' PH.cells ∧
      ((((Finset.range (L + 1)).filter fun x =>
          wordY PH.cells (χ.ω.width + 1 + M' * p + x) = 1).card =
        ((Finset.range (L + 1)).filter fun x => wordY PH.cells (χ.ω.width + 1 + x) = 1).card) →
      (∀ j, 1 ≤ j → j < M' + 1 →
        headSupp PH.cells p χ.ω.width j ⊆ headSupp PH.cells p χ.ω.width 0 ∧
          headSupp PH.cells p χ.ω.width (M' + 1) ⊆ headSupp PH.cells p χ.ω.width j) →
      (diagramVariesSet H p).card ≤ 2) := by
  obtain ⟨PH, v', hHeq, hPS⟩ := exists_mate_profile PF v hFeq hH hS
  refine ⟨PH, v', hHeq, fun hrank hincl => ?_⟩
  rw [hHeq, diagramVariesSet_translate PH.isConnectedSkew_cells]
  exact atMostTwoVary_of_incl hχ hF hD PF PH v hFeq hPS hw2 hL hM' e he hweak hrank hincl

end SkewRestorationClock.Ribbon
