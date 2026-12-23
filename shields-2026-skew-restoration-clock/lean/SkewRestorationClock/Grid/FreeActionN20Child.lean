/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.FreeActionN20Nesting
import SkewRestorationClock.Cell.Pair20MateGram
import SkewRestorationClock.Probes.N20Setting
import SkewRestorationClock.Grid.NormalProfiles

/-!
# The terminal child at the `N = 20` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, `a = t = 1`).

At the pair `pairSrc`, `pairMate` (`p = 3`, `w = 2`, `t = 1`) the first occurrence of the prime
`pairF` of span `5` in the mate is the cell `pairMark' ∘ cellD` (`n20_pairCell_cells`).  Every
hypothesis of `cellChild'` is discharged there: `n20_terminalChild` is a `StripEnd` for the cell
over the row strip of span `2`, so the terminal child of `lem:free-action` at `a = t = 1` exists as
data, which is not the case for `TermData` (`n20_child_not_termData`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Strip SkewRestorationClock.Probes
  SkewRestorationClock.Cell PowerSeries Matrix

theorem n20_pairCell_cells : ∃ v, pairCell.cells = translate v (pairMark'.compose cellD) := by
  obtain ⟨S, hocc⟩ := pair_setting_largeAreOccurrences
  obtain ⟨hr, h1, -⟩ := pr_occ S hocc
  obtain ⟨-, -, -, -, hw1, -⟩ := pr_facts
  obtain ⟨v₀, hv₀⟩ := pr_chart S (k := 0) (a0 := 6) S.O₂.r_pos h1 hw1
  refine ⟨v₀, ?_⟩
  have he : S.O₂.e 0 = 11 := by
    have := S.O₂.e_eq 0 S.O₂.r_pos
    rw [zero_add] at this
    omega
  have key : ∀ a b (hc : IsPosComp (profRows pairMate, profCols pairMate) a b), a = 6 → b = 11 →
      (compProfile hc).cells = pairCell.cells := by
    rintro a b hc rfl rfl; rfl
  have hcell : S.cellOf (0 + 1) = (compProfile (S.O₂.flags.comp 0 S.O₂.r_pos)).cells := by
    simp [Windows.Setting.cellOf, S.O₂.r_pos]
  rw [hcell] at hv₀
  rw [← hv₀]
  exact (key _ _ _ h1 he).symm

theorem n20_pairCell_pos : 0 < (compSet (profCols pairMate) 6 11).card - 1 := by decide +kernel

/-- **The terminal child exists at the `N = 20` pair.**  A `StripEnd` of the prime `pairF` for the
cell `cellD` of the mark `pairMark'` over the row strip of span `2` at the head `a = span cellD = 1 = t`,
with the signal `diagU (pairMark' ∘ cellD)`.  Every hypothesis of `StripEnd.ofTerminal'` is a theorem. -/
theorem n20_terminalChild :
    ∃ (E : StripEnd pairF 3 (span cellD)), E.ω = pairMark' ∧ E.A = cellD ∧ E.R = n20Strip := by
  obtain ⟨S, hocc⟩ := pair_setting_largeAreOccurrences
  have hf : Prime pairF := S.hf
  obtain ⟨c, r, hfe, hc, hcS, hr⟩ := prime_form_of_profileOcc S.O₂ S.hs S.hd
  have hSp : (((11 - 6 : ℕ)).toPNat' : ℕ) = Prof.span (cellProfile (pairMark'.compose cellD)).2 := by
    rw [n20_span_cell]; decide
  have hSf : ((11 - 6 : ℕ)).toPNat' ∈ pairF.vars := S.top_mem
  obtain ⟨v, hv⟩ := n20_pairCell_cells
  have hφ := hφ_of_component n20_pairCell_pos pairCell hv (fpr := pairF) hfe hc hcS hr
    pairCell_schur (by
      rw [show SkewGluing.span pairCell.cells = Prof.span pairCell from Prof.span_cells,
        pairCell_span]; decide) hSf
  obtain ⟨s0, t0, hph0⟩ := MarkedInner.IsLegal.exists_hasPhases pairMark'_legal
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts pairMark'_legal hph0
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  obtain ⟨hSm, cs, r', hrS, hcs, hr', hC, hI⟩ := n20_nesting
  have hcut : IsCut (bdL (pairMark'.compose n20Strip))
      (Prof.span (cellProfile (pairMark'.compose cellD)).2 + 1) := by
    have := (strip_cuts pairMark'_legal pairMark'_period (by norm_num)
      (rowOuter_connected 2 (by norm_num)) (span_rowOuter 2 (by norm_num))
      (fun i hi _ => wordY_rowOuter 2 (by norm_num) i hi) (a := 1) (by norm_num)
      (by norm_num)).2
    rwa [show 1 * 3 + (pairMark'.width + 1) = Prof.span (cellProfile (pairMark'.compose cellD)).2 + 1
      by rw [n20_span_cell, pairMark'_width]] at this
  exact ⟨StripEnd.ofTerminal' hf pairMark'_legal pairMark'_period (by norm_num) hph0 cellD_connected
    (rowOuter_connected 2 (by norm_num)) (span_rowOuter 2 (by norm_num))
    (fun i hi _ => wordY_rowOuter 2 (by norm_num) i hi) (by rw [cellD_span]; norm_num)
    (by rw [cellD_span]) ((11 - 6 : ℕ).toPNat') hSp hSf hcut hSm hrS hcs hr' hC hI hφ,
    rfl, rfl, rfl⟩

theorem n20_pairCellRot_cells :
    ∃ v, pairCell.rotate.cells = translate v (pairMark'.rotate.compose (rotate cellD)) := by
  obtain ⟨v, hv⟩ := n20_pairCell_cells
  refine ⟨((((compSet (profCols pairMate) 6 11).card - 1 : ℕ) : ℤ),
    pairCell.xi 0 + (((compSet (profCols pairMate) 6 11).card - 1 : ℕ) : ℤ) - 1) + -v, ?_⟩
  rw [Profile.cells_rotate, hv, SkewGluing.rotate_translate_eq, SkewGluing.translate_translate,
    ← MarkedInner.rotate_compose cellD_connected.2.1 pairMark']

set_option maxHeartbeats 1000000 in
/-- **The half-turned terminal child exists at the `N = 20` pair**: the child of `lem:free-action` has
`E.ω = ω_K^*`, `E.A = A_K^*`. -/
theorem n20_terminalChild_rot :
    ∃ (E : StripEnd pairF 3 (span (rotate cellD))),
      E.ω = pairMark'.rotate ∧ E.A = rotate cellD ∧ E.R = n20Strip := by
  obtain ⟨S, hocc⟩ := pair_setting_largeAreOccurrences
  have hf : Prime pairF := S.hf
  obtain ⟨c, r, hfe, hc, hcS, hr⟩ := prime_form_of_profileOcc S.O₂ S.hs S.hd
  have hωr := MarkedInner.isLegal_rotate pairMark'_legal
  have hpr : pairMark'.rotate.period = ((3 : ℕ) : ℤ) :=
    (MarkedInner.period_rotate _).trans pairMark'_period
  have hAr := SkewGluing.isConnectedSkew_rotate cellD_connected
  have hSp : (((11 - 6 : ℕ)).toPNat' : ℕ) =
      Prof.span (cellProfile (pairMark'.rotate.compose (rotate cellD))).2 := by
    rw [n20_span_cell_rot]; decide
  have hSf : ((11 - 6 : ℕ)).toPNat' ∈ pairF.vars := S.top_mem
  obtain ⟨v, hv⟩ := n20_pairCellRot_cells
  have hφ := hφ_of_component (n := (compSet (profCols pairMate) 6 11).card - 1) n20_pairCell_pos
    pairCell.rotate hv (fpr := pairF) hfe hc hcS hr
    (by rw [Profile.schur_rotate]; exact pairCell_schur) (by
      rw [show SkewGluing.span pairCell.rotate.cells = Prof.span pairCell.rotate from Prof.span_cells,
        Domino.span_rotate_eq, pairCell_span]; decide) hSf
  obtain ⟨s0, t0, hph0⟩ := MarkedInner.IsLegal.exists_hasPhases hωr
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hωr hph0
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  obtain ⟨hSm, cs, r', hrS, hcs, hr', hC, hI⟩ := n20_nesting_rot
  have hcut : IsCut (bdL (pairMark'.rotate.compose n20Strip))
      (Prof.span (cellProfile (pairMark'.rotate.compose (rotate cellD))).2 + 1) := by
    have := (strip_cuts hωr hpr (by norm_num)
      (rowOuter_connected 2 (by norm_num)) (span_rowOuter 2 (by norm_num))
      (fun i hi _ => wordY_rowOuter 2 (by norm_num) i hi) (a := 1) (by norm_num)
      (by norm_num)).2
    rwa [show 1 * 3 + (pairMark'.rotate.width + 1) =
      Prof.span (cellProfile (pairMark'.rotate.compose (rotate cellD))).2 + 1
      by rw [n20_span_cell_rot, MarkedInner.width_rotate, pairMark'_width]] at this
  exact ⟨StripEnd.ofTerminal' hf hωr hpr (by norm_num) hph0 hAr
    (rowOuter_connected 2 (by norm_num)) (span_rowOuter 2 (by norm_num))
    (fun i hi _ => wordY_rowOuter 2 (by norm_num) i hi)
    (by rw [SkewGluing.span_rotate, cellD_span]; norm_num)
    (by rw [SkewGluing.span_rotate, cellD_span])
    ((11 - 6 : ℕ).toPNat') hSp hSf hcut hSm hrS hcs hr' hC hI hφ, rfl, rfl, rfl⟩

end SkewRestorationClock.Grid
