-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/LineEntry.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/LineEntry.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/LineEntry.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.RowAxis
import SkewRibbonPeriod.Reduction.CoreChartCases

/-!
# `prop:line-entry` (i): a line source outer gives a line competing outer

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`, `prop:line-entry`(i)).

`isLine_of_sameFn`: a connected diagram with the Schur function of a line, or its image under `ι`,
is a line.  `line_entry_i_terminal_row`: at a terminal pair with row natives, a line outer on one
side gives a line outer on the other.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

theorem isLine_translate {D : Diagram} (t : ℤ × ℤ) (h : IsLine D) : IsLine (translate t D) := by
  rcases h with ⟨r, hr⟩ | ⟨c, hc⟩
  · refine Or.inl ⟨r + t.1, fun x hx => ?_⟩
    have := hr _ (mem_translate.mp hx)
    simp only [Prod.fst_sub] at this
    omega
  · refine Or.inr ⟨c + t.2, fun x hx => ?_⟩
    have := hc _ (mem_translate.mp hx)
    simp only [Prod.snd_sub] at this
    omega

theorem isLine_antitranspose {D : Diagram} (h : IsLine D) : IsLine (antitranspose D) := by
  rcases h with ⟨r, hr⟩ | ⟨c, hc⟩
  · refine Or.inr ⟨-r, fun x hx => ?_⟩
    have := hr _ (mem_antitranspose'.mp hx)
    simp only [atVec] at this
    omega
  · refine Or.inl ⟨-c, fun x hx => ?_⟩
    have := hc _ (mem_antitranspose'.mp hx)
    simp only [atVec] at this
    omega

theorem isLine_of_sameFn {D D' : Diagram} (hD : IsConnectedSkew D) (hD' : IsConnectedSkew D')
    (h : SameFnUpToAT D D') (hl : IsLine D) : IsLine D' := by
  rcases h with h | h
  · obtain ⟨t, ht⟩ := eq_translate_of_cellSchur_eq_of_isLine hD hl hD'.1 h
    rw [ht]; exact isLine_translate t hl
  · have h' : cellSchur D' = cellSchur (antitranspose D) := by
      rw [h, cellSchur_antitranspose]
    obtain ⟨t, ht⟩ := eq_translate_of_cellSchur_eq_of_isLine (isConnectedSkew_antitranspose hD)
      (isLine_antitranspose hl) hD'.1 h'
    rw [ht]; exact isLine_translate t (isLine_antitranspose hl)

theorem SameFnUpToAT.symm' {D D' : Diagram} (h : SameFnUpToAT D D') : SameFnUpToAT D' D := by
  rcases h with h | h
  · exact Or.inl h.symm
  · refine Or.inr ?_
    rw [h, schurInvolution_involutive]

/-- **`prop:line-entry` (i), terminal row-line actions.** -/
theorem line_entry_i_terminal_row {ρ ρ' : Chart} {Ft Ht : Diagram} (hρ : ρ.IsProperLegal)
    (hρ' : ρ'.IsProperLegal) (hF : ρ.IsChartOf Ft) (hH : ρ'.IsChartOf Ht)
    (hs : cellSchur Ft = cellSchur Ht) (hr : IsRowDiagram ρ.ω.E) (hr' : IsRowDiagram ρ'.ω.E)
    (hnd : ¬ ρ'.period.toNat ∣ ρ.period.toNat) (hD : IsLine ρ.D) : IsLine ρ'.D := by
  rcases hD with hrow | hcol
  · exact Or.inl (terminal_row_outer_row hρ hρ' hF hH hs hr hr' hrow)
  · exact absurd (terminal_row_outer_column hρ hρ' hF hH hs hr hr' hcol) hnd

end SkewRibbonPeriod
