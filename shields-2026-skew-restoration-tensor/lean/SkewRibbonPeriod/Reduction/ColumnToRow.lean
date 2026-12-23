-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/ColumnToRow.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/ColumnToRow.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/ColumnToRow.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.LineEntry
import SkewGluing.AntitransposeMixed

/-!
# A column-native chart read as a row-line action

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`, `prop:line-entry`): "read both natives as row-line actions, with all physical
gauges carried".

`column_to_row`: a proper legal chart `ρ` whose native is a column of at least two cells has a
proper legal chart `ρʳ` with a row native, the same period, outer `ρ.D` or its antitransposition,
and parent the antitransposition of the parent of `ρ`.  A nonempty mark is antitransposed; the
horizontal empty mark on a column is converted by the gauge
`shields-2026-skew-gluing.tex#eq:gluing-gauge`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

theorem column_to_row {ρ : Chart} (hρ : ρ.IsProperLegal) (hcol : IsColumnDiagram ρ.ω.E) :
    ∃ ρr : Chart, ρr.IsProperLegal ∧ ρr.parent = antitranspose ρ.parent ∧
      ρr.period = ρ.period ∧ IsRowDiagram ρr.ω.E ∧ SameUpToAT ρ.D ρr.D := by
  obtain ⟨hD, hDc, hEc, hω⟩ := hρ
  have hDne : ρ.D.Nonempty := hD.2.1
  have hrowE : IsRowDiagram (antitranspose ρ.ω.E) := isRowDiagram_antitranspose hcol
  have hATE2 : 2 ≤ (antitranspose ρ.ω.E).card := by rw [card_antitranspose]; exact hEc
  by_cases hW : ρ.ω.W.Nonempty
  · have hl : ρ.ω.IsLegalNonempty := ⟨hω, hW⟩
    have hanti := hl.anti.1
    refine ⟨⟨ρ.D, ρ.ω.anti⟩, ⟨hD, hDc, by change 2 ≤ (antitranspose ρ.ω.E).card; exact hATE2,
      hanti⟩, ?_, ?_, hrowE, Or.inl rfl⟩
    · exact (antitranspose_compose_of_isLegal hω hD).symm
    · change (ρ.ω.anti).period = ρ.ω.period
      exact period_anti ρ.ω
  · have hWe : ρ.ω.W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hW
    have hemp : ρ.ω.IsEmptyMark := by
      rcases hω.1.2 with h | h
      · exact h
      · exact (h.1.ne_empty hWe).elim
    have hωeq : ρ.ω = emptyMarkH ρ.ω.E := MarkedInner.eq_emptyMarkH hemp
    set E := ρ.ω.E with hEdef
    have hEc' : IsConnectedSkew E := hω.1.1
    have hEAT : IsConnectedSkew (antitranspose E) := isConnectedSkew_antitranspose hEc'
    have hlegal' : (emptyMarkH (antitranspose E)).IsLegal := emptyMarkH_isLegal hEAT
    have hATD : IsConnectedSkew (antitranspose ρ.D) := isConnectedSkew_antitranspose hD
    refine ⟨⟨antitranspose ρ.D, emptyMarkH (antitranspose E)⟩,
      ⟨hATD, by change 2 ≤ (antitranspose ρ.D).card; rw [card_antitranspose]; exact hDc,
        by change 2 ≤ (antitranspose E).card; exact hATE2, hlegal'⟩, ?_, ?_, ?_, Or.inr rfl⟩
    · -- parent
      change (emptyMarkH (antitranspose E)).compose (antitranspose ρ.D) =
        antitranspose (ρ.ω.compose ρ.D)
      have hc : ρ.ω.compose ρ.D = (emptyMarkH E).compose ρ.D :=
        congrArg (fun m => m.compose ρ.D) hωeq
      rw [hc]
      have h1 := compose_emptyMarks_antitranspose (D := antitranspose ρ.D)
        (hATD.2.1) (antitranspose E)
      rw [antitranspose_antitranspose] at h1
      rw [h1]
      have h2 := antitranspose_compose_of_isLegal (emptyMarkH_isLegal hEc') hD
      rw [h2, emptyMarkH_anti hEc']
    · -- period
      have hs1 := hω.1.span_eq
      have hs2 := (emptyMarkH_isLegal hEAT).1.span_eq
      have w1 : ρ.ω.width = 0 := by simp [width, span, contents, hWe]
      have w2 : (emptyMarkH (antitranspose E)).width = 0 := by
        simp [width, span, contents, emptyMarkH]
      have hsp : span (antitranspose E) = span E := span_antitranspose
      change (emptyMarkH (antitranspose E)).period = ρ.ω.period
      rw [w1] at hs1
      rw [w2] at hs2
      change ((span (antitranspose E) : ℕ) : ℤ) = _ at hs2
      rw [hsp] at hs2
      simp only [Nat.cast_zero, add_zero] at hs1 hs2
      rw [hs1] at hs2
      exact hs2.symm
    · exact hrowE

end SkewRibbonPeriod
