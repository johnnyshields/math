/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/Reduction.lean (reduction from at most two varying residues to the pitch theorem)
import SkewRestorationClock.Statements.Headline
import SkewRestorationClock.Words.Areas
import SkewGluing.Lines.Rows

/-!
# From at most two varying residues to `thm:pitch`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Introduction» (`thm:pitch`) and «The end
inclusions for ribbon outers» (`prop:ribbon-outer`, proof: "Hence all but two slots are fixed on
every head.  Use `lem:private-count`, `prop:two-slots`").

The analytic sections prove, for a connected Schur mate `H` of `F = D ∘_ω E`, that at most two
labeled residues of the closed words of `H` vary modulo the pitch (`AtMostTwoVary`).  The word
combinatorics of `sec:words` then gives the rest of `thm:pitch`: exactly two vary and `H` has a
proper legal chart of the same pitch and width with the stated spans and areas
(`thmPitch_of_atMostTwoVary`, from `Words.prop_two_slots`).  For ribbon outers this is
`PropRibbonOuter`; the analytic input is `AtMostTwoVaryRibbon`, whose proof (the lemmas of
`sec:heads` and `sec:ribbon-outer`) is not part of this module.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock

/-- A ribbon: a connected skew diagram all of whose diagonals are single cells (all heights `1`,
`eq:samples` samples are one). -/
def IsRibbon (D : Diagram) : Prop :=
  IsConnectedSkew D ∧ ∀ k, k < span D → Words.heightB D k = 1

/-- **The analytic input.**  For a proper legal chart `F = D ∘_ω E` of pitch `p` and every
connected Schur mate `H` of `F`, at most two labeled residues of the closed words of `H` vary
modulo `p`. -/
def AtMostTwoVary (P : Diagram → Prop) : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → P χ.D →
    ∀ H : Diagram, IsConnectedSkew H → cellSchur H = cellSchur F →
      (Words.diagramVariesSet H p).card ≤ 2

/-- `AtMostTwoVary` for ribbon outers: the analytic content of `prop:ribbon-outer`
(`prop:spanning`, the nonspanning arguments, `lem:private-count`, the empty-overlap case). -/
def AtMostTwoVaryRibbon : Prop := AtMostTwoVary IsRibbon

/-- **`prop:ribbon-outer`.**  If `D` is a ribbon, `thm:pitch` holds. -/
def PropRibbonOuter : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
    IsRibbon χ.D →
    ∀ H : Diagram, IsConnectedSkew H → cellSchur H = cellSchur F →
      (Words.diagramVariesSet H p).card = 2 ∧
      ∃ χ' : Chart, IsProperLegalOfPitch χ' p ∧ χ'.IsChartOf H ∧
        χ'.ω.width = χ.ω.width ∧ span χ'.D = span χ.D ∧ span χ'.ω.E = p + χ.ω.width ∧
        2 ≤ χ'.D.card ∧ χ'.D.card < F.card ∧ 2 ≤ χ'.ω.E.card ∧ χ'.ω.E.card < F.card

/-- **The word-combinatorial back end of `thm:pitch`.**  From at most two varying labeled residues
for the mates of `F` to the conclusion of `thm:pitch` (restricted to the outers satisfying
`P`). -/
theorem conclusion_of_atMostTwoVary {P : Diagram → Prop} (hP : AtMostTwoVary P)
    (F : Diagram) (χ : Chart) (p : ℕ) (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F)
    (hD : P χ.D) (H : Diagram) (hH : IsConnectedSkew H) (hS : cellSchur H = cellSchur F) :
    (Words.diagramVariesSet H p).card = 2 ∧
      ∃ χ' : Chart, IsProperLegalOfPitch χ' p ∧ χ'.IsChartOf H ∧
        χ'.ω.width = χ.ω.width ∧ span χ'.D = span χ.D ∧ span χ'.ω.E = p + χ.ω.width ∧
        2 ≤ χ'.D.card ∧ χ'.D.card < F.card ∧ 2 ≤ χ'.ω.E.card ∧ χ'.ω.E.card < F.card := by
  obtain ⟨hspan, -, hM, hp, hw⟩ := hχ.span_data hF
  have hFc : IsConnectedSkew F := by
    obtain ⟨t, rfl⟩ := hF
    exact isConnectedSkew_translate t (hχ.1.2.2.2.isConnectedSkew_compose hχ.1.1)
  have hspH : span H = span χ.D * p + χ.ω.width := by
    rw [← hspan]; exact span_eq_of_cellSchur_eq hH hFc hS
  have hcard : H.card = F.card := card_eq_of_cellSchur_eq hFc hH.1 hS
  have hV := hP F χ p hχ hF hD H hH hS
  obtain ⟨⟨hc2, -, -, -⟩, χ', h1, h2, h3, h4, f1, f2, -, -, f3, f4, -, -, -⟩ :=
    Words.prop_two_slots hH hp hM hw hspH hV
  refine ⟨hc2, χ', ⟨h1, h3⟩, h2, h4, f1, f2, h1.2.1, ?_, h1.2.2.1, ?_⟩
  · rw [← hcard]; exact f3
  · rw [← hcard]; exact f4

/-- **`thm:pitch` from at most two varying residues.** -/
theorem thmPitch_of_atMostTwoVary (hP : AtMostTwoVary fun _ => True) : ThmPitch :=
  fun F χ p hχ hF H hH hS =>
    conclusion_of_atMostTwoVary hP F χ p hχ hF trivial H hH hS

/-- **`prop:ribbon-outer` from its analytic input.** -/
theorem propRibbonOuter_of_atMostTwoVary (hP : AtMostTwoVaryRibbon) : PropRibbonOuter :=
  fun F χ p hχ hF hD H hH hS => conclusion_of_atMostTwoVary hP F χ p hχ hF hD H hH hS

/-- `thm:pitch` from the ribbon case and the case of a nonribbon outer. -/
theorem thmPitch_of_ribbon_and_nonribbon (hR : AtMostTwoVary IsRibbon)
    (hN : AtMostTwoVary fun D => ¬ IsRibbon D) : ThmPitch :=
  fun F χ p hχ hF H hH hS => by
    by_cases hD : IsRibbon χ.D
    · exact conclusion_of_atMostTwoVary hR F χ p hχ hF hD H hH hS
    · exact conclusion_of_atMostTwoVary hN F χ p hχ hF hD H hH hS

end SkewRestorationClock.Ribbon
