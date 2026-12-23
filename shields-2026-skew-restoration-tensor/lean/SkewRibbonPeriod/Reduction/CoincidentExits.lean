-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/CoincidentExits.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/CoincidentExits.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/CoincidentExits.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Entry.Exit
import SkewRibbonPeriod.Reduction.ExitsAll
import SkewRibbonPeriod.Reduction.MixedCore

/-!
# The two coincident exits

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`; `prop:two-coincident`, `prop:one-coincident`).

`prop:two-coincident` splits on the copy count `μ` of `eq:two-coincident-counts`.  For `μ ≥ 2`,
`lem:mark-pair` supplies the line factor `D = D₁ ∘_∅ V_B` of the original source outer, and the
regrouping through the original mark with aligned reconstruction at the period `B p = A q`
excludes the comparison (`exit_of_decomp`, with `regroupOrd`: a positive coincident mark is
ordinary).  For `μ = 1` the source is in the frame of `lem:coincident-reader` with the
positive-clock equation, which the reader excludes.  `TwoCoincidentEntryStatement` names the
output of `lem:coincident-width` and `lem:mark-pair` in exactly these two branches.

`prop:one-coincident` is `one_coincident_exit` from `CoincidentEntryStatement` and the reader.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- **`lem:coincident-width` with `lem:mark-pair`, two coincident marks** (statement).  Either the
copy count is at least two and the original source outer splits as `D₁ ∘_∅ V_B` with `D₁` a proper
ribbon, `V_B` a `B`-cell line and `B p = A q`, `A, B ≥ 2`; or the copy count is one and the source
is in the frame of the reader with a clock equation of the original counterpart. -/
def TwoCoincidentEntryStatement : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ'), ¬ c.q ∣ c.p →
    markKind χ.ω = .coincident → markKind χ'.ω = .coincident →
    (∃ A B : ℕ, 2 ≤ A ∧ 2 ≤ B ∧ (B : ℤ) * χ.period = A * χ'.period ∧
      ((∃ (D₁ : Diagram) (v : ℤ × ℤ), IsConnectedSkew D₁ ∧ interior D₁ = ∅ ∧ 2 ≤ D₁.card ∧
        χ.D = translate v ((emptyMarkH (rowCells 0 (B : ℤ))).compose D₁)) ∨
      (∃ (D₁ : Diagram) (v : ℤ × ℤ), IsConnectedSkew D₁ ∧ interior D₁ = ∅ ∧ 2 ≤ D₁.card ∧
        χ.D = translate v ((emptyMarkH (antitranspose (rowCells 0 (B : ℤ)))).compose D₁)))) ∨
    ∃ (S : Diagram) (χS : Chart) (A B g u m j k L r : ℕ),
      ReaderData S χS A B g u m j k L r ∧ ClockEquation S B g r

/-- A positive coincident mark is ordinary. -/
theorem not_mixed_of_coincident {χ : Chart} (hχ : χ.IsProperLegal)
    (hk : markKind χ.ω = .coincident) : ¬ χ.ω.case.IsMixed :=
  not_mixed_of_ne_distinct hχ (by rw [hk]; decide)

theorem W_nonempty_of_coincident {ω : MarkedInner} (hk : markKind ω = .coincident) :
    ω.W.Nonempty := by
  by_contra h
  have hW : ω.W = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
  have : ω.width = 0 := by simp [MarkedInner.width, span, contents, hW]
  unfold markKind at hk
  rw [if_pos this] at hk
  cases hk

/-- **`prop:two-coincident`.** -/
theorem two_coincident_exit (hAR : AlignedReconstruction)
    (hEntry : TwoCoincidentEntryStatement) (hReader : CoincidentReaderStatement) :
    TwoCoincidentExit := by
  intro n F H χ χ' c hnd hk hk'
  rcases hEntry c hnd hk hk' with ⟨A, B, hA, hB, hper, hdec⟩ |
      ⟨S, χS, A, B, g, u, m, j, k, L, r, hD, hclk⟩
  · exact exit_of_decomp hAR outerIndependentMinimality c
      (regroupAt_of_ord regroupOrd c.minF.1.2.2.2 (W_nonempty_of_coincident hk)
        (not_mixed_of_coincident c.minF.1 hk)) hB hA hper hdec
  · exact hReader S χS A B g u m j k L r hD hclk

/-- **`prop:two-coincident`**, with the reader reduced to the synchronization of the words. -/
theorem two_coincident_exit_of_sync (hAR : AlignedReconstruction)
    (hEntry : TwoCoincidentEntryStatement) (hSync : ClockSynchronization) : TwoCoincidentExit :=
  two_coincident_exit hAR hEntry (coincidentReader_of_sync hSync)

/-- **`lem:one-coincident-entry`, after its outer reduction** (statement).  As
`CoincidentEntryStatement`, where a coincident fine mark comes with a line source outer and a ribbon
fine outer: those are supplied by `cor:nonline-outer-exit` and `prop:line-entry` (ii)
(`coincidentEntry_of_ribbon`). -/
def CoincidentEntryOfRibbon : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ'), ¬ c.q ∣ c.p →
    markKind χ.ω ≠ .empty → markKind χ'.ω ≠ .empty →
    (markKind χ.ω = .coincident ∨ markKind χ'.ω = .coincident) →
    ¬ (markKind χ.ω = .coincident ∧ markKind χ'.ω = .coincident) →
    (markKind χ'.ω = .coincident → IsLine χ.D ∧ interior χ'.D = ∅) →
    ∃ (S : Diagram) (χS : Chart) (A B g u m j k L r : ℕ),
      ReaderData S χS A B g u m j k L r ∧ ClockEquation S B g r

/-- The opening of the proof of `lem:one-coincident-entry`: on the finer coincident side,
`cor:nonline-outer-exit` removes a nonline distinct source and `prop:line-entry` (ii) makes the
coincident-side outer a ribbon. -/
theorem coincidentEntry_of_ribbon (hAR : AlignedReconstruction) (hM : MixedCoreChart)
    (hRM : RegroupMixed) (h : CoincidentEntryOfRibbon) : CoincidentEntryStatement := by
  intro n F H χ χ' c hnd he he' hcoin hnot
  refine h c hnd he he' hcoin hnot fun hk' => ?_
  have hk : markKind χ.ω = .distinct := by
    rcases markKind_cases χ.ω with h1 | h1 | h1
    · exact absurd h1 he
    · exact absurd ⟨h1, hk'⟩ hnot
    · exact h1
  have hD : IsLine χ.D := by
    by_contra hnl
    exact nonline_outer_exit_any hAR hM hRM c hnd hk hnl
  exact ⟨hD, line_entry_ii_all hM c hnd hk (by rw [hk']; decide) hD⟩

/-- **`thm:reduction`**, with every exit of `sec:reduction` and both coincident exits assembled
from their entry statements and the clock synchronization of `lem:coincident-reader`. -/
theorem reduction_of_entries (hAR : AlignedReconstruction) (hRC : RibbonClassification)
    (hRM : RegroupMixed) (hEmp : EmptyExit) (hZ1 : ZeroRemainderOneEmpty)
    (hZ2 : ZeroRemainderLines) (hTwo : TwoCoincidentEntryStatement)
    (hOne : CoincidentEntryOfRibbon) (hSync : ClockSynchronization)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') : HardDomain c :=
  reduction_of_exits hAR hRC mixedCoreChart hRM hEmp hZ1 hZ2
    (two_coincident_exit_of_sync hAR hTwo hSync)
    (one_coincident_exit_of_sync (coincidentEntry_of_ribbon hAR mixedCoreChart hRM hOne) hSync) c

end SkewRibbonPeriod
