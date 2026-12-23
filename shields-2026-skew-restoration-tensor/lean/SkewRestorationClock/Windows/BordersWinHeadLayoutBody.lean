/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinHeadLayoutBody.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Windows.BordersWinHeadLayoutG
import SkewRestorationClock.Probes.FreeBetween

/-!
# `NonribbonHeadLayout` at the six pairs

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`) and `lem:private-return`: the covered and the free heads of the mate.

`nonribbonHeadLayout_iff_body`: `NonribbonHeadLayout` is, at every proper legal chart `χ` of pitch
`p` of a diagram `F` with a nonribbon outer and every connected `H` with `cellSchur H = cellSchur F`,
`HeadLayoutG H p χ.ω.width (span χ.D)`; the two statements are the same term (`Iff.rfl`).

`pairBody`: for a proper legal chart `⟨A, ω⟩` with nonribbon outer `A`, a profile `P` with
`ω ∘ A` a translate of `P.cells`, and a profile `Q` with the same Schur function, the hypotheses of
the body hold at `F = ω ∘ A`, `H = Q.cells`, and `HeadLayoutG Q.cells p ω.width (span A)` is the
conclusion.  `m6_body`, `n6_body`, `p3_body`, `q4_body`, `p4_body`, `p4Flip_body` give it at the
source chart of each of the six pairs.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Strip SkewRestorationClock.Cell

/-- **`NonribbonHeadLayout` is its body at every chart.** -/
theorem nonribbonHeadLayout_iff_body : NonribbonHeadLayout ↔
    ∀ n : ℕ, (∀ m < n, ThmPitchAt m) →
      ∀ (F : Diagram) (χ : Chart) (p : ℕ) (_ : IsProperLegalOfPitch χ p) (_ : χ.IsChartOf F),
        F.card = n → ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H →
          cellSchur H = cellSchur F → HeadLayoutG H p χ.ω.width (span χ.D) :=
  Iff.rfl

/-- A diagram with a diagonal of height other than one is not a ribbon. -/
theorem notRibbon_of_exists (D : Diagram) (h : ∃ k < span D, heightB D k ≠ 1) : ¬ IsRibbon D :=
  fun hr => by obtain ⟨k, hk, hne⟩ := h; exact hne (hr.2 k hk)

/-- **The hypotheses of the body at the source chart of a pair, and its conclusion.** -/
theorem pairBody {n : ℕ} {ω : MarkedInner} {p : ℕ} {A : Diagram} (P Q : Profile n)
    (hω : ω.IsLegal) (hp : ω.period = p) (hA : IsConnectedSkew A) (hcA : 2 ≤ A.card)
    (hcE : 2 ≤ ω.E.card) (hnr : ¬ IsRibbon A) (hP : ∃ v, ω.compose A = translate v P.cells)
    (hS : P.schur = Q.schur) (hL : HeadLayoutG Q.cells p ω.width (span A)) :
    ∃ (F : Diagram) (χ : Chart), IsProperLegalOfPitch χ p ∧ χ.IsChartOf F ∧ ¬ IsRibbon χ.D ∧
      IsConnectedSkew Q.cells ∧ cellSchur Q.cells = cellSchur F ∧
      HeadLayoutG Q.cells p χ.ω.width (span χ.D) := by
  obtain ⟨v, hv⟩ := hP
  refine ⟨ω.compose A, ⟨A, ω⟩, ⟨⟨hA, hcA, hcE, hω⟩, hp⟩, ⟨0, ?_⟩, hnr,
    Profile.isConnectedSkew_cells Q, ?_, hL⟩
  · show ω.compose A = SkewGluing.translate 0 (ω.compose A)
    rw [SkewGluing.translate_zero]
  · rw [hv, cellSchur_translate, cellSchur_cells, cellSchur_cells, hS]

theorem m6_body : ∃ (F : Diagram) (χ : Chart), IsProperLegalOfPitch χ 4 ∧ χ.IsChartOf F ∧
    ¬ IsRibbon χ.D ∧ IsConnectedSkew m6Mate.cells ∧ cellSchur m6Mate.cells = cellSchur F ∧
    HeadLayoutG m6Mate.cells 4 χ.ω.width (span χ.D) :=
  pairBody m6Src m6Mate markP4W1_legal markP4W1_period m6_outers.1 (by decide +kernel)
    (by decide +kernel) (notRibbon_of_exists _ (by decide +kernel)) m6Src_hv m6Schur
    (by rw [markP4W1_width, m6_outers.2.2.1]; exact m6_headLayout)

theorem n6_body : ∃ (F : Diagram) (χ : Chart), IsProperLegalOfPitch χ 4 ∧ χ.IsChartOf F ∧
    ¬ IsRibbon χ.D ∧ IsConnectedSkew n6Mate.cells ∧ cellSchur n6Mate.cells = cellSchur F ∧
    HeadLayoutG n6Mate.cells 4 χ.ω.width (span χ.D) :=
  pairBody n6Src n6Mate markP4W2_legal markP4W2_period m6_outers.1 (by decide +kernel)
    (by decide +kernel) (notRibbon_of_exists _ (by decide +kernel)) n6Src_hv n6Schur
    (by rw [markP4W2_width, m6_outers.2.2.1]; exact n6_headLayout)

theorem p3_body : ∃ (F : Diagram) (χ : Chart), IsProperLegalOfPitch χ 3 ∧ χ.IsChartOf F ∧
    ¬ IsRibbon χ.D ∧ IsConnectedSkew p3Mate.cells ∧ cellSchur p3Mate.cells = cellSchur F ∧
    HeadLayoutG p3Mate.cells 3 χ.ω.width (span χ.D) :=
  pairBody p3Src p3Mate markP3W1_legal markP3W1_period outers_connected.2.2.1
    (by decide +kernel) (by decide +kernel) (notRibbon_of_exists _ (by decide +kernel)) p3Src_hv p3Schur
    (by rw [markP3W1_width, outers_span.2.2.1]; exact p3_headLayout)

theorem q4_body : ∃ (F : Diagram) (χ : Chart), IsProperLegalOfPitch χ 4 ∧ χ.IsChartOf F ∧
    ¬ IsRibbon χ.D ∧ IsConnectedSkew q4Mate.cells ∧ cellSchur q4Mate.cells = cellSchur F ∧
    HeadLayoutG q4Mate.cells 4 χ.ω.width (span χ.D) :=
  pairBody q4Src q4Mate markP4W2_legal markP4W2_period outers_connected.1
    (by decide +kernel) (by decide +kernel) (notRibbon_of_exists _ (by decide +kernel)) q4Src_hv q4Schur
    (by rw [markP4W2_width, outers_span.1]; exact q4_headLayout)

theorem p4_body : ∃ (F : Diagram) (χ : Chart), IsProperLegalOfPitch χ 4 ∧ χ.IsChartOf F ∧
    ¬ IsRibbon χ.D ∧ IsConnectedSkew p4Mate.cells ∧ cellSchur p4Mate.cells = cellSchur F ∧
    HeadLayoutG p4Mate.cells 4 χ.ω.width (span χ.D) :=
  pairBody p4Src p4Mate p4Mark'_legal p4Mark'_period p4OuterS_connected
    (by decide +kernel) (by decide +kernel) (notRibbon_of_exists _ (by decide +kernel))
    ⟨0, by rw [SkewGluing.translate_zero]; exact p4Src_cells.symm⟩ p4Schur
    (by rw [p4Mark'_width, show span p4OuterS = 4 by decide +kernel]; exact p4_headLayout)

theorem p4Flip_body : ∃ (F : Diagram) (χ : Chart), IsProperLegalOfPitch χ 4 ∧ χ.IsChartOf F ∧
    ¬ IsRibbon χ.D ∧ IsConnectedSkew p4Src.cells ∧ cellSchur p4Src.cells = cellSchur F ∧
    HeadLayoutG p4Src.cells 4 χ.ω.width (span χ.D) :=
  pairBody p4Mate p4Src p4Mark'_legal p4Mark'_period p4OuterM_connected
    (by decide +kernel) (by decide +kernel) (notRibbon_of_exists _ (by decide +kernel))
    ⟨0, by rw [SkewGluing.translate_zero]; exact p4Mate_cells.symm⟩ p4Schur.symm
    (by rw [p4Mark'_width, show span p4OuterM = 4 by decide +kernel]; exact p4Flip_headLayout)

end SkewRestorationClock.Windows
