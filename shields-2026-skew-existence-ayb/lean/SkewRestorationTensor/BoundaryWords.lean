/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/BoundaryWords.lean (cited tensor)
import SkewRestorationClock.Words.PropTwoSlots

/-!
# Boundary words and varying slots

The two-slot recognition argument for `subsec:copies`, including the chart,
its sampled heights (`eq:height`), its inner words, and its ports.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Words

/-- At most two varying labeled residues force two descending slots and four unit heights. -/
theorem two_slots_boundary {B : Diagram} {p M w : ℕ}
    (hB : IsConnectedSkew B) (hp : 2 ≤ p) (hM : 2 ≤ M) (hw : w < p)
    (hN : span B = M * p + w) (hV : (diagramVariesSet B p).card ≤ 2) :
    (diagramVariesSet B p).card = 2 ∧
    (∀ v ∈ diagramVariesSet B p, v.2 ≤ w ∧
      support (wordX B) (wordY B) v.1 v.2 = 1 ∧
      support (wordX B) (wordY B) v.1 (M * p + v.2) = 0) ∧
    heightB B w = 1 ∧ heightB B (M * p - 1) = 1 ∧
    heightB B (p - 1) = 1 ∧ heightB B (span B - p) = 1 ∧
    (0 < w → ∀ a ∈ diagramVariesSet B p, ∀ b ∈ diagramVariesSet B p, a ≠ b →
      ¬ (a.2 = 0 ∧ b.2 = 0) ∧ ¬ (a.2 = w ∧ b.2 = w)) := by
  exact two_slots_count (closedWord_wordX_wordY hB) hp hM hw hN hV

/-- Two varying slots determine a proper legal chart with the sampled outer heights. -/
theorem two_slots_recognition {B : Diagram} {p M w : ℕ}
    (hB : IsConnectedSkew B) (hp : 2 ≤ p) (hM : 2 ≤ M) (hw : w < p)
    (hN : span B = M * p + w) (hV : (diagramVariesSet B p).card ≤ 2) :
    ((diagramVariesSet B p).card = 2 ∧
      (∀ v ∈ diagramVariesSet B p, v.2 ≤ w ∧
        support (wordX B) (wordY B) v.1 v.2 = 1 ∧
        support (wordX B) (wordY B) v.1 (M * p + v.2) = 0) ∧
      heightB B (p - 1) = 1 ∧ heightB B (span B - p) = 1) ∧
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf B ∧ χ.period = p ∧ χ.ω.width = w ∧
      span χ.D = M ∧ span χ.ω.E = p + w ∧ 2 ≤ span χ.D ∧ 2 ≤ span χ.ω.E ∧
      χ.D.card < B.card ∧ χ.ω.E.card < B.card ∧
      (∀ j, j < M → heightB χ.D j = heightB B (j * p + w) ∧
        heightB B (j * p + w) = heightB B ((j + 1) * p - 1) ∧ 0 < heightB χ.D j) ∧
      (∀ k, k ≤ p + w → wordX χ.ω.E k = innerSel p M (wordX B) k ∧
        wordY χ.ω.E k = innerSel p M (wordY B) k) ∧
      ∃ s t : ℕ, χ.ω.HasPhases s t ∧ s ≤ w ∧ t ≤ w ∧
        diagramVariesSet B p = portSlots χ.ω.case s t ∧
        ∀ j, j ≤ M → PortEquations χ.ω.case (wordX B) (wordY B) p s t j
          (wordX χ.D j) (wordY χ.D j) :=
  prop_two_slots hB hp hM hw hN hV

/-- The chart exit retains the pitch and width, with both factors proper in span and area. -/
theorem two_slots_chart_exit {B : Diagram} {p M w : ℕ}
    (hB : IsConnectedSkew B) (hp : 2 ≤ p) (hM : 2 ≤ M) (hw : w < p)
    (hN : span B = M * p + w) (hV : (diagramVariesSet B p).card ≤ 2) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf B ∧ χ.period = p ∧ χ.ω.width = w ∧
      span χ.D = M ∧ span χ.ω.E = p + w ∧ 2 ≤ span χ.D ∧ 2 ≤ span χ.ω.E ∧
      χ.D.card < B.card ∧ χ.ω.E.card < B.card ∧
      ∀ j, j < M → heightB χ.D j = heightB B (j * p + w) ∧
        heightB B (j * p + w) = heightB B ((j + 1) * p - 1) ∧ 0 < heightB χ.D j := by
  obtain ⟨χ, hlegal, hchart, hperiod, hwidth, hD, hE, hDmin, hEmin, hDcard, hEcard,
    hheight, -⟩ := (two_slots_recognition hB hp hM hw hN hV).2
  exact ⟨χ, hlegal, hchart, hperiod, hwidth, hD, hE, hDmin, hEmin, hDcard, hEcard, hheight⟩

end SkewRestorationTensor
