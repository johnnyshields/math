/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Words/PropTwoSlots.lean (the cited two-slot proposition)
import SkewRestorationClock.Words.ChartInner

/-!
# Two varying residues give a legal chart

Formalizes `shields-2026-skew-restoration-clock.tex`, «Composition from the closed boundary
words» (`sec:words`, `prop:two-slots`, `eq:samples`).

`prop_two_slots`: let `B` be a connected skew diagram of span `N = M p + w`, `p, M ≥ 2`,
`0 ≤ w < p`.  If at most two labeled residues vary modulo `p`, then exactly two vary, both in the
phases `[0, w]` and both descending from one to zero in the support labels, with
`H(p - 1) = H(N - p) = 1`; and `B` has a proper legal chart `A ∘_ω K` of pitch `p` and width `w`
whose inner `K` has the words of `B` on `[0, p - 1]` and `[M p, N]`, whose outer `A` satisfies
`eq:samples`, with `|A|, |K| < |B|` and `N_A = M`, `N_K = p + w`, both at least two.  The mark has
phases `(s, t)` for which the varying labeled residues of `B` are the variable slots of the table
`eq:ports` for the attachment case of the mark, and the equations of that table hold in `B` for
every block.

Sorry-free.
-/

namespace SkewRestorationClock.Words

open SkewGluing

variable {p M w : ℕ}

/-- **`prop:two-slots`.** -/
theorem prop_two_slots {B : Diagram} (hB : IsConnectedSkew B) (hp : 2 ≤ p) (hM : 2 ≤ M)
    (hw : w < p) (hN : span B = M * p + w) (hV : (diagramVariesSet B p).card ≤ 2) :
    -- exactly two labeled residues vary, in the phases `[0, w]`, descending
    ((diagramVariesSet B p).card = 2 ∧
      (∀ v ∈ diagramVariesSet B p, v.2 ≤ w ∧ support (wordX B) (wordY B) v.1 v.2 = 1 ∧
        support (wordX B) (wordY B) v.1 (M * p + v.2) = 0) ∧
      heightB B (p - 1) = 1 ∧ heightB B (span B - p) = 1) ∧
    -- the chart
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
          (wordX χ.D j) (wordY χ.D j) := by
  have hcw := closedWord_wordX_wordY hB
  have hV' : (variesSet (span B) p (wordX B) (wordY B)).card ≤ 2 := hV
  obtain ⟨hcard, hdesc, -, -, hHp, hHNp, -⟩ := two_slots_count hcw hp hM hw hN hV'
  obtain ⟨χ, h1, h2, h3, h4, f1, f2, f3, f4, f5⟩ := two_slots_chart hB hp hM hw hN hV
  obtain ⟨s, t, hph, hs, ht, hset, hports⟩ := chart_phases hB h1 h2 h3 h4 hp hM hw hN hV
  have hpb : p - 1 < span B := by
    have : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
    omega
  refine ⟨⟨hcard, hdesc, ?_, ?_⟩, χ, h1, h2, h3, h4, f1, f2, by omega, by omega, f3, f4, f5,
    chart_inner_words hB h1 h2 h3 h4 hp hM hw hN, s, t, hph, hs, ht, hset, hports⟩
  · rw [heightB]; exact hHp
  · rw [heightB]; exact hHNp

/-! ## Non-vacuity

The chart figure `domino ∘_ω E` (span `8 = 2 · 3 + 2`) satisfies the hypotheses. -/

example : ((diagramVariesSet (MarkedInner.compose domino chartFigureInner) 3).card = 2) := by
  have hB : IsConnectedSkew (MarkedInner.compose domino chartFigureInner) := by decide +kernel
  have hN : span (MarkedInner.compose domino chartFigureInner) = 2 * 3 + 2 := by decide +kernel
  have hV : (diagramVariesSet (MarkedInner.compose domino chartFigureInner) 3).card ≤ 2 := by
    decide +kernel
  exact (prop_two_slots (p := 3) (M := 2) (w := 2) hB (by norm_num) le_rfl (by norm_num) hN
    hV).1.1

end SkewRestorationClock.Words
