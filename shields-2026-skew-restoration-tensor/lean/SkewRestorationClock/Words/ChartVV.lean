/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Words/ChartVV.lean (coherent two-slot recognition dependency)
import SkewGluing.OrdinaryFold
import SkewRestorationClock.Words.SlotWordsHH
import SkewRestorationClock.Words.Transform

/-!
# The chart at two vertical slots

Formalizes `shields-2026-skew-restoration-clock.tex`, «Composition from the closed boundary
words» (`sec:words`, `prop:two-slots`: "Antitransposition ... proves the remaining two rows",
type VV).

For `B` whose varying labeled residues are `(X, t)`, `(Y, s)` with `1 ≤ s ≤ w`, `t < s`, the
antitransposed diagram has the two horizontal slots `(X, s)`, `(Y, t)`, hence a proper legal
case-(a) chart (`exists_chart_hh`), whose antitransposition is a proper legal case-(b) chart of
`B` of the same pitch and width (`exists_chart_vv`).

Sorry-free.
-/

namespace SkewRestorationClock.Words

open SkewGluing

variable {p M w s t : ℕ}

/-- **A proper legal chart of type VV from two vertical slots.** -/
theorem exists_chart_vv {B : Diagram} (hB : IsConnectedSkew B) (hp : 2 ≤ p) (hM : 2 ≤ M)
    (hw0 : 0 < w) (hw : w < p) (hN : span B = M * p + w)
    (hset : diagramVariesSet B p = portSlots .b s t) (hs1 : 1 ≤ s) (hsw : s ≤ w) (htw : t < w)
    (hts : t < s) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf B ∧ χ.period = p ∧ χ.ω.case = .b ∧
      χ.ω.W.Nonempty ∧ χ.ω.width = w := by
  have hcA := isConnectedSkew_antitranspose hB
  have hspA : span (antitranspose B) = M * p + w := by rw [span_antitranspose]; exact hN
  have hsetA : diagramVariesSet (antitranspose B) p = portSlots .a s t := by
    rw [diagramVariesSet_antitranspose hB, hset]
    simp only [portSlots]
    rw [Finset.image_insert, Finset.image_singleton]
    simp only [Label.swap]
    exact Finset.pair_comm _ _
  have hVA : (diagramVariesSet (antitranspose B) p).card ≤ 2 := by
    rw [hsetA]; exact (Finset.card_le_two)
  obtain ⟨χ', hχ, hch, hper, hcase, hW, hwid⟩ :=
    exists_chart_hh hcA hp hM hw0 hw hspA hVA hsetA hs1 hsw htw hts.le
  refine ⟨χ'.at, hχ.at hW, ?_, ?_, ?_, ?_, ?_⟩
  · have := Chart.IsChartOf.at hχ (by rw [hcase]; simp [AttachCase.IsMixed]) hch
    rwa [antitranspose_antitranspose] at this
  · rw [Chart.at_period, hper]
  · change χ'.ω.anti.case = .b
    rw [MarkedInner.anti_case, hcase]; rfl
  · change (antitranspose χ'.ω.W).Nonempty
    rw [antitranspose_nonempty_iff]; exact hW
  · change χ'.ω.anti.width = w
    rw [MarkedInner.width_anti, hwid]

end SkewRestorationClock.Words
