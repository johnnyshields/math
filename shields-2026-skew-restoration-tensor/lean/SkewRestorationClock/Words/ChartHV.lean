/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Words/ChartHV.lean (coherent two-slot recognition dependency)
import SkewRestorationClock.Words.ChartVH
import SkewRestorationClock.Words.Transform

/-!
# The chart at two `X` slots

Formalizes `shields-2026-skew-restoration-clock.tex`, «Composition from the closed boundary
words» (`sec:words`, `prop:two-slots`, type HV: two `X` slots at phases `t < s`).

The half-turn of a diagram with varying labeled residues `(X, s)`, `(X, t)` has the two `Y` slots
`(Y, w - s)`, `(Y, w - t)` (`diagramVariesSet_rotate_xx`), hence a proper legal case-(d) chart
(`exists_chart_vh`), whose rotation is a proper legal case-(c) chart of `B` of the same pitch and
width (`exists_chart_hv`).

Sorry-free.
-/

namespace SkewRestorationClock.Words

open SkewGluing

variable {p M w s t : ℕ}

/-- **A proper legal chart of type HV from two `X` slots.** -/
theorem exists_chart_hv {B : Diagram} (hB : IsConnectedSkew B) (hp : 2 ≤ p) (hM : 2 ≤ M)
    (hw0 : 0 < w) (hw : w < p) (hN : span B = M * p + w)
    (hset : diagramVariesSet B p = portSlots .c s t) (hsw : s ≤ w)
    (hts : t < s) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf B ∧ χ.period = p ∧ χ.ω.case = .c ∧
      χ.ω.W.Nonempty ∧ χ.ω.width = w := by
  have hcR := isConnectedSkew_rotate hB
  have hspR : span (rotate B) = M * p + w := by rw [span_rotate]; exact hN
  have hp' : p ≤ span B := by
    have : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
    omega
  have hsetR : diagramVariesSet (rotate B) p = portSlots .d (w - t) (w - s) := by
    rw [diagramVariesSet_rotate_xx hB (by omega) hw hN hp' hsw (by omega) hset]
    rfl
  have hVR : (diagramVariesSet (rotate B) p).card ≤ 2 := by
    rw [hsetR]; exact Finset.card_le_two
  obtain ⟨χ', hχ, hch, hper, hcase, hW, hwid⟩ :=
    exists_chart_vh hcR hp hM hw0 hw hspR hVR hsetR (by omega) (by omega)
  refine ⟨χ'.rotate, hχ.rotate, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := hch
    refine ⟨-u, ?_⟩
    rw [Chart.parent_rotate hχ]
    have h2 := congrArg rotate hu
    rw [rotate_rotate] at h2
    rw [h2, rotate_translate_eq]
  · change χ'.ω.rotate.period = p
    rw [MarkedInner.period_rotate]; exact hper
  · change χ'.ω.rotate.case = .c
    rw [MarkedInner.rotate_case, hcase]; rfl
  · exact MarkedInner.rotate_W_nonempty hW
  · change χ'.ω.rotate.width = w
    rw [MarkedInner.width_rotate, hwid]

end SkewRestorationClock.Words
