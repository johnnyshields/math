/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cutoffs.WrappedCopy
import SkewExistenceAyb.Slab.ShortPieces
import SkewRestorationClock.Words.Score

/-!
# `lem:wrapped-copy`: from the separated heads to the chart

The last paragraph of the proof of `lem:wrapped-copy`: once the two heads are cut off and the open
slabs agree, there is a chart at `b` of width `c`.  `WrappedSeparationStatement` is the output of
the descent; it is **not proved**.  `wrappedCopy_of_separation` derives the lemma from it, and
`chartAt_of_head_cuts` is the same step from the finer data of the slabs.

**Differs from the paper's route.**  The width of the chart is read off from its span, not from
`lem:two-positions`.
-/

namespace SkewExistenceAyb.Wrapped

open SkewExistenceAyb SkewGluing SkewRestorationClock SkewRestorationClock.Words
  SkewExistenceAyb.Cutoffs SkewExistenceAyb.Slab SkewExistenceAyb.Components

/-- A proper legal chart at `b` of a diagram of span `N ≡ c (mod b)`, `c < b`, has width `c`. -/
theorem chartAt_of_chart {F : Diagram} {b c : ℕ} (hN : span F % b = c)
    (h : ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.period = b) : ChartAt F b c := by
  obtain ⟨χ, proper, chart, period⟩ := h
  refine ⟨χ, proper, chart, period, ?_⟩
  obtain ⟨-, -, -, -, width, -⟩ := chart_numerics period.symm proper
  obtain ⟨t, ht⟩ := chart
  have e : span F = span χ.parent := by rw [ht, SkewGluing.span_translate]
  rw [width, ← e, hN]

/-- **The output of the descent of `lem:wrapped-copy`**: the cuts before `b` and after `N - b`,
and period `b` of the two words on the proper positions.  Not proved. -/
def WrappedSeparationStatement : Prop :=
  ∀ (F G D D' : Diagram) (N b c e a l : ℕ) (h : Coequal F G N) (Fu : ℕ → ZMod b → HField),
    WrappedData (D := D) (D' := D') h b c e a l Fu →
      heightB F (b - 1) = 1 ∧ heightB F (span F - b) = 1 ∧ InteriorPeriodic F b

/-- **`lem:wrapped-copy` from the separated heads.** -/
theorem wrappedCopy_of_separation (sep : WrappedSeparationStatement) : WrappedCopyStatement := by
  intro F G D D' N b c e a l h Fu W
  obtain ⟨cut1, cut2, per⟩ := sep F G D D' N b c e a l h Fu W
  have ce := W.c_lt
  have eb := W.e_lt
  have cN := W.lists.span.1
  have dv := W.lists.span.2
  have lM := W.left_margin
  have rM := W.right_margin
  have mod : span F % b = c := by
    obtain ⟨k, hk⟩ := dv
    rw [h.span_left, show N = c + b * k by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  have M2 : 2 ≤ span F / b := by
    have hl : c ≤ l := by
      rcases W.placement with h | h <;> omega
    rw [Nat.le_div_iff_mul_le (by omega), h.span_left]
    omega
  refine chartAt_of_chart mod ?_
  exact chart_of_interiorPeriodic h.left (by omega) M2 (show c < b by omega)
    (by rw [← mod, Nat.div_add_mod']) per cut1 cut2

/-- **The chart at width `c` from the slabs**: cuts after every head `[j b, j b + c]` and before
`b`, equal kernels on consecutive slabs, and the first head repeating at distance `b`. -/
theorem chartAt_of_head_cuts {F : Diagram} {b c M : ℕ} (hF : IsConnectedSkew F) (hb : 2 ≤ b)
    (hM : 2 ≤ M) (hc : c < b) (hN : span F = M * b + c) (cuts : ∀ j < M, IsCut F (j * b + c))
    (cut1 : heightB F (b - 1) = 1)
    (blocks : ∀ j, j + 2 ≤ M → ∀ (w : Window hF rfl (j * b + c) b)
      (w' : Window hF rfl (j * b + c + b) b), wK w = wK w')
    (head : ∀ ℓ i, 1 ≤ i → i ≤ c → word (wordX F) (wordY F) ℓ (i + b)
      = word (wordX F) (wordY F) ℓ i) : ChartAt F b c := by
  refine chartAt_of_chart ?_
    (chart_of_head_cuts hF hb hM hc hN cuts cut1 blocks head)
  rw [hN, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc]

/-- **The hypotheses of `chartAt_of_head_cuts` are satisfiable** (`b = M = 2`, `c = 1`), by
`chart_of_head_cuts_nonvacuous`. -/
theorem chartAt_of_head_cuts_nonvacuous : ∃ F : Diagram, ChartAt F 2 1 := by
  obtain ⟨F, hF, hN, cuts, cut1, blocks, head⟩ := chart_of_head_cuts_nonvacuous
  exact ⟨F, chartAt_of_head_cuts hF le_rfl le_rfl (by omega) hN cuts cut1 blocks head⟩

end SkewExistenceAyb.Wrapped
