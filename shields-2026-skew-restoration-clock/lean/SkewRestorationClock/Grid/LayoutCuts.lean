/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.CalibrationBounds
import SkewRestorationClock.Strip.WordsCellCuts
import SkewRestorationClock.Grid.StripCut
import SkewRestorationClock.Operators.ChartFamilies

/-!
# The layout cuts of a composite mate from the heights of its outer

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:calibration`): "the full weak intervals are balanced and nonnegative".

For a mate `ω ∘ A` the cuts `hcutH` (at the opening `a p` and at one past the closing
`(a + l) p + w` of every large interval) and `hfree` (at the head `i p` and at `i p + w + 1` of
every free head) of `lem_calibration_final''` follow from the coarse heights of `A`: a cut at
`(j + 1) p` and at `j p + w + 1` where `H_A(j) = 1` (`isCut_compose_private`,
`isCut_compose_head`), and the top cut at `span + 1`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip

variable {ω : MarkedInner} {p : ℕ}

/-- **`hcutH` from the heights of the outer at the two ends of every large interval.** -/
theorem hcutH_of_composite (hω : ω.IsLegal) (hper : ω.period = p) (hf : 2 ≤ p) {A : Diagram}
    (hA : IsConnectedSkew A) {w : ℕ} (hwid : ω.width = w) {large : ℕ → ℕ → Prop}
    (hlarge : ∀ a l, large a l → 0 < a ∧ a + l < span A ∧ heightB A (a - 1) = 1 ∧
      heightB A (a + l) = 1) :
    ∀ a l, large a l → IsCut (Prof.properPaddedInverse (cellProfile (ω.compose A)).2) (a * p) ∧
      IsCut (Prof.properPaddedInverse (cellProfile (ω.compose A)).2)
        (a * p + (l * p + w + 1)) := by
  intro a l hl
  obtain ⟨ha, hal, h1, h2⟩ := hlarge a l hl
  constructor
  · have := isCut_compose_private hω hper hf hA (j := a - 1) (by omega) h1
    rwa [Nat.sub_add_cancel ha] at this
  · have := isCut_compose_head hω hper hf hA (j := a + l) hal h2
    rw [hwid] at this
    convert this using 1
    ring

/-- **`hfree` from the heights of the outer at the free heads.**  A free head `i ≤ M ≤ span A` not
covered by a large interval has `H_A(i) = 1` and, for `i > 0`, `H_A(i - 1) = 1`. -/
theorem hfree_of_composite (hω : ω.IsLegal) (hper : ω.period = p) (hf : 2 ≤ p) {A : Diagram}
    (hA : IsConnectedSkew A) {w : ℕ} (hwid : ω.width = w) {M : ℕ} (hM : M ≤ span A)
    {covered : ℕ → Prop}
    (hfreeH : ∀ i ≤ M, ¬ covered i → heightB A i = 1 ∧ (0 < i → heightB A (i - 1) = 1)) :
    FreeHeadCuts (Prof.properPaddedInverse (cellProfile (ω.compose A)).2) p w M covered := by
  intro i hi hnot
  obtain ⟨h1, h2⟩ := hfreeH i hi hnot
  have hC := hω.isConnectedSkew_compose hA
  have hsA := span_compose_nat hω hper hA
  have hspan : Prof.span (cellProfile (ω.compose A)).2 = span (ω.compose A) :=
    Domino.span_cellProfile hC
  have hApos : 0 < span A := Words.span_pos hA
  constructor
  · rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simpa using isCut_zero' _
    · have := isCut_compose_private hω hper hf hA (j := i - 1) (by omega) (h2 hi0)
      rwa [Nat.sub_add_cancel hi0] at this
  · by_cases hlt : i < span A
    · have := isCut_compose_head hω hper hf hA (j := i) hlt h1
      rwa [hwid] at this
    · have hieq : i = span A := by omega
      have htop : i * p + (w + 1) = Prof.span (cellProfile (ω.compose A)).2 + 1 := by
        rw [hspan, hsA, hieq, hwid]; ring
      rw [htop]
      exact isCut_top _

end SkewRestorationClock.Grid
