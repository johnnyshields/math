/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PitchTwo.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.ChartKind
import SkewRestorationClock.Words.PropTwoSlots

/-!
# A pitch-two chart from an alternating word

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:order-two`, last paragraph): "Hence the initial `Y` consists exactly of even
positions. ... Since `2 ∣ p`, only the two `1 - X` classes can vary modulo two.
`prop:two-slots` gives a proper pitch-two chart."

`pitchTwo_chart`: if `wordY B k = 1` exactly for the even `k ≤ span B` (and `span B ≥ 4`), at most
two labeled residues vary modulo `2` and `B` has a proper legal chart of pitch `2`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words

theorem pitchTwo_chart {B : Diagram} (hB : IsConnectedSkew B) (h4 : 4 ≤ span B)
    (hY : ∀ k, k ≤ span B → (wordY B k = 1 ↔ Even k)) :
    ∃ χ : Chart, IsProperLegalOfPitch χ 2 ∧ χ.IsChartOf B := by
  have hnv : ∀ r, r < 2 → ¬ Varies (span B) 2 (wordX B) (wordY B) Label.Y r := by
    intro r hr
    rw [not_varies_iff]
    intro i j hi hj hir hjr
    have key : ∀ k, k ≤ span B → k % 2 = r → wordY B k = if r = 0 then 1 else 0 := by
      intro k hk hkr
      have h1 := hY k hk
      rcases wordY_01 hB k with h0 | h0
      · have : ¬ Even k := fun he => by rw [h0] at h1; exact zero_ne_one (h1.mpr he)
        rw [h0]
        have : k % 2 = 1 := by simpa [Nat.even_iff] using this
        omega
      · have : Even k := h1.mp h0
        rw [h0]
        have : k % 2 = 0 := by simpa [Nat.even_iff] using this
        omega
    show wordY B i = wordY B j
    rw [key i hi hir, key j hj hjr]
  have hV : (diagramVariesSet B 2).card ≤ 2 := by
    have hsub : diagramVariesSet B 2 ⊆ {(Label.X, 0), (Label.X, 1)} := by
      intro a ha
      unfold diagramVariesSet at ha
      obtain ⟨hlt, hv⟩ := mem_variesSet.mp ha
      obtain ⟨ℓ, r⟩ := a
      cases ℓ with
      | X => simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_and]; omega
      | Y => exact absurd hv (hnv r hlt)
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  obtain ⟨-, χ, h1, h2, h3, -⟩ := prop_two_slots (p := 2) (M := span B / 2) (w := span B % 2) hB
    le_rfl (by omega) (by omega) (by omega) hV
  exact ⟨χ, ⟨h1, by rw [h3]⟩, h2⟩

end SkewRestorationClock.Domino
