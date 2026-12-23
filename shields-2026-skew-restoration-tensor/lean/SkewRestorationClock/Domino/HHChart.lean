/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/HHChart.lean (neutral strip)
import SkewRestorationClock.Domino.HHWords
import SkewRestorationClock.Words.PropTwoSlots

/-!
# The word facts of the HH domino chart

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`) at the variable slots `(X, s)`, `(Y, t)` of the HH row of `eq:ports`.

`hh_chart_word_facts`: for a connected diagram `B` of span `2p + w` with at most two varying labeled
residues, whose chart of `prop:two-slots` is of type HH with outer bits `x₁ = y₁ = 0` in the second
block, there is a phase `t ≤ w` with the four word facts of `DominoStrip.ofWords` (restored seat
`t`) for the closed words of `B`.

Sorry-free.
-/

namespace SkewRestorationClock.Words

open SkewGluing

variable {p w : ℕ}

theorem hh_chart_word_facts {B : Diagram} (hB : IsConnectedSkew B) (hp : 2 ≤ p) (hw : w < p)
    (hN : span B = 2 * p + w) (hV : (diagramVariesSet B p).card ≤ 2)
    (hHH : ∀ χ : Chart, χ.IsProperLegal → χ.IsChartOf B → χ.period = p → χ.ω.width = w →
      span χ.D = 2 → χ.ω.case = AttachCase.a ∧ wordX χ.D 1 = 0 ∧ wordY χ.D 1 = 0) :
    ∃ t : ℕ, t < p ∧
      (∀ k, k < 2 * p → wordY B k = 1 → k ≠ 0 → wordY B (p + k % p) = 1 ∨ k = t) ∧
      (∀ i, i < p → wordX B (p + i) = 1 → wordX B i = 1) ∧
      wordY B (p + t) ≠ 1 ∧ (wordY B p = 1 ∨ t = 0) ∧
      heightB B (p - 1) = 1 ∧ heightB B (2 * p - 1) = 1 := by
  obtain ⟨⟨-, -, hHp, -⟩, χ, h1, h2, h3, h4, f1, -, -, -, -, -, hhts, -, s, t, hph, hs, ht, hset,
    hports⟩ := prop_two_slots hB hp le_rfl hw hN hV
  obtain ⟨hcase, hx1, hy1⟩ := hHH χ h1 h2 h3 h4 f1
  have hp1 := hports 1 (by omega)
  rw [hcase] at hset hp1
  simp only [PortEquations, one_mul] at hp1
  obtain ⟨hX1, hY1⟩ := hp1
  rw [hx1] at hX1
  rw [hy1] at hY1
  have hvar : ∀ ℓ r, r < p → Varies (span B) p (wordX B) (wordY B) ℓ r →
      (ℓ = .X ∧ r = s) ∨ (ℓ = .Y ∧ r = t) := by
    intro ℓ r hr hv
    have hmem : (ℓ, r) ∈ diagramVariesSet B p := mem_variesSet.mpr ⟨hr, hv⟩
    rw [hset] at hmem
    simp only [portSlots, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    exact hmem
  have := hh_word_facts (N := span B) (s := s) (t := t) (X := wordX B) (Y := wordY B)
    (by omega) (by omega) hvar (wordY_zero B) hY1 hX1
  obtain ⟨hf1, hf2, -⟩ := hhts 1 (by omega)
  have hD1 : heightB χ.D 1 = 1 := by
    unfold heightB
    rw [wordHeight_succ, wordHeight_zero, wordY_zero, wordX_zero, hx1, hy1]
    norm_num
  have hH2 : heightB B (2 * p - 1) = 1 := by
    have := hf2.symm.trans (hf1.symm.trans hD1)
    rw [show (1 + 1) * p - 1 = 2 * p - 1 by omega] at this
    exact this
  exact ⟨t, by omega, this.1, this.2.1, this.2.2.1, this.2.2.2, hHp, hH2⟩

end SkewRestorationClock.Words
