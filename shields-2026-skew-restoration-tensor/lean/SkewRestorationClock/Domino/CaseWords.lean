/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/CaseWords.lean (neutral strip)
import SkewRestorationClock.Domino.DominoOuter
import SkewRestorationClock.Domino.DominoWordsOut
import SkewRestorationClock.Words.PropTwoSlots

/-!
# The word facts of a domino chart, all four types

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`).

`domino_word_facts`: for a connected diagram `B` of span `2p + w` with at most two varying labeled
residues, the closed words of `B` satisfy either the four word facts of an input seat
(`DominoStrip.ofWords`) or the three word facts of an output seat (`DominoStripOut.ofWords`), and
`H_B(p - 1) = H_B(2p - 1) = 1`.  The case analysis is over the type of the chart of
`prop:two-slots` (HH, VV, HV, VH) and the orientation bit `e` of the outer domino
(`outer_bits`): the slot conditions of `slot_word_facts` and `slot_word_facts_out` are decided by
the port equations at the blocks `0` and `1`.

Sorry-free.
-/

set_option hygiene false in
macro "slotX" : tactic => `(tactic| (
  intro r' hr' hv hx
  have hm := hvar Label.X r' hr' hv
  simp only [portSlots, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
  rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    first | (exfalso; revert h1; decide) | (subst h2; omega)))

set_option hygiene false in
macro "slotY" : tactic => `(tactic| (
  intro r' hr' hv hx
  have hm := hvar Label.Y r' hr' hv
  simp only [portSlots, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
  rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    first | (exfalso; revert h1; decide) | (subst h2; omega)))

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators

variable {p w : ℕ}

theorem domino_word_facts {B : Diagram} (hB : IsConnectedSkew B) (hp : 2 ≤ p) (hw : w < p)
    (hN : span B = 2 * p + w) (hV : (diagramVariesSet B p).card ≤ 2) :
    ((∃ s0, s0 < p ∧
      (∀ k, k < 2 * p → wordY B k = 1 → k ≠ 0 → wordY B (p + k % p) = 1 ∨ k = s0) ∧
      (∀ i, i < p → wordX B (p + i) = 1 → wordX B i = 1) ∧
      wordY B (p + s0) ≠ 1 ∧ (wordY B p = 1 ∨ s0 = 0)) ∨
    (∃ r0, r0 < p ∧
      (∀ k, k < 2 * p → wordY B k = 1 → k ≠ 0 → wordY B (p + k % p) = 1) ∧
      (∀ i, i < p → wordX B (p + i) = 1 → i ≠ r0 → wordX B i = 1) ∧ wordY B p = 1)) ∧
    heightB B (p - 1) = 1 ∧ heightB B (2 * p - 1) = 1 := by
  obtain ⟨⟨-, -, hHp, -⟩, χ, h1, h2, h3, h4, f1, -, -, -, -, -, hhts, -, s, t, hph, hs, ht, hset,
    hports⟩ := prop_two_slots hB hp le_rfl hw hN hV
  have hD := h1.1
  have hD1 : heightB χ.D 1 = 1 := by
    have := heightB_pred hD
    rw [f1] at this; simpa using this
  have hH2 : heightB B (2 * p - 1) = 1 := by
    obtain ⟨hf1, hf2, -⟩ := hhts 1 (by omega)
    have := hf2.symm.trans (hf1.symm.trans hD1)
    rw [show (1 + 1) * p - 1 = 2 * p - 1 by omega] at this
    exact this
  refine ⟨?_, hHp, hH2⟩
  have hp0 := hports 0 (by omega)
  have hp1 := hports 1 (by omega)
  have hx0 : wordX χ.D 0 = 0 := wordX_zero _
  have hy0 : wordY χ.D 0 = 1 := wordY_zero _
  have hvar : ∀ ℓ r', r' < p → Varies (span B) p (wordX B) (wordY B) ℓ r' →
      (ℓ, r') ∈ portSlots χ.ω.case s t := by
    intro ℓ r' hr hv
    have hmem : (ℓ, r') ∈ diagramVariesSet B p := mem_variesSet.mpr ⟨hr, hv⟩
    rw [hset] at hmem; exact hmem
  have hY0 : wordY B 0 = 1 := wordY_zero B
  have hcard : span B = 2 * p + w := hN
  rcases outer_bits hD f1 with ⟨hxe, hye⟩ | ⟨hxe, hye⟩ <;>
  cases hcase : χ.ω.case <;> rw [hcase] at hvar hp0 hp1 <;>
  simp only [PortEquations, zero_mul, zero_add, one_mul, hx0, hy0, hxe, hye] at hp0 hp1 <;>
  obtain ⟨hp0a, hp0b⟩ := hp0 <;> obtain ⟨hp1a, hp1b⟩ := hp1 <;>
  first
  | (refine Or.inl ⟨t, by omega, slot_word_facts (N := span B) (s := t) (by omega) (by omega)
      ?_ ?_ ?_ hY0⟩
     slotX; slotY; omega)
  | (refine Or.inl ⟨s, by omega, slot_word_facts (N := span B) (s := s) (by omega) (by omega)
      ?_ ?_ ?_ hY0⟩
     slotX; slotY; omega)
  | (refine Or.inr ⟨s, by omega, slot_word_facts_out (N := span B) (r := s) (by omega) (by omega)
      ?_ ?_ hY0⟩
     slotX; slotY)
  | (refine Or.inr ⟨t, by omega, slot_word_facts_out (N := span B) (r := t) (by omega) (by omega)
      ?_ ?_ hY0⟩
     slotX; slotY)

end SkewRestorationClock.Domino
