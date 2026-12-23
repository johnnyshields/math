/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/HeadWords.lean (neutral strip)
import SkewRestorationClock.Domino.CaseWords

/-!
# The words on the last head

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`lem:lift-horizon`): "On the last head their support lists are contained in the neutral ones."

For a connected skew diagram `B` of span `2p + w` with at most two varying labeled residues
(`prop:two-slots`), the words in the last band `[2p, 2p + w]` compare with block `1` as the neutral
lists need: a column `Y_{2p + c} = 1` with `c ≤ w` has `Y_{p + c} = 1`, a row `X_{p + i} = 1` with
`i < w` has `X_{2p + i} = 1`, and the number of neutral rows and of neutral columns at positions
`≤ w` agree (the height is one at `p - 1` and at `p + w`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words

variable {p w : ℕ}

private theorem mod_blocks (hp : 0 < p) {c : ℕ} (hc : c < p) :
    (p + c) % p = c ∧ (2 * p + c) % p = c := by
  constructor
  · rw [Nat.add_mod_left, Nat.mod_eq_of_lt hc]
  · rw [show 2 * p + c = c + p * 2 by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

theorem head_word_facts {B : Diagram} (hB : IsConnectedSkew B) (hp : 2 ≤ p) (hw : w < p)
    (hN : span B = 2 * p + w) (hV : (diagramVariesSet B p).card ≤ 2) :
    (∀ c, c ≤ w → wordY B (2 * p + c) = 1 → wordY B (p + c) = 1) ∧
    (∀ i, i < w → wordX B (p + i) = 1 → wordX B (2 * p + i) = 1) ∧
    (((Finset.range (w + 1)).filter fun i => wordX B (p + i) = 1).card =
      ((Finset.range (w + 1)).filter fun c => wordY B (p + c) = 1).card) := by
  obtain ⟨⟨-, hdesc, hHp, hHNp⟩, -⟩ := prop_two_slots hB hp le_rfl hw hN hV
  have hp0 : 0 < p := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro c hc hY1
    obtain ⟨hm1, hm2⟩ := mod_blocks hp0 (by omega : c < p)
    by_cases hv : Varies (span B) p (wordX B) (wordY B) .Y c
    · have hmem : (Label.Y, c) ∈ diagramVariesSet B p := mem_variesSet.mpr ⟨by omega, hv⟩
      have h0 := (hdesc _ hmem).2.2
      simp only [support] at h0
      omega
    · have := not_varies_iff.mp hv (p + c) (2 * p + c) (by omega) (by omega) hm1 hm2
      simp only [word] at this
      rw [this]; exact hY1
  · intro i hi hX1
    obtain ⟨hm1, hm2⟩ := mod_blocks hp0 (by omega : i < p)
    by_cases hv : Varies (span B) p (wordX B) (wordY B) .X i
    · have hmem : (Label.X, i) ∈ diagramVariesSet B p := mem_variesSet.mpr ⟨by omega, hv⟩
      have h0 := (hdesc _ hmem).2.2
      simp only [support] at h0
      omega
    · have := not_varies_iff.mp hv (p + i) (2 * p + i) (by omega) (by omega) hm1 hm2
      simp only [word] at this
      rw [← this]; exact hX1
  · have hcw := closedWord_wordX_wordY hB
    have hsum := sum_window (wordX B) (wordY B) (p - 1) (w + 1)
    have e1 : p - 1 + 1 = p := by omega
    have e2 : p - 1 + (w + 1) = span B - p := by omega
    rw [e2] at hsum
    have hH : wordHeight (wordX B) (wordY B) (span B - p) = 1 := hHNp
    have hH' : wordHeight (wordX B) (wordY B) (p - 1) = 1 := hHp
    rw [hH, hH', e1] at hsum
    simp only [sub_self] at hsum
    have hbin : ∀ i ∈ Finset.range (w + 1),
        (wordY B (p + i) - wordX B (p + i)) =
          ((if wordY B (p + i) = 1 then 1 else 0) - (if wordX B (p + i) = 1 then 1 else 0) : ℤ) := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hb := hcw.binary_le (k := p + i) (by omega)
      rcases hb with ⟨hx | hx, hy | hy⟩ <;> simp [hx, hy]
    rw [Finset.sum_congr rfl hbin, Finset.sum_sub_distrib] at hsum
    have c1 : (((Finset.range (w + 1)).filter fun i => wordX B (p + i) = 1).card : ℤ) =
        ∑ i ∈ Finset.range (w + 1), (if wordX B (p + i) = 1 then (1 : ℤ) else 0) := by
      rw [Finset.card_filter]; push_cast; rfl
    have c2 : (((Finset.range (w + 1)).filter fun i => wordY B (p + i) = 1).card : ℤ) =
        ∑ i ∈ Finset.range (w + 1), (if wordY B (p + i) = 1 then (1 : ℤ) else 0) := by
      rw [Finset.card_filter]; push_cast; rfl
    have := c1.trans (by linarith [hsum] : _ = _) |>.trans c2.symm
    exact_mod_cast this

end SkewRestorationClock.Domino
