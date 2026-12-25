/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.NoDropReducedWideItems

/-! The actual two-block wide child and its first unproved private word slot. -/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Top SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.OneShort SkewGluing SkewRestorationClock.Words Finset Matrix
open PowerSeries (coeff)

/-- Both physical ends of the child are read from the corresponding ends of
its actual ambient word, using the two calibrated lower-unit systems. -/
theorem reduced_two_block_end_reads {A E : Diagram} {N b c : ℕ}
    (hA : IsConnectedSkew A) (hE : IsConnectedSkew E)
    (spanA : span A = N) (spanE : span E = 2 * b + c)
    (room : 2 * b + c ≤ N) (cb : c < b)
    (units : Slab.CommonUnits hA hE b)
    (front : IsCut A c) (back : IsCut (rotate A) c) :
    IsCut E c ∧ IsCut E (2 * b - 1) ∧
    (∀ k < b, wordX E k = wordX A k ∧ wordY E k = wordY A k) ∧
    (∀ k < b, wordX (rotate E) k = wordX (rotate A) k ∧
      wordY (rotate E) k = wordY (rotate A) k) := by
  obtain ⟨L, Lb, -, -, wl⟩ := exists_common_prefix (g := b) hA hE spanA spanE
    room (by omega) (fun k hk => (units.left k hk).symm)
  obtain ⟨R, Rb, -, -, wr⟩ := exists_common_prefix (g := b)
    (isConnectedSkew_rotate hA) (isConnectedSkew_rotate hE)
    (by simpa only [span_rotate] using spanA)
    (by simpa only [span_rotate] using spanE)
    room (by omega) (fun k hk => (units.right k hk).symm)
  have hw (k : ℕ) (hk : k < b) := wl k (by omega)
  have hr (k : ℕ) (hk : k < b) := wr k (by omega)
  have hfront : heightB E c = heightB A c := by
    unfold heightB wordHeight
    apply Finset.sum_congr rfl
    intro k hk
    have v := hw k (by have := Finset.mem_range.mp hk; omega)
    rw [v.1, v.2]
  have hback : heightB (rotate E) c = heightB (rotate A) c := by
    unfold heightB wordHeight
    apply Finset.sum_congr rfl
    intro k hk
    have v := hr k (by have := Finset.mem_range.mp hk; omega)
    rw [v.1, v.2]
  have hlast : heightB E (2 * b - 1) = 1 := by
    have eq := heightB_rotate_eq hE (i := c) (by rw [spanE]; omega)
    rw [spanE, show 2 * b + c - 1 - c = 2 * b - 1 by omega] at eq
    exact eq.symm.trans (hback.trans back.2)
  exact ⟨⟨by rw [spanE]; omega, hfront.trans front.2⟩,
    ⟨by rw [spanE]; omega, hlast⟩, hw, hr⟩

/-- A two-block child either has all genuinely private letters repeated, or
there is a first physical private position at which one of the two letters
fails to repeat.  No chart or mask cardinality is assumed. -/
theorem reduced_two_block_first_private_gap {E : Diagram} {b c : ℕ}
    (_cb : c + 1 < b) :
    (∀ k, c < k → k < b →
      wordX E (b + k) = wordX E k ∧ wordY E (b + k) = wordY E k) ∨
    ∃ k, c < k ∧ k < b ∧
      (wordX E (b + k) ≠ wordX E k ∨ wordY E (b + k) ≠ wordY E k) ∧
      (∀ j, c < j → j < k →
        wordX E (b + j) = wordX E j ∧ wordY E (b + j) = wordY E j) := by
  classical
  by_cases h : ∀ k, c < k → k < b →
      wordX E (b + k) = wordX E k ∧ wordY E (b + k) = wordY E k
  · exact Or.inl h
  · push Not at h
    obtain ⟨k, kc, kb, bad⟩ := h
    have ex : ∃ k, c < k ∧ k < b ∧
        (wordX E (b + k) ≠ wordX E k ∨ wordY E (b + k) ≠ wordY E k) :=
      ⟨k, kc, kb, by
        by_cases e : wordX E (b + k) = wordX E k
        · exact Or.inr (bad e)
        · exact Or.inl e⟩
    refine Or.inr ⟨Nat.find ex, (Nat.find_spec ex).1, (Nat.find_spec ex).2.1,
      (Nat.find_spec ex).2.2, ?_⟩
    intro j jc jk
    by_contra failure
    have nj := Nat.find_min ex jk
    push Not at failure
    have bound := (Nat.find_spec ex).2.1
    exact nj ⟨jc, by omega, by
      by_cases e : wordX E (b + j) = wordX E j
      · exact Or.inr (failure e)
      · exact Or.inl e⟩

/-- A real discrepancy between the two private occurrences is a genuine
varying labeled residue in the exact set used by `two_positions`. -/
theorem reduced_two_block_private_gap_varies {E : Diagram} {b c k : ℕ}
    (spanE : span E = 2 * b + c) (_kc : c < k) (kb : k < b)
    (gap : wordX E (b + k) ≠ wordX E k ∨ wordY E (b + k) ≠ wordY E k) :
    ∃ ℓ : Label, (ℓ, k) ∈ diagramVariesSet E b := by
  have modk : k % b = k := Nat.mod_eq_of_lt kb
  have modbk : (b + k) % b = k := by simp [modk]
  rcases gap with gx | gy
  · refine ⟨.X, mem_variesSet.mpr ⟨kb, ?_⟩⟩
    refine ⟨b + k, Finset.mem_range.mpr (by rw [spanE]; omega),
      k, Finset.mem_range.mpr (by rw [spanE]; omega), modbk, modk, ?_⟩
    simpa only [word] using gx
  · refine ⟨.Y, mem_variesSet.mpr ⟨kb, ?_⟩⟩
    refine ⟨b + k, Finset.mem_range.mpr (by rw [spanE]; omega),
      k, Finset.mem_range.mpr (by rw [spanE]; omega), modbk, modk, ?_⟩
    simpa only [word] using gy

/-- The actual first private disagreement prevents the two-positions
hypothesis: its varying residue is strictly outside the overlap. -/
theorem reduced_two_block_private_gap_blocks_two_positions {E : Diagram} {b c k : ℕ}
    (hE : IsConnectedSkew E) (spanE : span E = 2 * b + c)
    (hb : 2 ≤ b) (cb : c < b) (kc : c < k) (kb : k < b)
    (gap : wordX E (b + k) ≠ wordX E k ∨ wordY E (b + k) ≠ wordY E k) :
    ¬ (diagramVariesSet E b).card ≤ 2 := by
  intro hv
  obtain ⟨ℓ, member⟩ := reduced_two_block_private_gap_varies spanE kc kb gap
  have result := two_positions hE hb (M := 2) (by omega) cb spanE hv
  have bound := result.1.2.1 (ℓ, k) member
  exact (not_le_of_gt kc) bound.1

/-- If the private letters repeat, the two real end cuts force both middle
cuts. This is a conditional height consequence, not a proof of the repeat. -/
theorem reduced_two_block_middle_cuts_of_private {E : Diagram} {b c : ℕ}
    (hE : IsConnectedSkew E) (spanE : span E = 2 * b + c)
    (cb : c + 1 < b) (front : IsCut E c) (back : IsCut E (2 * b - 1))
    (privateWords : ∀ k, c < k → k < b →
      wordX E (b + k) = wordX E k ∧ wordY E (b + k) = wordY E k) :
    IsCut E (b - 1) ∧ IsCut E (b + c) := by
  let l := b - 1 - c
  have sums : (∑ i ∈ Finset.range l,
        (wordY E (b + c + 1 + i) - wordX E (b + c + 1 + i))) =
      ∑ i ∈ Finset.range l,
        (wordY E (c + 1 + i) - wordX E (c + 1 + i)) := by
    apply Finset.sum_congr rfl
    intro i hi
    have ib := Finset.mem_range.mp hi
    have w := privateWords (c + 1 + i) (by omega) (by dsimp [l] at *; omega)
    rw [show b + c + 1 + i = b + (c + 1 + i) by omega, w.1, w.2]
  rw [sum_window, sum_window] at sums
  change heightB E (b + c + l) - heightB E (b + c) =
    heightB E (c + l) - heightB E c at sums
  have p1 := (closedWord_wordX_wordY hE).height_pos (b - 1) (by rw [spanE]; omega)
  have p2 := (closedWord_wordX_wordY hE).height_pos (b + c) (by rw [spanE]; omega)
  change 0 < heightB E (b - 1) at p1
  change 0 < heightB E (b + c) at p2
  have last : b + c + l = 2 * b - 1 := by dsimp [l]; omega
  have first : c + l = b - 1 := by dsimp [l]; omega
  rw [last, first, back.2, front.2] at sums
  exact ⟨⟨by rw [spanE]; omega, by omega⟩, ⟨by rw [spanE]; omega, by omega⟩⟩

/-- Applied to the very matched wide child, with length exactly two blocks.
The turn of the ambient F supplies the terminal child cut; no parent head
is placed inside the child. -/
theorem reduced_wide_two_block_physical {F B : Diagram} {N H Q b c a : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (FM : FirstMarkBelow N) (S : ShorterLists h H b c b Fu)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (pos : IsPositiveItem (wordX F) (wordY F) a (a + (2 * b + c)))
    (fit : a + (2 * b + c) < N) :
    ∃ (E E' : Diagram) (M : Matched (D := E) (D' := E') h.turn a (2 * b + c)),
      Slab.CommonUnits h.left M.left.connected b ∧
      ShorterLists M.coequal.turn H b c b Fu ∧
      IsCut E c ∧ IsCut E (2 * b - 1) ∧
      (∀ k < b, wordX E k = wordX F k ∧ wordY E k = wordY F k) ∧
      (∀ k < b, wordX (rotate E) k = wordX (rotate F) k ∧
        wordY (rotate E) k = wordY (rotate F) k) ∧
      (((∀ k, c < k → k < b →
        wordX E (b + k) = wordX E k ∧ wordY E (b + k) = wordY E k) ∧
        IsCut E (b - 1) ∧ IsCut E (b + c)) ∨
       ∃ k, c < k ∧ k < b ∧
        (wordX E (b + k) ≠ wordX E k ∨ wordY E (b + k) ≠ wordY E k) ∧
        (∀ j, c < j → j < k →
          wordX E (b + j) = wordX E j ∧ wordY E (b + j) = wordY E j)) := by
  have step := S.step
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  obtain ⟨E, E', M, _, _, _, _, _, _, units, _, lists, _⟩ :=
    reduced_least_wide_actual_child FM S headF pos fit (by omega)
  have ends := reduced_two_block_end_reads h.left M.left.connected h.span_left M.left.span_eq
    (by omega) (by omega) units ⟨by rw [h.span_left]; omega, headF.initial_cut⟩
    ⟨by rw [span_rotate, h.span_left]; omega, headRF.initial_cut⟩
  refine ⟨E, E', M, units, lists, ends.1, ends.2.1, ends.2.2.1, ends.2.2.2, ?_⟩
  rcases reduced_two_block_first_private_gap (E := E) (b := b) (c := c)
      (by omega) with words | gap
  · exact Or.inl ⟨words, reduced_two_block_middle_cuts_of_private M.left.connected
      M.left.span_eq (by omega) ends.1 ends.2.1 words⟩
  · exact Or.inr gap

/-- The preceding physical test on the very same boxed selected profile.
The reduced and least-step conditions remain visible in the consumer. -/
theorem selected_reduced_two_block_physical {F B : Diagram} {m c n Q t q₀ : ℕ}
    {h : Coequal F B (m + c)} (FM : FirstMarkBelow (m + c)) (OB : OrientedBelow (m + c))
    (pair : IsNonrotationPair F B) (c0 : 0 < c) (nm : n ≤ m) (lose : TwoReadingsLose F B)
    (data : Entry h m n Q t Q q₀)
    (interior : ∃ a, Q < a ∧ a < m - Q ∧ diagList (ent h.xM) m a ≠ 0)
    (gcd : AddSubgroup.closure (Function.support (intList (diagList (ent h.xM) m))) =
      AddSubgroup.zmultiples (Q : ℤ)) :
    ∃ (X' Y' : ℕ → ℕ → HField) (φ : PowerSeries HField) (d : ℕ) (G : ℤ → HField)
      (b : ℕ) (Fu : ℕ → ZMod b → HField),
      Changed (ent h.xM) (ent h.turn.xM) X' Y' ∧
      TopLists (m : ℤ) Q d ((m - n : ℕ) : ℤ) Q G
        (boxX X' m φ) (boxY Y' m φ (m - n)) ∧ b ∣ Q ∧
      (b < Q → d = b → ∀ a,
        IsPositiveItem (wordX F) (wordY F) a (a + (2 * b + c)) →
        a + (2 * b + c) < m + c →
        ∃ (E E' : Diagram) (M : Matched (D := E) (D' := E') h.turn a (2 * b + c)),
          Slab.CommonUnits h.left M.left.connected b ∧
          ShorterLists M.coequal.turn (m - n) b c b Fu ∧
          IsCut E c ∧ IsCut E (2 * b - 1) ∧
          (∀ k < b, wordX E k = wordX F k ∧ wordY E k = wordY F k) ∧
          (∀ k < b, wordX (rotate E) k = wordX (rotate F) k ∧
            wordY (rotate E) k = wordY (rotate F) k) ∧
          (((∀ k, c < k → k < b →
              wordX E (b + k) = wordX E k ∧ wordY E (b + k) = wordY E k) ∧
              IsCut E (b - 1) ∧ IsCut E (b + c)) ∨
            ∃ k, c < k ∧ k < b ∧
              (wordX E (b + k) ≠ wordX E k ∨ wordY E (b + k) ≠ wordY E k) ∧
              (∀ j, c < j → j < k →
                wordX E (b + j) = wordX E j ∧ wordY E (b + j) = wordY E j))) := by
  obtain ⟨X', Y', φ, d, G, b, Fu, ch, TL, bQ, projected, selected⟩ :=
    selected_reduced_four_natural_heads FM OB pair c0 nm lose data interior gcd
  refine ⟨X', Y', φ, d, G, b, Fu, ch, TL, bQ, ?_⟩
  intro small least a pos fit
  obtain ⟨S, growth, half, headF, headB, headRF, headRB⟩ := selected small
  have b0 : 0 < b := Nat.pos_of_dvd_of_pos bQ data.lag_pos
  let : NeZero b := ⟨Nat.ne_of_gt b0⟩
  have Sb : ShorterLists h (m - n) b c b Fu := by simpa only [least] using S
  exact reduced_wide_two_block_physical FM Sb headF headRF pos fit

end SkewExistenceAyb.Offsets
