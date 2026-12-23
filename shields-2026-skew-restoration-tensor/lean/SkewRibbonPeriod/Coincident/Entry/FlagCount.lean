-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Entry/FlagCount.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Entry/FlagCount.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Entry/FlagCount.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Response.Producers.Flags
import SkewRibbonPeriod.Coincident.Entry.Defs

/-!
# Flag counts from the height word

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, subsection "The whole marked-band determinant"): the full flags of the source
have equal numbers of first-list and second-list entries on the marked window of each band and on
each private band, which is what makes the marked block and the private band blocks square.

The height `H_k = h_k - ℓ_k + 1` of a connected skew diagram changes by `A_k - B_k` from `k - 1`
to `k` (`height_step_word`), and the bits `A_k`, `B_k` of an interior position are `0` or `1`, so
`|C ∩ (a, b]| - |I ∩ (a, b]| = H_b - H_a` (`card_flag_window`).  At two singleton diagonals both
heights are `1`, hence the counts agree on the window between them (`card_flag_window_singleton`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewRibbonPeriod.Response

variable {S : Diagram}

theorem height_step_word (S : Diagram) (k : ℤ) :
    height S (minContent S + k) - height S (minContent S + (k - 1)) = wordA S k - wordB S k := by
  unfold height wordA wordB bitA bitB
  have e : minContent S + k - 1 = minContent S + (k - 1) := by ring
  rw [e]
  ring

theorem word_01 (hS : IsConnectedSkew S) {k : ℤ} (h1 : 1 ≤ k) (h2 : k < (span S : ℤ)) :
    (wordA S k = 0 ∨ wordA S k = 1) ∧ (wordB S k = 0 ∨ wordB S k = 1) := by
  have hd := isConnectedSkew_iff_diagonal.mp hS
  have hsp := span_eq_of_isConnectedSkew hS
  have hc := hd.contents_eq
  have m1 : minContent S + k ∈ contents S := by
    rw [hc, Finset.mem_Icc]; omega
  have m2 : minContent S + k - 1 ∈ contents S := by
    rw [hc, Finset.mem_Icc]; omega
  have := hd.2.2.2.1 _ m1 m2
  unfold wordA wordB
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  exact this

theorem card_filter_succ {L : Finset ℤ} (a b : ℤ) (hab : a ≤ b) :
    (L.filter fun k => a < k ∧ k ≤ b + 1).card =
      (L.filter fun k => a < k ∧ k ≤ b).card + (if b + 1 ∈ L then 1 else 0) := by
  by_cases h : b + 1 ∈ L
  · have : (L.filter fun k => a < k ∧ k ≤ b + 1) =
        insert (b + 1) (L.filter fun k => a < k ∧ k ≤ b) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hk, h1, h2⟩
        by_cases hk' : k = b + 1
        · exact Or.inl hk'
        · exact Or.inr ⟨hk, h1, by omega⟩
      · rintro (rfl | ⟨hk, h1, h2⟩)
        · exact ⟨h, by omega, le_rfl⟩
        · exact ⟨hk, h1, by omega⟩
    rw [this, Finset.card_insert_of_notMem (by simp)]
    simp [h]
  · have : (L.filter fun k => a < k ∧ k ≤ b + 1) = (L.filter fun k => a < k ∧ k ≤ b) := by
      ext k
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hk, h1, h2⟩
        refine ⟨hk, h1, ?_⟩
        by_contra hc
        have : k = b + 1 := by omega
        exact h (this ▸ hk)
      · rintro ⟨hk, h1, h2⟩
        exact ⟨hk, h1, by omega⟩
    rw [this]; simp [h]

/-- **Window count.**  `|I ∩ (a, b]| + H_b = |C ∩ (a, b]| + H_a` for `0 ≤ a ≤ b < N`. -/
theorem card_flag_window (hS : IsConnectedSkew S) (a : ℤ) (n : ℕ) (ha : 0 ≤ a)
    (hb : a + n < (span S : ℤ)) :
    ((flagI S).filter fun k => a < k ∧ k ≤ a + n).card + height S (minContent S + (a + n)) =
      ((flagC S).filter fun k => a < k ∧ k ≤ a + n).card + height S (minContent S + a) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, add_zero]
    have h1 : ((flagI S).filter fun k => a < k ∧ k ≤ a) = ∅ := by
      ext k; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]; omega
    have h2 : ((flagC S).filter fun k => a < k ∧ k ≤ a) = ∅ := by
      ext k; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]; omega
    rw [h1, h2]
  | succ n ih =>
    have ih' := ih (by push_cast at hb; omega)
    have e : a + ((n + 1 : ℕ) : ℤ) = (a + n) + 1 := by push_cast; ring
    rw [e, card_filter_succ a (a + n) (by omega), card_filter_succ a (a + n) (by omega)]
    have hw := word_01 hS (k := a + n + 1) (by omega) (by push_cast at hb; omega)
    have hst := height_step_word S (a + n + 1)
    have e2 : a + n + 1 - 1 = a + n := by ring
    rw [e2] at hst
    have mA : (a + n + 1 ∈ flagC S) ↔ wordA S (a + n + 1) = 1 := by
      rw [mem_flagC]; constructor
      · exact fun h => h.2.2
      · intro h; exact ⟨by omega, by push_cast at hb; omega, h⟩
    have mB : (a + n + 1 ∈ flagI S) ↔ wordB S (a + n + 1) = 1 := by
      rw [mem_flagI]; constructor
      · exact fun h => h.2.2
      · intro h; exact ⟨by omega, by push_cast at hb; omega, h⟩
    by_cases hA : wordA S (a + n + 1) = 1 <;> by_cases hB : wordB S (a + n + 1) = 1 <;>
      simp only [mA, mB, hA, hB, ↓reduceIte] <;> omega

/-- Between two singleton diagonals the first and second flags have equally many entries. -/
theorem card_flag_window_singleton (hS : IsConnectedSkew S) {a : ℤ} {n : ℕ} (ha : 0 ≤ a)
    (hb : a + n < (span S : ℤ)) (h1 : IsSingletonAt S a) (h2 : IsSingletonAt S (a + n)) :
    ((flagI S).filter fun k => a < k ∧ k ≤ a + n).card =
      ((flagC S).filter fun k => a < k ∧ k ≤ a + n).card := by
  have := card_flag_window hS a n ha hb
  have e1 : height S (minContent S + a) = 1 := by
    unfold height; unfold IsSingletonAt at h1; omega
  have e2 : height S (minContent S + (a + n)) = 1 := by
    unfold height; unfold IsSingletonAt at h2; omega
  have := this
  omega

section Reader

variable {χ : Chart} {A B g u m j k L r : ℕ}

theorem ReaderData.span_div {S : Diagram} (h : ReaderData S χ A B g u m j k L r) :
    span S / g = L := by
  have hu := h.width_lt
  have hg : 0 < g := by omega
  rw [h.span_eq, Nat.add_comm, Nat.add_mul_div_right _ _ hg, Nat.div_eq_of_lt hu, zero_add]

/-- **Private bands are square.**  In each private band `(u + b g, (b+1) g - 1]`, `b < L`, of a
reader source the first and second flags have the same number of entries. -/
theorem ReaderData.private_count_eq {S : Diagram}
    (h : ReaderData S χ A B g u m j k L r) {b : ℕ} (hb : b < L) :
    ((flagI S).filter fun x => ((u + b * g : ℕ) : ℤ) < x ∧ x ≤ (((b + 1) * g - 1 : ℕ) : ℤ)).card =
      ((flagC S).filter fun x =>
        ((u + b * g : ℕ) : ℤ) < x ∧ x ≤ (((b + 1) * g - 1 : ℕ) : ℤ)).card := by
  have hu := h.width_lt
  have hg : 0 < g := by omega
  obtain ⟨hS, -, -, -, hsing⟩ := h.heights
  obtain ⟨s1, s2⟩ := hsing b (by rw [h.span_div]; exact hb)
  have e1 : (b + 1) * g = b * g + g := by ring
  have hn : (((b + 1) * g - 1 : ℕ) : ℤ) = ((u + b * g : ℕ) : ℤ) + ((g - 1 - u : ℕ) : ℤ) := by
    rw [e1]; push_cast [Nat.cast_sub] ; omega
  have hspan := h.span_eq
  have := card_flag_window_singleton hS (a := ((u + b * g : ℕ) : ℤ)) (n := g - 1 - u)
    (by omega) (by
      rw [← hn]
      have : (b + 1) * g ≤ L * g := Nat.mul_le_mul_right g hb
      have e2 : (b + 1) * g - 1 < span S := by omega
      exact_mod_cast e2) (by simpa using s1) (by rw [← hn]; simpa using s2)
  rw [← hn] at this
  exact this

theorem isSingletonAt_zero (hS : IsConnectedSkew S) : IsSingletonAt S 0 := by
  have hd := isConnectedSkew_iff_diagonal.mp hS
  have hsp := span_eq_of_isConnectedSkew hS
  have hne : S.Nonempty := hS.2.1
  have hmin : minContent S ∈ contents S := minContent_mem hne
  have := hd.2.2.2.2 _ hmin (Or.inl fun hm => by have := minContent_le hm; omega)
  unfold IsSingletonAt
  simpa using this

theorem isSingletonAt_last (hS : IsConnectedSkew S) : IsSingletonAt S ((span S : ℤ) - 1) := by
  have hd := isConnectedSkew_iff_diagonal.mp hS
  have hsp := span_eq_of_isConnectedSkew hS
  have hne : S.Nonempty := hS.2.1
  have hmax : maxContent S ∈ contents S := maxContent_mem hne
  have := hd.2.2.2.2 _ hmax (Or.inr fun hm => by have := le_maxContent hm; omega)
  unfold IsSingletonAt
  have e : minContent S + ((span S : ℤ) - 1) = maxContent S := by omega
  rw [e]
  exact this

/-- **Internal marked windows are square.**  In the marked window `(b g - 1, b g + u]`,
`1 ≤ b < L`, the first and second flags have the same number of entries. -/
theorem ReaderData.marked_count_eq {S : Diagram}
    (h : ReaderData S χ A B g u m j k L r) {b : ℕ} (hb1 : 1 ≤ b) (hb : b < L) :
    ((flagI S).filter fun x => ((b * g - 1 : ℕ) : ℤ) < x ∧ x ≤ ((u + b * g : ℕ) : ℤ)).card =
      ((flagC S).filter fun x =>
        ((b * g - 1 : ℕ) : ℤ) < x ∧ x ≤ ((u + b * g : ℕ) : ℤ)).card := by
  have hu := h.width_lt
  have hg : 0 < g := by omega
  obtain ⟨hS, -, -, -, hsing⟩ := h.heights
  obtain ⟨-, s1⟩ := hsing (b - 1) (by rw [h.span_div]; omega)
  obtain ⟨s2, -⟩ := hsing b (by rw [h.span_div]; exact hb)
  have e1 : (b - 1 + 1) * g = b * g := by rw [Nat.sub_add_cancel hb1]
  have hbg : g ≤ b * g := Nat.le_mul_of_pos_left g hb1
  have hn : ((u + b * g : ℕ) : ℤ) = ((b * g - 1 : ℕ) : ℤ) + ((u + 1 : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ b * g)]; omega
  have hspan := h.span_eq
  have hlt : b * g ≤ L * g := Nat.mul_le_mul_right g hb.le
  have := card_flag_window_singleton hS (a := ((b * g - 1 : ℕ) : ℤ)) (n := u + 1)
    (by omega) (by
      rw [← hn]
      have : u + b * g < span S := by
        have : (b + 1) * g ≤ L * g := Nat.mul_le_mul_right g hb
        have e3 : (b + 1) * g = b * g + g := by ring
        omega
      exact_mod_cast this)
    (by rw [e1] at s1; exact s1) (by rw [← hn]; simpa using s2)
  rw [← hn] at this
  exact this

end Reader

end SkewRibbonPeriod
