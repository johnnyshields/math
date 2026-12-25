/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/RibbonHeadSupport.lean (cited tensor)
import SkewRestorationClock.Ribbon.AtMostTwoAssembly

/-!
# Head inclusions as directed support inequalities

Formalizes the passage, in the proof of `lem:ribbon`, from the inclusion of each internal head in
the initial head and of the terminal head in each internal head (`headSupp`) to the two directed
support inequalities `k % p ≤ w → support k ≤ support (k % p)` in the plus and in the turned
reading, the form consumed by `ribbon_mate_two_slots_of_head_inclusions`.  The turned reading is
read off the plus reading by the reflection `wordX_rotate`, `wordY_rotate`.

Sorry-free.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon

/-- The support values of a connected diagram are binary at every position of the span. -/
theorem support_binary {B : Diagram} (hB : IsConnectedSkew B) {k : ℕ} (hk : k ≤ span B)
    (l : Label) :
    support (wordX B) (wordY B) l k = 0 ∨ support (wordX B) (wordY B) l k = 1 := by
  have h := (closedWord_wordX_wordY hB).binary_le hk
  cases l <;> simp only [support]
  · rcases h.1 with h | h <;> rw [h] <;> simp
  · exact h.2

/-- The support of the half-turn at `k` is the complement of the support of the diagram at the
reflected position, with the two labels exchanged. -/
theorem support_rotate {B : Diagram} (hB : IsConnectedSkew B) {k : ℕ} (hk : k ≤ span B)
    (l : Label) :
    support (wordX (rotate B)) (wordY (rotate B)) l k =
      1 - support (wordX B) (wordY B) (match l with | .X => .Y | .Y => .X) (span B - k) := by
  cases l <;> simp only [support]
  · rw [wordX_rotate hB hk]; ring
  · rw [wordY_rotate hB hk]; ring

/-- Membership in a head support. -/
theorem mem_headSupp {B : Diagram} {p w j r : ℕ} {l : Label} :
    (l, r) ∈ headSupp B p w j ↔ r < w + 1 ∧ support (wordX B) (wordY B) l (j * p + r) = 1 := by
  simp only [headSupp, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
    Finset.mem_range]

/-- **Directed support inequalities from the head inclusions.**  If every internal head is
contained in the initial head and the terminal head in every internal head, both readings satisfy
the head inequality at every position. -/
theorem head_support_of_headSupp {B : Diagram} (hB : IsConnectedSkew B) {p w M : ℕ}
    (hw : w < p) (hM : 2 ≤ M) (hspan : span B = M * p + w)
    (hincl : ∀ j, 1 ≤ j → j < M →
      headSupp B p w j ⊆ headSupp B p w 0 ∧ headSupp B p w M ⊆ headSupp B p w j) :
    (∀ l k, k ≤ span B → k % p ≤ w →
      support (wordX B) (wordY B) l k ≤ support (wordX B) (wordY B) l (k % p)) ∧
    (∀ l k, k ≤ span (rotate B) → k % p ≤ w →
      support (wordX (rotate B)) (wordY (rotate B)) l k ≤
        support (wordX (rotate B)) (wordY (rotate B)) l (k % p)) := by
  have hp : 0 < p := by omega
  have toZero : ∀ i, i ≤ M → headSupp B p w i ⊆ headSupp B p w 0 := by
    intro i hi
    by_cases h0 : i = 0
    · subst h0; exact fun _ h => h
    by_cases hlt : i < M
    · exact (hincl i (by omega) hlt).1
    · have : i = M := by omega
      subst this
      exact ((hincl 1 le_rfl (by omega)).2).trans (hincl 1 le_rfl (by omega)).1
  have fromTop : ∀ i, i ≤ M → headSupp B p w M ⊆ headSupp B p w i := by
    intro i hi
    by_cases hM' : i = M
    · subst hM'; exact fun _ h => h
    by_cases h0 : i = 0
    · subst h0; exact toZero M le_rfl
    · exact (hincl i (by omega) (by omega)).2
  have hk_lt : ∀ k, k ≤ span B → k % p ≤ w → k / p ≤ M := by
    intro k hk hr
    have hdm := Nat.div_add_mod k p
    by_contra hh
    have hmul := Nat.mul_le_mul_right p (show M + 1 ≤ k / p by omega)
    have := Nat.mul_comm p (k / p)
    rw [Nat.add_mul] at hmul
    omega
  have key : ∀ i, i ≤ M → ∀ (l : Label) (r : ℕ), r ≤ w →
      (support (wordX B) (wordY B) l (i * p + r) = 1 →
        support (wordX B) (wordY B) l (0 * p + r) = 1) := by
    intro i hi l r hr h1
    have := toZero i hi (mem_headSupp.mpr ⟨by omega, h1⟩)
    exact (mem_headSupp.mp this).2
  have keyTop : ∀ i, i ≤ M → ∀ (l : Label) (r : ℕ), r ≤ w →
      (support (wordX B) (wordY B) l (M * p + r) = 1 →
        support (wordX B) (wordY B) l (i * p + r) = 1) := by
    intro i hi l r hr h1
    have := fromTop i hi (mem_headSupp.mpr ⟨by omega, h1⟩)
    exact (mem_headSupp.mp this).2
  have hspanR : span (rotate B) = span B := span_rotate
  constructor
  · intro l k hk hr
    have hkw : k = k / p * p + k % p := by
      have := Nat.div_add_mod k p
      have := Nat.mul_comm p (k / p)
      omega
    have hi := hk_lt k hk hr
    rcases support_binary hB hk l with h | h
    · rw [h]
      rcases support_binary hB (by omega : k % p ≤ span B) l with h' | h' <;> omega
    · have := key (k / p) hi l (k % p) hr (by rw [← hkw]; exact h)
      rw [h]
      simpa using this.ge
  · intro l k hk hr
    rw [hspanR] at hk
    have hkw : k = k / p * p + k % p := by
      have := Nat.div_add_mod k p
      have := Nat.mul_comm p (k / p)
      omega
    have hi := hk_lt k hk hr
    have hrs : k % p ≤ span B := by omega
    rw [support_rotate hB (by omega) l, support_rotate hB hrs l]
    set l' : Label := match l with | .X => .Y | .Y => .X
    -- reflected positions
    have e1 : span B - k = (M - k / p) * p + (w - k % p) := by
      have hdm := Nat.div_add_mod k p
      have hmm : (M - k / p) * p = M * p - k / p * p := Nat.sub_mul _ _ _
      have := Nat.mul_comm p (k / p)
      have hle : k / p * p ≤ M * p := Nat.mul_le_mul_right p hi
      omega
    have e2 : span B - k % p = M * p + (w - k % p) := by omega
    rcases support_binary hB (by omega : span B - k ≤ span B) l' with h | h
    · rcases support_binary hB (by omega : span B - k % p ≤ span B) l' with h' | h'
      · rw [h, h']
      · exfalso
        have := keyTop (M - k / p) (Nat.sub_le _ _) l' (w - k % p) (by omega) (by rw [← e2]; exact h')
        rw [← e1] at this
        omega
    · rcases support_binary hB (by omega : span B - k % p ≤ span B) l' with h' | h' <;>
        rw [h, h'] <;> omega

end SkewRestorationTensor
