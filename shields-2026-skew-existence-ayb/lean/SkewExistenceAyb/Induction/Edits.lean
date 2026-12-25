/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Induction.LossSites

/-!
# `app:edits`: the order of the four sites and the edited words

The ordering `x <= y <= z <= w` with `y - x = w - z` of `subsec:terminal-products`, the bounds
given by a common cut window, and the two edits of a word (removing a support bit from a prefix,
adding one to a suffix) which give closed words.
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock.Words

variable {A B : Diagram}

private theorem exists_ordered_pair {s : Finset (Label × ℕ)} {a b : Label × ℕ} (hab : a ≠ b)
    (h : s = {a, b}) : ∃ x w : Label × ℕ, x ≠ w ∧ s = {x, w} ∧ x.2 ≤ w.2 ∧
      x.2 + w.2 = a.2 + b.2 := by
  rcases le_total a.2 b.2 with hle | hle
  · exact ⟨a, b, hab, h, hle, rfl⟩
  · exact ⟨b, a, hab.symm, h.trans (Finset.pair_comm a b), hle, Nat.add_comm _ _⟩

/-- **The order of the four sites**: after possibly interchanging the two words, one owns the
first and last changes `x`, `w` and the other the middle ones `y`, `z`, and `y - x = w - z`. -/
theorem exists_ordered_sites (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (h : cellSchur A = cellSchur B) (h2 : (losses A B).card = 2) :
    ∃ F G : Diagram, ((F = A ∧ G = B) ∨ (F = B ∧ G = A)) ∧
      ∃ x w y z : Label × ℕ, x ≠ w ∧ y ≠ z ∧ losses F G = {x, w} ∧ losses G F = {y, z} ∧
        x.2 ≤ y.2 ∧ y.2 ≤ z.2 ∧ z.2 ≤ w.2 ∧ y.2 - x.2 = w.2 - z.2 := by
  obtain ⟨a, b, c, d, hab, hcd, e1, e2, hs⟩ := exists_four_sites hA hB h h2
  obtain ⟨x, w, hxw, ex, hle, hs1⟩ := exists_ordered_pair hab e1
  obtain ⟨y, z, hyz, ey, hle', hs2⟩ := exists_ordered_pair hcd e2
  rcases le_total x.2 y.2 with hxy | hxy
  · exact ⟨A, B, Or.inl ⟨rfl, rfl⟩, x, w, y, z, hxw, hyz, ex, ey, hxy, hle', by omega,
      by omega⟩
  · exact ⟨B, A, Or.inr ⟨rfl, rfl⟩, y, z, x, w, hyz, hxw, ey, ex, hxy, hle, by omega,
      by omega⟩

/-- **The sites lie inside the cut window**: `q <= x` and `w <= N - q`. -/
theorem mem_window_of_mem_losses (hspan : span A = span B) {q : ℕ}
    (hw : ∀ k ≤ span A, (k < q ∨ span A < k + q) →
      wordX B k = wordX A k ∧ wordY B k = wordY A k)
    {v : Label × ℕ} (hv : v ∈ losses A B) : q ≤ v.2 ∧ v.2 + q ≤ span A := by
  unfold losses at hv
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hv
  obtain ⟨⟨-, hk⟩, h1, h0⟩ := hv
  have key : ¬ (v.2 < q ∨ span A < v.2 + q) := by
    intro hc
    obtain ⟨hX, hY⟩ := hw v.2 (by omega) hc
    have : support (wordX B) (wordY B) v.1 v.2 = support (wordX A) (wordY A) v.1 v.2 := by
      cases v.1 <;> simp only [support, hX, hY]
    omega
  omega

/-! ## The two edits -/

/-- The word `X` with the support bit `(l, w)` removed. -/
def removeX (X : ℕ → ℤ) (l : Label) (w k : ℕ) : ℤ := if k = w ∧ l = .X then 1 else X k

/-- The word `Y` with the support bit `(l, w)` removed. -/
def removeY (Y : ℕ → ℤ) (l : Label) (w k : ℕ) : ℤ := if k = w ∧ l = .Y then 0 else Y k

/-- **Removing a lost bit from a prefix gives a closed word**: the prefix through a height-one
date `L`, with a support bit removed at `w <= L` where the height is at least two on `[w, L)`. -/
theorem closedWord_remove {N L w : ℕ} {X Y : ℕ → ℤ} {l : Label} (h : ClosedWord N X Y)
    (hw0 : 0 < w) (hwL : w ≤ L) (hL : L < N) (hbit : support X Y l w = 1)
    (hL1 : wordHeight X Y L = 1) (hhigh : ∀ k, w ≤ k → k < L → 2 ≤ wordHeight X Y k) :
    ClosedWord L (removeX X l w) (removeY Y l w) := by
  have charge : ∀ i, removeY Y l w i - removeX X l w i
      = (Y i - X i) - if i = w then 1 else 0 := by
    intro i
    unfold removeX removeY
    by_cases hi : i = w
    · subst hi
      cases l <;> simp only [support] at hbit <;>
        simp only [true_and, reduceCtorEq, ite_true, ite_false] <;> omega
    · simp [hi]
  have height : ∀ k, wordHeight (removeX X l w) (removeY Y l w) k
      = wordHeight X Y k - if w ≤ k then 1 else 0 := by
    intro k
    unfold wordHeight
    simp only [charge, Finset.sum_sub_distrib]
    rw [Finset.sum_ite_eq' (Finset.range (k + 1)) w fun _ => (1 : ℤ)]
    simp only [Finset.mem_range, Nat.lt_succ_iff]
  have bin : ∀ k ≤ L, (removeX X l w k = 0 ∨ removeX X l w k = 1) ∧
      (removeY Y l w k = 0 ∨ removeY Y l w k = 1) := by
    intro k hk
    have := h.binary_le (show k ≤ N by omega)
    unfold removeX removeY
    constructor <;> split
    · exact Or.inr rfl
    · exact this.1
    · exact Or.inl rfl
    · exact this.2
  have hend : wordHeight (removeX X l w) (removeY Y l w) L = 0 := by
    rw [height, ite_eq_left hwL, hL1]; norm_num
  have pos : ∀ k, k < L → 0 < wordHeight (removeX X l w) (removeY Y l w) k := by
    intro k hk
    rw [height]
    split
    · have := hhigh k ‹_› hk; omega
    · have := h.height_pos k (by omega); omega
  refine ⟨by omega, ?_, ?_, fun k _ hk => bin k (by omega), pos, hend⟩
  · have := h.cap_zero
    unfold removeX removeY
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact this
  · have hstep : wordHeight (removeX X l w) (removeY Y l w) L
        = wordHeight (removeX X l w) (removeY Y l w) (L - 1)
          + (removeY Y l w L - removeX X l w L) := by
      unfold wordHeight
      conv_lhs => rw [show L = L - 1 + 1 by omega, Finset.sum_range_succ]
      rw [show L - 1 + 1 = L by omega]
    have := pos (L - 1) (by omega)
    have := bin L le_rfl
    omega

/-- The word `X` from date `q`, with the support bit `(l, x)` added. -/
def addX (X : ℕ → ℤ) (l : Label) (x q k : ℕ) : ℤ := if q + k = x ∧ l = .X then 0 else X (q + k)

/-- The word `Y` from date `q`, with the support bit `(l, x)` added. -/
def addY (Y : ℕ → ℤ) (l : Label) (x q k : ℕ) : ℤ := if q + k = x ∧ l = .Y then 1 else Y (q + k)

/-- **Adding a bit to a suffix gives a closed word**: the suffix from `q`, just after a
height-one date, with a support bit added at `x >= q` where the height is at least two on
`[q, x)`. -/
theorem closedWord_add {N q x : ℕ} {X Y : ℕ → ℤ} {l : Label} (h : ClosedWord N X Y)
    (hq0 : 0 < q) (hqx : q ≤ x) (hxN : x < N) (hbit : support X Y l x = 0)
    (hq1 : wordHeight X Y (q - 1) = 1) (hhigh : ∀ k, q ≤ k → k < x → 2 ≤ wordHeight X Y k) :
    ClosedWord (N - q) (addX X l x q) (addY Y l x q) := by
  have charge : ∀ i, addY Y l x q i - addX X l x q i
      = (Y (q + i) - X (q + i)) + if q + i = x then 1 else 0 := by
    intro i
    unfold addX addY
    by_cases hi : q + i = x
    · rw [← hi] at hbit
      cases l <;> simp only [support] at hbit <;>
        simp only [hi, true_and, reduceCtorEq, and_false, ite_true, ite_false] <;>
        rw [← hi] <;> omega
    · simp [hi]
  have base : ∀ k, wordHeight X Y (q + k)
      = 1 + ∑ i ∈ Finset.range (k + 1), (Y (q + i) - X (q + i)) := by
    intro k
    unfold wordHeight
    rw [show q + k + 1 = q + (k + 1) by omega, Finset.sum_range_add]
    unfold wordHeight at hq1
    rw [show q - 1 + 1 = q by omega] at hq1
    rw [hq1]
  have height : ∀ k, wordHeight (addX X l x q) (addY Y l x q) k
      = wordHeight X Y (q + k) - 1 + if x ≤ q + k then 1 else 0 := by
    intro k
    rw [base]
    unfold wordHeight
    simp only [charge, Finset.sum_add_distrib]
    have : ∑ i ∈ Finset.range (k + 1), (if q + i = x then (1 : ℤ) else 0)
        = if x ≤ q + k then 1 else 0 := by
      have e : ∀ i, (q + i = x) = (i = x - q) := fun i => by
        apply propext; omega
      simp only [e]
      rw [Finset.sum_ite_eq' (Finset.range (k + 1)) (x - q) fun _ => (1 : ℤ)]
      simp only [Finset.mem_range]
      exact if_congr (by omega) rfl rfl
    rw [this]; ring
  have bin : ∀ k, q + k ≤ N → (addX X l x q k = 0 ∨ addX X l x q k = 1) ∧
      (addY Y l x q k = 0 ∨ addY Y l x q k = 1) := by
    intro k hk
    have := h.binary_le hk
    unfold addX addY
    constructor <;> split
    · exact Or.inl rfl
    · exact this.1
    · exact Or.inr rfl
    · exact this.2
  have pos : ∀ k, k < N - q → 0 < wordHeight (addX X l x q) (addY Y l x q) k := by
    intro k hk
    rw [height]
    split
    · have := h.height_pos (q + k) (by omega); omega
    · have := hhigh (q + k) (by omega) (by omega); omega
  refine ⟨by omega, ?_, ?_, fun k _ hk => bin k (by omega), pos, ?_⟩
  · have h0 : wordHeight (addX X l x q) (addY Y l x q) 0
        = addY Y l x q 0 - addX X l x q 0 := by
      simp [wordHeight]
    have := pos 0 (by omega)
    have := bin 0 (by omega)
    omega
  · have hstep : wordHeight (addX X l x q) (addY Y l x q) (N - q)
        = wordHeight (addX X l x q) (addY Y l x q) (N - q - 1)
          + (addY Y l x q (N - q) - addX X l x q (N - q)) := by
      unfold wordHeight
      conv_lhs => rw [show N - q = N - q - 1 + 1 by omega, Finset.sum_range_succ]
      rw [show N - q - 1 + 1 = N - q by omega]
    have hend : wordHeight (addX X l x q) (addY Y l x q) (N - q) = 0 := by
      rw [height, show q + (N - q) = N by omega, h.height_span, ite_eq_left hxN.le]; norm_num
    have hcap := h.cap_span
    have e1 : addY Y l x q (N - q) = 0 := by
      unfold addY
      rw [show q + (N - q) = N by omega, ite_eq_right (by omega)]
      exact hcap.1
    have e2 : addX X l x q (N - q) = 1 := by
      unfold addX
      rw [show q + (N - q) = N by omega, ite_eq_right (by omega)]
      exact hcap.2
    exact ⟨e1, e2⟩
  · rw [height, show q + (N - q) = N by omega, h.height_span, ite_eq_left hxN.le]; norm_num

end SkewExistenceAyb.Induction
