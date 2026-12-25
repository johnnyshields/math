/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Words/TwoSlotsCount.lean (the cited two-slot proposition)
import Mathlib.Algebra.BigOperators.Ring.Finset
import SkewRestorationClock.Words.Basic

/-!
# Counting varying residues in a closed word

Formalizes `shields-2026-skew-restoration-clock.tex`, «Composition from the closed boundary
words» (`sec:words`, `prop:two-slots`, first paragraph of the proof).

Let `X, Y` be a closed word of span `N = M p + w`, `p, M ≥ 2`, `0 ≤ w < p`.  If at most two
labeled residues modulo `p` vary, then exactly two vary, both in phases `[0, w]`, both descend
from one to zero in the support labels `(Y, 1 - X)` (value `1` at the start copy `r`, value `0`
at the end copy `M p + r`), and the heights satisfy `H(w) = H(M p - 1) = 1` and
`H(p - 1) = H(N - p) = 1`.  For `w > 0` the two varying residues are not both `0` and not both
`w` (`two_slots_count`).

The route is the one of the paper: the populations of the support labels on `[0, w]` and
`[M p, N]` differ by `H(w) + H(M p - 1)`, and on `[0, p - 1]`, `[N - p + 1, N]` by
`H(p - 1) + H(N - p)`; a varying labeled residue contributes at most one, a constant one none.

Sorry-free.
-/

namespace SkewRestorationClock.Words

variable {N p : ℕ} {X Y : ℕ → ℤ}

/-! ## Pairing the positions of a window with positions of the same residue -/

theorem Label.sum_univ (g : Label → ℤ) : ∑ ℓ, g ℓ = g .X + g .Y := by
  change ∑ ℓ ∈ ({Label.X, Label.Y} : Finset Label), g ℓ = _
  rw [Finset.sum_pair (by decide)]

/-- The support values of a closed word are binary at every position `≤ N`. -/
theorem support_binary (h : ClosedWord N X Y) (ℓ : Label) {k : ℕ} (hk : k ≤ N) :
    support X Y ℓ k = 0 ∨ support X Y ℓ k = 1 := by
  obtain ⟨hx, hy⟩ := h.binary_le hk
  cases ℓ <;> simp only [support] <;> omega

/-- The drop of a labeled support from position `i` to the paired position `π i`. -/
def pairDiff (X Y : ℕ → ℤ) (π : ℕ → ℕ) (a : Label × ℕ) : ℤ :=
  support X Y a.1 a.2 - support X Y a.1 (π a.2)

/-- A labeled residue contributes at most one to the drop, and none if it does not vary. -/
theorem pairDiff_le (h : ClosedWord N X Y) {L : ℕ} (_hLp : L ≤ p) (hLN : L ≤ N + 1)
    {π : ℕ → ℕ} (hπ : ∀ i < L, π i ≤ N ∧ π i % p = i) {a : Label × ℕ} (ha : a.2 < L) :
    pairDiff X Y π a ≤ if a ∈ variesSet N p X Y then 1 else 0 := by
  obtain ⟨hπN, hπp⟩ := hπ a.2 ha
  have h1 := support_binary h a.1 (show a.2 ≤ N by omega)
  have h2 := support_binary h a.1 hπN
  unfold pairDiff
  split_ifs with hv
  · omega
  · have hnv : ¬ Varies N p X Y a.1 a.2 := fun hvar => hv (mem_variesSet.mpr ⟨by omega, hvar⟩)
    have := not_varies_iff.mp hnv a.2 (π a.2) (by omega) hπN (Nat.mod_eq_of_lt (by omega)) hπp
    cases ha1 : a.1 <;> simp_all [support, word]

theorem sum_pairDiff (L : ℕ) (π : ℕ → ℕ) :
    ∑ a ∈ Finset.univ ×ˢ Finset.range L, pairDiff X Y π a =
      ∑ i ∈ Finset.range L, ((Y i - X i) - (Y (π i) - X (π i))) := by
  rw [Finset.sum_product_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Label.sum_univ]
  simp only [pairDiff, support]
  ring

theorem sum_indic {L : ℕ} :
    ∑ a ∈ Finset.univ ×ˢ Finset.range L, (if a ∈ variesSet N p X Y then (1 : ℤ) else 0) =
      ((variesSet N p X Y).filter fun a => a.2 < L).card := by
  rw [Finset.sum_boole]
  congr 2
  ext a
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and,
    mem_variesSet]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩

theorem sum_range_split (g : ℕ → ℤ) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.range b, g i =
      ∑ i ∈ Finset.range a, g i + ∑ j ∈ Finset.range (b - a), g (a + j) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  simp [Finset.sum_range_add]

theorem mod_shift (q p i : ℕ) (hi : i < p) : (q * p + i) % p = i := by
  rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]

/-! ## The count -/

/-- **Count of varying labeled residues** (first paragraph of the proof of `prop:two-slots`).
For a closed word of span `N = M p + w`, `p, M ≥ 2`, `0 ≤ w < p`, with at most two varying
labeled residues modulo `p`: exactly two vary; each lies in a phase `r ≤ w`, has support value
`1` at `r` and `0` at `M p + r`; `H(w) = H(M p - 1) = 1`; `H(p - 1) = H(N - p) = 1`; and for
`w > 0` two distinct varying labeled residues are not both at phase `0` and not both at phase
`w`. -/
theorem two_slots_count {M w : ℕ} (h : ClosedWord N X Y) (hp : 2 ≤ p) (hM : 2 ≤ M)
    (hw : w < p) (hN : N = M * p + w) (hV : (variesSet N p X Y).card ≤ 2) :
    (variesSet N p X Y).card = 2 ∧
    (∀ v ∈ variesSet N p X Y,
      v.2 ≤ w ∧ support X Y v.1 v.2 = 1 ∧ support X Y v.1 (M * p + v.2) = 0) ∧
    wordHeight X Y w = 1 ∧ wordHeight X Y (M * p - 1) = 1 ∧
    wordHeight X Y (p - 1) = 1 ∧ wordHeight X Y (N - p) = 1 ∧
    (0 < w → ∀ a ∈ variesSet N p X Y, ∀ b ∈ variesSet N p X Y, a ≠ b →
      ¬ (a.2 = 0 ∧ b.2 = 0) ∧ ¬ (a.2 = w ∧ b.2 = w)) := by
  have hMp : 2 * 2 ≤ M * p := Nat.mul_le_mul hM hp
  obtain ⟨a0, ha0⟩ : ∃ a0, M * p = a0 + 1 := ⟨M * p - 1, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, M = q + 1 := ⟨M - 1, by omega⟩
  have hqp : M * p = q * p + p := by rw [hq]; ring
  have hHpos : ∀ k, k < N → 1 ≤ wordHeight X Y k := fun k hk => h.height_pos k hk
  -- the tail of the span
  have hT1 : ∑ i ∈ Finset.range (w + 1), (Y (M * p + i) - X (M * p + i)) =
      - wordHeight X Y a0 := by
    have := sum_window X Y a0 (w + 1)
    rw [← ha0, show a0 + (w + 1) = N by omega, h.height_span] at this
    linarith
  -- Step 1: the windows `[0, w]` and `[M p, N]`
  have hπ1 : ∀ i < w + 1, M * p + i ≤ N ∧ (M * p + i) % p = i := fun i hi =>
    ⟨by omega, mod_shift M p i (by omega)⟩
  have hsum1 : ∑ a ∈ Finset.univ ×ˢ Finset.range (w + 1),
      pairDiff X Y (fun i => M * p + i) a = wordHeight X Y w + wordHeight X Y a0 := by
    rw [sum_pairDiff, Finset.sum_sub_distrib]
    rw [hT1]
    have : ∑ i ∈ Finset.range (w + 1), (Y i - X i) = wordHeight X Y w := rfl
    rw [this]; ring
  have hle1 : ∀ a ∈ Finset.univ ×ˢ Finset.range (w + 1),
      pairDiff X Y (fun i => M * p + i) a ≤ if a ∈ variesSet N p X Y then 1 else 0 := by
    intro a ha
    exact pairDiff_le h (L := w + 1) (by omega) (by omega) hπ1
      (by simpa using ha)
  have hg1 := sum_indic (N := N) (p := p) (X := X) (Y := Y) (L := w + 1)
  have hH1 := hHpos w (by omega)
  have hH2 := hHpos a0 (by omega)
  have hlt1 := Finset.sum_le_sum hle1
  have hc1 := Finset.card_filter_le (variesSet N p X Y) (fun a => a.2 < w + 1)
  have hfilt : (variesSet N p X Y).filter (fun a => a.2 < w + 1) = variesSet N p X Y :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  have hVcard : (variesSet N p X Y).card = 2 := by omega
  have hHw : wordHeight X Y w = 1 := by omega
  have hHa0 : wordHeight X Y a0 = 1 := by omega
  have heq1 : ∑ a ∈ Finset.univ ×ˢ Finset.range (w + 1), pairDiff X Y (fun i => M * p + i) a =
      ∑ a ∈ Finset.univ ×ˢ Finset.range (w + 1),
        (if a ∈ variesSet N p X Y then (1 : ℤ) else 0) := by omega
  have hpt1 := (Finset.sum_eq_sum_iff_of_le hle1).mp heq1
  have hmem : ∀ v ∈ variesSet N p X Y, v.2 ≤ w := by
    intro v hv
    have : v ∈ (variesSet N p X Y).filter (fun a => a.2 < w + 1) := by rw [hfilt]; exact hv
    have := (Finset.mem_filter.mp this).2
    omega
  have hdesc : ∀ v ∈ variesSet N p X Y,
      support X Y v.1 v.2 = 1 ∧ support X Y v.1 (M * p + v.2) = 0 := by
    intro v hv
    have hv2 := hmem v hv
    have hv3 : v ∈ Finset.univ ×ˢ Finset.range (w + 1) :=
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (by omega)⟩
    have h1 := hpt1 v hv3
    simp only [hv, ↓reduceIte] at h1
    have h2 := support_binary h v.1 (show v.2 ≤ N by have := hmem v hv; omega)
    have h3 := support_binary h v.1 (hπ1 v.2 (by have := hmem v hv; omega)).1
    unfold pairDiff at h1
    simp only at h1
    omega
  -- Step 2: the windows `[0, p - 1]` and `[N - p + 1, N]`
  have hHa0' : wordHeight X Y (M * p - 1) = 1 := by
    have : M * p - 1 = a0 := by omega
    rw [this]; exact hHa0
  have hπ2 : ∀ i < p, (if i ≤ w then M * p + i else q * p + i) ≤ N ∧
      (if i ≤ w then M * p + i else q * p + i) % p = i := by
    intro i hi
    by_cases hiw : i ≤ w
    · simp only [hiw, ↓reduceIte]; exact ⟨by omega, mod_shift M p i hi⟩
    · simp only [hiw, ↓reduceIte]; exact ⟨by omega, mod_shift q p i hi⟩
  have hsum2 : ∑ a ∈ Finset.univ ×ˢ Finset.range p,
      pairDiff X Y (fun i => if i ≤ w then M * p + i else q * p + i) a =
        wordHeight X Y (p - 1) + wordHeight X Y (N - p) := by
    rw [sum_pairDiff, Finset.sum_sub_distrib]
    have hp1 : ∑ i ∈ Finset.range p, (Y i - X i) = wordHeight X Y (p - 1) := by
      have : p - 1 + 1 = p := by omega
      simp only [wordHeight, this]
    rw [hp1]
    rw [sum_range_split (fun i => Y (if i ≤ w then M * p + i else q * p + i) -
      X (if i ≤ w then M * p + i else q * p + i)) (a := w + 1) (b := p) (by omega)]
    have hA : ∑ i ∈ Finset.range (w + 1), (Y (if i ≤ w then M * p + i else q * p + i) -
        X (if i ≤ w then M * p + i else q * p + i)) = - wordHeight X Y a0 := by
      rw [← hT1]
      refine Finset.sum_congr rfl fun i hi => ?_
      have : i ≤ w := by have := Finset.mem_range.mp hi; omega
      simp only [this, ↓reduceIte]
    have hB : ∑ j ∈ Finset.range (p - (w + 1)),
        (Y (if w + 1 + j ≤ w then M * p + (w + 1 + j) else q * p + (w + 1 + j)) -
          X (if w + 1 + j ≤ w then M * p + (w + 1 + j) else q * p + (w + 1 + j))) =
        wordHeight X Y a0 - wordHeight X Y (N - p) := by
      have := sum_window X Y (q * p + w) (p - (w + 1))
      rw [show q * p + w + (p - (w + 1)) = a0 by omega, show q * p + w = N - p by omega] at this
      rw [← this]
      refine Finset.sum_congr rfl fun j hj => ?_
      have h1 : ¬ (w + 1 + j ≤ w) := by omega
      simp only [h1, ↓reduceIte]
      have e : q * p + (w + 1 + j) = N - p + 1 + j := by omega
      rw [e]
    rw [hA, hB]; ring
  have hle2 : ∀ a ∈ Finset.univ ×ˢ Finset.range p,
      pairDiff X Y (fun i => if i ≤ w then M * p + i else q * p + i) a ≤
        if a ∈ variesSet N p X Y then 1 else 0 := by
    intro a ha
    exact pairDiff_le h (L := p) le_rfl (by omega) hπ2 (by simpa using ha)
  have hg2 := sum_indic (N := N) (p := p) (X := X) (Y := Y) (L := p)
  have hH3 := hHpos (p - 1) (by omega)
  have hH4 := hHpos (N - p) (by omega)
  have hlt2 := Finset.sum_le_sum hle2
  have hc2 := Finset.card_filter_le (variesSet N p X Y) (fun a => a.2 < p)
  have hHp : wordHeight X Y (p - 1) = 1 := by omega
  have hHNp : wordHeight X Y (N - p) = 1 := by omega
  -- exclusions
  have hexcl : 0 < w → ∀ a ∈ variesSet N p X Y, ∀ b ∈ variesSet N p X Y, a ≠ b →
      ¬ (a.2 = 0 ∧ b.2 = 0) ∧ ¬ (a.2 = w ∧ b.2 = w) := by
    intro hw0 a ha b hb hab
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    have da := hdesc _ ha
    have db := hdesc _ hb
    simp only at da db hab ⊢
    have hne : a2 = b2 → a1 ≠ b1 := fun e e' => hab (by rw [e, e'])
    constructor
    · rintro ⟨h1, h2⟩
      subst h1 h2
      have da2 := da.2
      have db2 := db.2
      simp only [add_zero] at da2 db2
      have key : Y (M * p) = 0 ∧ X (M * p) = 1 := by
        have hne' := hne rfl
        cases a1 <;> cases b1 <;>
          first | exact absurd rfl hne' | (simp only [support] at da2 db2; omega)
      have hs := wordHeight_succ X Y a0
      rw [← ha0, hHa0, key.1, key.2] at hs
      have := hHpos (M * p) (by omega)
      omega
    · rintro ⟨h1, h2⟩
      have da1 := da.1
      have db1 := db.1
      rw [h1] at da1
      rw [h2] at db1
      have hne' := hne (h1.trans h2.symm)
      have key : Y w = 1 ∧ X w = 0 := by
        cases a1 <;> cases b1 <;>
          first | exact absurd rfl hne' | (simp only [support] at da1 db1; omega)
      obtain ⟨w', hw'⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
      have hs := wordHeight_succ X Y w'
      rw [← hw', key.1, key.2] at hs
      have := hHpos w' (by omega)
      omega
  exact ⟨hVcard, fun v hv => ⟨hmem v hv, hdesc v hv⟩, hHw, hHa0', hHp, hHNp, hexcl⟩

/-- The two varying labeled residues, as a pair of distinct elements. -/
theorem two_slots_pair {M w : ℕ} (h : ClosedWord N X Y) (hp : 2 ≤ p) (hM : 2 ≤ M)
    (hw : w < p) (hN : N = M * p + w) (hV : (variesSet N p X Y).card ≤ 2) :
    ∃ a b : Label × ℕ, a ≠ b ∧ variesSet N p X Y = {a, b} :=
  Finset.card_eq_two.mp (two_slots_count h hp hM hw hN hV).1

/-! ## Non-vacuity

The row of `N` cells has the words `Y = (1, 0, …, 0)`, `X = (0, …, 0, 1)`: the labeled residues
`(Y, 0)` and `(X, N mod p)` vary and no others. -/

/-- The words of the row of `N` cells: `Y = 1` at `0` only, `X = 1` at `N` only. -/
def rowY (k : ℕ) : ℤ := if k = 0 then 1 else 0

/-- The words of the row of `N` cells. -/
def rowX (N k : ℕ) : ℤ := if k = N then 1 else 0

example : ClosedWord 4 (rowX 4) rowY ∧ (variesSet 4 2 (rowX 4) rowY).card = 2 := by
  refine ⟨⟨by norm_num, by simp [rowY, rowX], by simp [rowY, rowX], ?_, ?_, ?_⟩, by decide⟩
  · intro k hk1 hk; simp only [rowY, rowX]; split_ifs <;> simp
  · intro k hk; interval_cases k <;> simp [wordHeight, rowY, rowX]
  · simp [wordHeight, rowY, rowX]

example : ClosedWord 7 (rowX 7) rowY ∧ (variesSet 7 3 (rowX 7) rowY).card = 2 := by
  refine ⟨⟨by norm_num, by simp [rowY, rowX], by simp [rowY, rowX], ?_, ?_, ?_⟩, by decide⟩
  · intro k hk1 hk; simp only [rowY, rowX]; split_ifs <;> simp
  · intro k hk; interval_cases k <;> simp [wordHeight, rowY, rowX]
  · simp [wordHeight, rowY, rowX]

end SkewRestorationClock.Words
