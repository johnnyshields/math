/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.SortForm.DirectedSort

/-!
# The sorted words are connected

`subsec:reverse-sort` asks for the two sorted words to be connected.  Moving a bit from a position
`k` to a later position `j` lowers the heights exactly on `[k, j)`, by one.  So the sorted word is
connected when the height of `A` exceeds, at every place, the number of moved bits which straddle
it (`exists_sorted_word`).  When the maximum is placed before the minimum the heights can only
rise, and the same-horizon sort needs no condition (`sort_same_horizon`).
-/

namespace SkewExistenceAyb.PhaseCoords.SortForm

open PowerSeries Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Grids
open SkewExistenceAyb.Induction

/-- The pairs `k → (k / p + e) p + r₂` which move a bit of `A` and straddle the place `n`. -/
def straddle (A : Diagram) (p r₁ r₂ e n : ℕ) : Finset ℕ :=
  (range (n + 1)).filter fun k => k % p = r₁ ∧ n < (k / p + e) * p + r₂ ∧
    bit A .Y k = 1 ∧ bit A .Y ((k / p + e) * p + r₂) = 0

/-- **Connectedness of a sorted word.**  If at every place the height of `A` exceeds the number of
moved bits straddling it, the word with the minimum at the positions of `r₁` and the maximum at
their partners is the word of a connected skew diagram. -/
theorem exists_sorted_word {A : Diagram} (hA : IsConnectedSkew A) {N p r₁ r₂ e : ℕ}
    (sA : span A = N) (r₁p : r₁ < p) (r₂p : r₂ < p) (ne : r₁ ≠ r₂) (r₁0 : 0 < r₁)
    (r₂0 : 0 < r₂) (same : ∀ t, p * t + r₁ < N ↔ p * (t + e) + r₂ < N)
    (room : ∀ n < N, ((straddle A p r₁ r₂ e n).card : ℤ) < wordHeight (wordX A) (wordY A) n) :
    ∃ D : Diagram, IsConnectedSkew D ∧ span D = N ∧ (∀ k ≤ N, bit D .X k = bit A .X k) ∧
      ∀ k ≤ N, bit D .Y k =
        if k < N ∧ k % p = r₁ then min (bit A .Y k) (bit A .Y ((k / p + e) * p + r₂))
        else if k < N ∧ k % p = r₂ ∧ e ≤ k / p then
          max (bit A .Y ((k / p - e) * p + r₁)) (bit A .Y k)
        else bit A .Y k := by
  classical
  have p0 : 0 < p := by omega
  have cw := closedWord_wordX_wordY hA
  rw [sA] at cw
  have N0 : 0 < N := cw.pos
  set J : ℕ → ℕ := fun k => (k / p + e) * p + r₂ with hJ
  set I : ℕ → ℕ := fun k => (k / p - e) * p + r₁ with hI
  have res : ∀ m r, r < p → (m * p + r) % p = r ∧ (m * p + r) / p = m := by
    intro m r hr
    constructor
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ p0, Nat.div_eq_of_lt hr, Nat.zero_add]
  have back : ∀ k r, k % p = r → k / p * p + r = k := fun k r h => h ▸ Nat.div_add_mod' k p
  have Jlt : ∀ k, k < N → k % p = r₁ → J k < N := by
    intro k hk hr
    have h1 := (same (k / p)).1 (by rw [Nat.mul_comm, back k r₁ hr]; exact hk)
    rwa [Nat.mul_comm] at h1
  have Ilt : ∀ k, k < N → k % p = r₂ → e ≤ k / p → I k < N := by
    intro k hk hr he
    have h1 := (same (k / p - e)).2
      (by rw [Nat.sub_add_cancel he, Nat.mul_comm, back k r₂ hr]; exact hk)
    rwa [Nat.mul_comm] at h1
  have IJ : ∀ k, k % p = r₁ → I (J k) = k := fun k hr => by
    simp only [hI, hJ, (res (k / p + e) r₂ r₂p).2, Nat.add_sub_cancel]
    exact back k r₁ hr
  have JI : ∀ k, e ≤ k / p → k % p = r₂ → J (I k) = k := fun k he hr => by
    simp only [hI, hJ, (res (k / p - e) r₁ r₁p).2, Nat.sub_add_cancel he]
    exact back k r₂ hr
  have tJ : ∀ k, J k % p = r₂ ∧ e ≤ J k / p := fun k => by
    refine ⟨(res (k / p + e) r₂ r₂p).1, ?_⟩
    have h := (res (k / p + e) r₂ r₂p).2
    exact le_of_le_of_eq (Nat.le_add_left _ _) h.symm
  set Y : ℕ → ℤ := fun k =>
    if k < N ∧ k % p = r₁ then min (bit A .Y k) (bit A .Y (J k))
    else if k < N ∧ k % p = r₂ ∧ e ≤ k / p then max (bit A .Y (I k)) (bit A .Y k)
    else bit A .Y k with hY
  have yA : ∀ k, bit A .Y k = wordY A k := fun _ => rfl
  have bin : ∀ k, 0 < k → k < N → bit A .Y k = 0 ∨ bit A .Y k = 1 :=
    fun k k0 hk => (cw.binary k k0 hk).2
  have pos : ∀ k r, k % p = r → 0 < r → 0 < k := fun k r h r0 => by
    refine Nat.pos_of_ne_zero fun c => ?_
    rw [c, Nat.zero_mod] at h
    omega
  -- the moved bits
  set d : ℕ → ℤ := fun k => if bit A .Y k = 1 ∧ bit A .Y (J k) = 0 then 1 else 0 with hd
  have d0 : ∀ k, 0 ≤ d k := fun k => by
    simp only [hd]
    split_ifs <;> omega
  set S := (range N).filter (fun k => k % p = r₁) with hS
  have memS : ∀ k, k ∈ S ↔ k < N ∧ k % p = r₁ := fun k => by rw [hS, mem_filter, mem_range]
  have moved : ∀ k < N, k % p = r₁ →
      min (bit A .Y k) (bit A .Y (J k)) = bit A .Y k - d k ∧
        max (bit A .Y k) (bit A .Y (J k)) = bit A .Y (J k) + d k := by
    intro k hk hr
    have Jk := Jlt k hk hr
    have h1 := bin k (pos k r₁ hr r₁0) hk
    have h2 := bin (J k) (pos _ r₂ (tJ k).1 r₂0) Jk
    simp only [hd]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
  clear_value d
  have delta : ∀ i, Y i - wordY A i =
      (if i < N ∧ i % p = r₂ ∧ e ≤ i / p then d (I i) else 0)
        - (if i < N ∧ i % p = r₁ then d i else 0) := by
    intro i
    rw [← yA]
    by_cases h1 : i < N ∧ i % p = r₁
    · have n2 : ¬(i < N ∧ i % p = r₂ ∧ e ≤ i / p) := fun h => ne (h1.2.symm.trans h.2.1)
      simp only [hY, ite_eq_left h1, ite_eq_right n2, (moved i h1.1 h1.2).1]
      ring
    by_cases h2 : i < N ∧ i % p = r₂ ∧ e ≤ i / p
    · have Ii := Ilt i h2.1 h2.2.1 h2.2.2
      have h := (moved (I i) Ii (res (i / p - e) r₁ r₁p).1).2
      rw [JI i h2.2.2 h2.2.1] at h
      simp only [hY, ite_eq_right h1, ite_eq_left h2, h]
      ring
    simp only [hY, ite_eq_right h1, ite_eq_right h2, sub_self]
  have total : ∀ n, ∑ i ∈ range (n + 1), (Y i - wordY A i)
      = (∑ k ∈ S, if J k ≤ n then d k else 0) - ∑ k ∈ S, if k ≤ n then d k else 0 := by
    intro n
    rw [sum_congr rfl fun i _ => delta i, sum_sub_distrib]
    congr 1
    · rw [← sum_filter, ← sum_filter]
      symm
      refine sum_bij' (fun k _ => J k) (fun i _ => I i) (fun k hk => ?_) (fun i hi => ?_)
        (fun k hk => ?_) (fun i hi => ?_) (fun k hk => ?_)
      · rw [mem_filter, memS] at hk
        rw [mem_filter, mem_range]
        exact ⟨Nat.lt_succ_of_le hk.2, Jlt k hk.1.1 hk.1.2, tJ k⟩
      · rw [mem_filter, mem_range] at hi
        rw [mem_filter, memS, JI i hi.2.2.2 hi.2.2.1]
        exact ⟨⟨Ilt i hi.2.1 hi.2.2.1 hi.2.2.2, (res (i / p - e) r₁ r₁p).1⟩,
          Nat.le_of_lt_succ hi.1⟩
      · rw [mem_filter, memS] at hk
        exact IJ k hk.1.2
      · rw [mem_filter] at hi
        exact JI i hi.2.2.2 hi.2.2.1
      · rw [mem_filter, memS] at hk
        rw [IJ k hk.1.2]
    · rw [← sum_filter, ← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext k
      simp only [mem_filter, mem_range, memS, Nat.lt_succ_iff]
      tauto
  have ht : ∀ n, wordHeight (wordX A) Y n
      = wordHeight (wordX A) (wordY A) n + ∑ i ∈ range (n + 1), (Y i - wordY A i) := fun n => by
    rw [wordHeight, wordHeight, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have closed : ClosedWord N (wordX A) Y := by
    have Y0 : Y 0 = wordY A 0 := by
      have n1 : ¬(0 < N ∧ 0 % p = r₁) := by rw [Nat.zero_mod]; omega
      have n2 : ¬(0 < N ∧ 0 % p = r₂ ∧ e ≤ 0 / p) := by rw [Nat.zero_mod]; omega
      simp only [hY, ite_eq_right n1, ite_eq_right n2, yA]
    have YN : Y N = wordY A N := by
      simp only [hY, lt_irrefl, false_and, ↓reduceIte, yA]
    refine ⟨N0, ⟨Y0.trans cw.cap_zero.1, cw.cap_zero.2⟩, ⟨YN.trans cw.cap_span.1, cw.cap_span.2⟩,
      fun k k1 hk => ⟨(cw.binary k k1 hk).1, ?_⟩, fun n hn => ?_, ?_⟩
    · have h0 := bin k k1 hk
      simp only [hY]
      split_ifs with h1 h2
      · have Jk := Jlt k hk h1.2
        have h3 := bin (J k) (pos _ r₂ (tJ k).1 r₂0) Jk
        rcases h0 with h0 | h0 <;> rcases h3 with h3 | h3 <;> simp [h0, h3]
      · have Ik := Ilt k hk h2.2.1 h2.2.2
        have h3 := bin (I k) (pos _ r₁ (res (k / p - e) r₁ r₁p).1 r₁0) Ik
        rcases h0 with h0 | h0 <;> rcases h3 with h3 | h3 <;> simp [h0, h3]
      · exact h0
    · have low : -((straddle A p r₁ r₂ e n).card : ℤ)
          ≤ (∑ k ∈ S, if J k ≤ n then d k else 0) - ∑ k ∈ S, if k ≤ n then d k else 0 := by
        have card : ((straddle A p r₁ r₂ e n).card : ℤ)
            = ∑ k ∈ S, if k ≤ n ∧ n < J k then d k else 0 := by
          have set_eq : straddle A p r₁ r₂ e n
              = S.filter fun k => (k ≤ n ∧ n < J k) ∧ bit A .Y k = 1 ∧ bit A .Y (J k) = 0 := by
            ext k
            simp only [straddle, mem_filter, mem_range, memS, Nat.lt_succ_iff, hJ]
            constructor
            · rintro ⟨h1, h2, h3, h4⟩
              exact ⟨⟨by omega, h2⟩, ⟨h1, h3⟩, h4⟩
            · rintro ⟨⟨-, h2⟩, ⟨h1, h3⟩, h4⟩
              exact ⟨h1, h2, h3, h4⟩
          rw [set_eq, card_filter, Nat.cast_sum]
          refine sum_congr rfl fun k _ => ?_
          by_cases h : k ≤ n ∧ n < J k
          · rw [ite_eq_left h]
            simp only [hd, h, and_self, true_and, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
          · rw [ite_eq_right h, ite_eq_right fun c => h c.1, Nat.cast_zero]
        rw [card, ← sum_sub_distrib, ← sum_neg_distrib]
        refine sum_le_sum fun k _ => ?_
        have := d0 k
        split_ifs <;> omega
      have := room n hn
      rw [ht, total]
      omega
    · rw [ht, cw.height_span, total, zero_add, sub_eq_zero]
      refine sum_congr rfl fun k hk => ?_
      rw [memS] at hk
      have Jk := Jlt k hk.1 hk.2
      rw [ite_eq_left Jk.le, ite_eq_left hk.1.le]
  obtain ⟨D, hD, sD, wD, -⟩ := exists_connectedSkew_of_closedWord closed
  refine ⟨D, hD, sD, fun k hk => ?_, fun k hk => ?_⟩
  · change 1 - wordX D k = 1 - wordX A k
    rw [(wD k hk).1]
  · exact (wD k hk).2

/-- **The sort of two slots**, with the connectedness of the sorted words proved.  `A → B` is
coequal with ratio on the `p`-grid, and on both words the height exceeds the number of moved bits
straddling each place.  Then there are connected words `D`, `E` carrying the sorted lists, `D`, `E`
are coequal and the ratio of `D → E` is on the `p`-grid. -/
theorem exists_sort {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (co : cellSchur A = cellSchur B) {N p r₁ r₂ e : ℕ} (sA : span A = N) (r₁p : r₁ < p)
    (r₂p : r₂ < p) (ne : r₁ ≠ r₂) (r₁0 : 0 < r₁) (r₂0 : 0 < r₂) (end₁ : N % p ≠ r₁)
    (end₂ : N % p ≠ r₂) (same : ∀ t, p * t + r₁ < N ↔ p * (t + e) + r₂ < N)
    (grid : ∀ j ≤ N, ¬p ∣ j → coeff j (ratio hA hB) = 0)
    (roomA : ∀ n < N, ((straddle A p r₁ r₂ e n).card : ℤ) < wordHeight (wordX A) (wordY A) n)
    (roomB : ∀ n < N, ((straddle B p r₁ r₂ e n).card : ℤ) < wordHeight (wordX B) (wordY B) n) :
    ∃ (D E : Diagram) (hD : IsConnectedSkew D) (hE : IsConnectedSkew E),
      span D = N ∧ span E = N ∧ (∀ k ≤ N, bit D .X k = bit A .X k) ∧
      (∀ k ≤ N, bit E .X k = bit B .X k) ∧
      (∀ k ≤ N, bit D .Y k =
        if k < N ∧ k % p = r₁ then min (bit A .Y k) (bit A .Y ((k / p + e) * p + r₂))
        else if k < N ∧ k % p = r₂ ∧ e ≤ k / p then
          max (bit A .Y ((k / p - e) * p + r₁)) (bit A .Y k)
        else bit A .Y k) ∧
      (∀ k ≤ N, bit E .Y k =
        if k < N ∧ k % p = r₁ then min (bit B .Y k) (bit B .Y ((k / p + e) * p + r₂))
        else if k < N ∧ k % p = r₂ ∧ e ≤ k / p then
          max (bit B .Y ((k / p - e) * p + r₁)) (bit B .Y k)
        else bit B .Y k) ∧
      cellSchur D = cellSchur E ∧ ∀ j ≤ N, ¬p ∣ j → coeff j (ratio hD hE) = 0 := by
  have sB : span B = N := (coequal_invariants hA hB co).1.symm.trans sA
  obtain ⟨D, hD, sD, DX, DY⟩ := exists_sorted_word hA sA r₁p r₂p ne r₁0 r₂0 same roomA
  obtain ⟨E, hE, sE, EX, EY⟩ := exists_sorted_word hB sB r₁p r₂p ne r₁0 r₂0 same roomB
  have h := sort_coequal_shift hA hB hD hE co sA sD sE r₁p r₂p ne r₁0 r₂0 end₁ end₂ same grid
    DX EX DY EY
  exact ⟨D, E, hD, hE, sD, sE, DX, EX, DY, EY, h⟩

/-- With the maximum placed before the minimum no moved bit straddles any place. -/
theorem straddle_eq_empty {A : Diagram} {p r₁ r₂ : ℕ} (h : r₂ < r₁) (n : ℕ) :
    straddle A p r₁ r₂ 0 n = ∅ := by
  refine filter_eq_empty_iff.2 fun k hk h => ?_
  obtain ⟨h1, h2, -⟩ := h
  rw [mem_range] at hk
  have := Nat.div_add_mod' k p
  rw [Nat.add_zero] at h2
  omega

/-- **The same-horizon sort**: with the maximum on the smaller residue `r₂ < r₁` the sorted words
are always connected, and the sorted pair is coequal with ratio on the `p`-grid. -/
theorem sort_same_horizon {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (co : cellSchur A = cellSchur B) {N p r₁ r₂ : ℕ} (sA : span A = N) (r₁p : r₁ < p)
    (lt : r₂ < r₁) (r₂0 : 0 < r₂) (end₁ : N % p ≠ r₁) (end₂ : N % p ≠ r₂)
    (same : ∀ t, p * t + r₁ < N ↔ p * t + r₂ < N)
    (grid : ∀ j ≤ N, ¬p ∣ j → coeff j (ratio hA hB) = 0) :
    ∃ (D E : Diagram) (hD : IsConnectedSkew D) (hE : IsConnectedSkew E),
      span D = N ∧ span E = N ∧ (∀ k ≤ N, bit D .X k = bit A .X k) ∧
      (∀ k ≤ N, bit E .X k = bit B .X k) ∧
      (∀ k ≤ N, bit D .Y k =
        if k < N ∧ k % p = r₁ then min (bit A .Y k) (bit A .Y (k / p * p + r₂))
        else if k < N ∧ k % p = r₂ then max (bit A .Y (k / p * p + r₁)) (bit A .Y k)
        else bit A .Y k) ∧
      (∀ k ≤ N, bit E .Y k =
        if k < N ∧ k % p = r₁ then min (bit B .Y k) (bit B .Y (k / p * p + r₂))
        else if k < N ∧ k % p = r₂ then max (bit B .Y (k / p * p + r₁)) (bit B .Y k)
        else bit B .Y k) ∧
      cellSchur D = cellSchur E ∧ ∀ j ≤ N, ¬p ∣ j → coeff j (ratio hD hE) = 0 := by
  have sB : span B = N := (coequal_invariants hA hB co).1.symm.trans sA
  have room : ∀ C : Diagram, IsConnectedSkew C → span C = N → ∀ n < N,
      ((straddle C p r₁ r₂ 0 n).card : ℤ) < wordHeight (wordX C) (wordY C) n := by
    intro C hC sC n hn
    rw [straddle_eq_empty lt]
    exact (closedWord_wordX_wordY hC).height_pos n (sC.symm ▸ hn)
  have h := exists_sort hA hB co (e := 0) sA r₁p (lt.trans r₁p) lt.ne' (r₂0.trans lt) r₂0 end₁ end₂
    same grid (room A hA sA) (room B hB sB)
  simpa only [Nat.add_zero, Nat.sub_zero, zero_le, and_true] using h

end SkewExistenceAyb.PhaseCoords.SortForm
