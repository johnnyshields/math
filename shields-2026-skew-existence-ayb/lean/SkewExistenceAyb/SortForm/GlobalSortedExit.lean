/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.SortForm.OperandChoice
import SkewExistenceAyb.Grids.SlotCounts

/-!
# The chart of a strictly sorted pair

`subsec:sort`, `subsec:reverse-sort` and `prop:exact-grid`. Balanced padding does not change
the nonconstant lists, so the padded pair of a minimal counterexample is again minimal. An
incomparable same-horizon sort does not lengthen the lists, keeps the first quantity of
`eq:sort-order` and, at equal length, strictly increases the second. Hence the sorted pair has a
common template at its exact divisor.
-/

namespace SkewExistenceAyb.PhaseCoords.SortForm

open PowerSeries Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Grids
open SkewExistenceAyb.Induction SkewExistenceAyb.Classification

/-! ## The size data of the padded pair -/

/-- Constancy of a slot depends only on its horizon and its bits through the horizon. -/
private theorem slotConstant_congr {A B C D : Diagram} {p q : ℕ} {x y : Label × ℕ}
    (hor : horizon (span A) p x.2 = horizon (span C) q y.2)
    (bits : ∀ t ≤ horizon (span C) q y.2,
      bit A x.1 (p * t + x.2) = bit C y.1 (q * t + y.2) ∧
        bit B x.1 (p * t + x.2) = bit D y.1 (q * t + y.2)) :
    SlotConstant A B p x ↔ SlotConstant C D q y := by
  unfold SlotConstant
  rw [hor]
  refine exists_congr fun c => forall₂_congr fun t ht => ?_
  rw [(bits t ht).1, (bits t ht).2]

/-- A list without repeated items has at most one position for each item. -/
private theorem idxOf_item {α : Type*} [BEq α] [LawfulBEq α] {L : List (Option α)}
    (nd : L.reduceOption.Nodup) {i : ℕ} {x : α} (hi : L[i]? = some (some x)) :
    L.idxOf (some x) = i := by
  have mem := List.mem_of_getElem? hi
  have lt := List.idxOf_lt_length_iff.2 mem
  obtain ⟨il, ei⟩ := List.getElem?_eq_some_iff.1 hi
  have pw := List.pairwise_iff_getElem.1 (List.pairwise_filterMap.1 nd)
  have ej : L[L.idxOf (some x)] = some x := List.getElem_idxOf lt
  rcases lt_trichotomy (L.idxOf (some x)) i with h | h | h
  · exact (pw _ _ lt il h x ej x ei rfl).elim
  · exact h
  · exact (pw _ _ il lt h x ei x ej rfl).elim

/-- A padded block outside the listed first-label items is independent of the word and age. -/
private theorem padBit_unlisted (p J : ℕ) (L : List (Option (Label × ℕ))) (l : Label) (s : ℕ)
    (unlisted : l = .Y → J ≤ s → ∀ x, L[s - J]? ≠ some (some x)) :
    ∃ c : ℤ, ∀ (C : Diagram) (t : ℕ), padBit C p J L l t s = c := by
  by_cases low : s < J
  · exact ⟨1, fun C t => ite_eq_left low⟩
  by_cases high : s < J + L.length
  swap
  · exact ⟨0, fun C t => by rw [padBit, ite_eq_right low, ite_eq_right high]⟩
  rcases e : (L[s - J]?).join with _ | x
  · refine ⟨if l = .Y then 1 else 0, fun C t => ?_⟩
    rw [padBit, ite_eq_right low, ite_eq_left high, e]
  · have hl : l ≠ .Y := fun hl =>
      unlisted hl (not_lt.1 low) x (Option.join_eq_some_iff.1 e)
    refine ⟨1, fun C t => ?_⟩
    rw [padBit, ite_eq_right low, ite_eq_left high, e]
    exact ite_eq_right hl

/-- **Balanced padding preserves minimality.** The nonconstant lists of the padded pair are
exactly the listed lists of the original pair, with the same horizons and bits. -/
theorem SortPadding.isMinimal {N p : ℕ} {C C' : Diagram}
    {LF LS : List (Option (Label × ℕ))} (P : SortPadding N p C C' LF LS)
    (h : IsMinimal N C C' p) (ndF : LF.reduceOption.Nodup) (ndS : LS.reduceOption.Nodup)
    (memF : ∀ x, some x ∈ LF ↔ x ∈ varying C C' p ∧ x.2 ≤ span C % p)
    (memS : ∀ x, some x ∈ LS ↔ x ∈ varying C C' p ∧ span C % p < x.2) :
    IsMinimal N P.A P.B P.q := by
  classical
  have p0 := Nat.zero_lt_of_lt h.one_lt
  have q0 := Nat.zero_lt_of_lt P.counterexample.one_lt
  have M0 := h.toCounterexample.blocks_pos
  have fullRoom := P.fullRoom
  have shortRoom := P.shortRoom
  have Fq : P.F - 1 < P.q := by omega
  have div : span P.A / P.q = span C / p := by
    rw [P.spanA, Nat.mul_add_div q0, Nat.div_eq_of_lt Fq, add_zero]
  have width : span P.A % P.q = P.F - 1 := by
    rw [P.spanA, Nat.mul_add_mod, Nat.mod_eq_of_lt Fq]
  have fits {s t : ℕ} (sq : s < P.q) (ht : t ≤ horizon (span P.A) P.q s) :
      P.q * t + s ≤ span P.A :=
    (age_le_horizon q0 sq (div ▸ M0)).1 ht
  have listed : ∀ x ∈ varying C C' p, P.placedSlot x ∈ varying P.A P.B P.q ∧
      slotData P.A P.B P.q (P.placedSlot x) = slotData C C' p x := by
    intro x hx
    obtain ⟨hs, family, -⟩ := P.placedSlot_data memF memS hx
    have sq := mem_slots.1 hs
    have side : (P.placedSlot x).2 ≤ span P.A % P.q ↔ x.2 ≤ span C % p := by
      rw [width]
      split_ifs at family with f
      · exact iff_of_true family.le f
      · exact iff_of_false (by omega) f
    have hor : horizon (span P.A) P.q (P.placedSlot x).2 = horizon (span C) p x.2 := by
      simp only [horizon, side, div]
    have bits : ∀ t ≤ horizon (span C) p x.2,
        bit P.A (P.placedSlot x).1 (P.q * t + (P.placedSlot x).2) =
            bit C x.1 (p * t + x.2) ∧
          bit P.B (P.placedSlot x).1 (P.q * t + (P.placedSlot x).2) =
            bit C' x.1 (p * t + x.2) := by
      intro t ht
      have le := fits sq (hor.symm ▸ ht)
      by_cases f : x.2 ≤ span C % p
      · have m := (memF x).2 ⟨hx, f⟩
        have get : LF[LF.idxOf (some x)]? = some (some x) := by
          rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.2 m), List.getElem_idxOf]
        have data := (P.item false (i := LF.idxOf (some x)) (x := x) get).2.2.2 t
        simp only [SortPadding.placedSlot, f, ↓reduceIte] at le ⊢
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at data
        exact data le
      · have m := (memS x).2 ⟨hx, lt_of_not_ge f⟩
        have get : LS[LS.idxOf (some x)]? = some (some x) := by
          rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.2 m), List.getElem_idxOf]
        have data := (P.item true (i := LS.idxOf (some x)) (x := x) get).2.2.2 t
        simp only [SortPadding.placedSlot, f, ↓reduceIte] at le ⊢
        simp only [↓reduceIte] at data
        exact data le
    refine ⟨mem_varying.2 ⟨sq, fun c => (mem_varying.1 hx).2
      ((slotConstant_congr hor bits).1 c)⟩, ?_⟩
    simp only [slotData, hor]
    refine Prod.ext (decide_eq_decide.2 (not_congr side)) (funext fun t => ?_)
    dsimp only
    split_ifs with ht
    · rw [(bits t ht).1, (bits t ht).2]
    · rfl
  have image : varying P.A P.B P.q = (varying C C' p).image P.placedSlot := by
    refine Subset.antisymm (fun y hy => ?_) (fun y hy => ?_)
    swap
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      exact (listed x hx).1
    obtain ⟨l, s⟩ := y
    obtain ⟨sq, nc⟩ := mem_varying.1 hy
    change s < P.q at sq
    by_contra out
    apply nc
    by_cases sF : s < P.F
    · have un : l = .Y → 2 * p + 1 ≤ s → ∀ x, LF[s - (2 * p + 1)]? ≠ some (some x) := by
        intro hl Js x get
        have m := (memF x).1 (List.mem_of_getElem? get)
        refine out (mem_image.2 ⟨x, m.1, ?_⟩)
        rw [SortPadding.placedSlot, ite_eq_left m.2, idxOf_item ndF get, hl,
          Nat.add_sub_cancel' Js]
      obtain ⟨c, hc⟩ := padBit_unlisted p _ LF l s un
      refine ⟨c, fun t ht => ?_⟩
      have data := P.fullBits l t s sF (fits sq ht)
      exact ⟨data.1.trans (hc C t), data.2.trans (hc C' t)⟩
    · obtain ⟨u, rfl⟩ : ∃ u, s = P.F + u := ⟨s - P.F, by omega⟩
      have un : l = .Y → 2 * p + 1 ≤ u → ∀ x, LS[u - (2 * p + 1)]? ≠ some (some x) := by
        intro hl Js x get
        have m := (memS x).1 (List.mem_of_getElem? get)
        refine out (mem_image.2 ⟨x, m.1, ?_⟩)
        rw [SortPadding.placedSlot, ite_eq_right (not_le_of_gt m.2), idxOf_item ndS get, hl,
          Nat.add_sub_cancel' Js]
      obtain ⟨c, hc⟩ := padBit_unlisted p _ LS l u un
      refine ⟨c, fun t ht => ?_⟩
      have data := P.shortBits l t u sq (fits sq ht)
      exact ⟨data.1.trans (hc C t), data.2.trans (hc C' t)⟩
  have transfer (G : Bool × (ℕ → ℤ × ℤ) → ℤ) :
      ∑ y ∈ varying P.A P.B P.q, G (slotData P.A P.B P.q y) =
        ∑ x ∈ varying C C' p, G (slotData C C' p x) := by
    rw [image, sum_image (P.placedSlot_injOn memF memS)]
    exact sum_congr rfl fun x hx => by rw [(listed x hx).2]
  refine h.padded P.counterexample div ?_ ?_ ?_
  · unfold listLength
    rw [div, image, sum_image (P.placedSlot_injOn memF memS)]
    exact sum_congr rfl fun x hx => by rw [(listed x hx).2]
  · unfold sortFirst
    rw [div]
    exact transfer fun d => ∑ i ∈ range (lastAge (span C / p) d.1 + 1),
      (2 * (i : ℤ) + (if d.1 then 1 else 0) - (span C / p : ℕ)) *
        ((2 * (d.2 i).1 - 1) + (2 * (d.2 i).2 - 1))
  · unfold sortSecond
    rw [div]
    exact transfer fun d =>
      (∑ i ∈ range (lastAge (span C / p) d.1 + 1), (2 * (d.2 i).1 - 1)) ^ 2
        + (∑ i ∈ range (lastAge (span C / p) d.1 + 1), (2 * (d.2 i).2 - 1)) ^ 2

/-! ## The score of an incomparable same-horizon sort -/

/-- The population of a slot, read by ages. -/
private theorem slot_sum_ages (C : Diagram) (l : Label) {q r : ℕ} (rq : r < q)
    (M0 : 0 < span C / q) :
    ∑ k ∈ range (span C + 1) with k % q = r, bit C l k =
      ∑ t ∈ range (horizon (span C) q r + 1), bit C l (q * t + r) := by
  have q0 := Nat.zero_lt_of_lt rq
  have set : (range (span C + 1)).filter (fun k => k % q = r) =
      (range (horizon (span C) q r + 1)).image (fun t => q * t + r) := by
    ext k
    simp only [mem_filter, mem_range, mem_image, Nat.lt_succ_iff]
    constructor
    · rintro ⟨le, mod⟩
      have dec : q * (k / q) + r = k := mod ▸ Nat.div_add_mod k q
      exact ⟨k / q, (age_le_horizon q0 rq M0).2 (dec.symm ▸ le), dec⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(age_le_horizon q0 rq M0).1 ht,
        by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt rq]⟩
  rw [set, sum_image]
  intro a _ b _ e
  exact Nat.eq_of_mul_eq_mul_left q0 (Nat.add_right_cancel e)

/-- The ages at which the list of `x` exceeds that of `y`, on one of the two words. -/
def Exceeds (A B : Diagram) (q h r₁ r₂ : ℕ) : Prop :=
  ∃ t ≤ h, bit A .Y (q * t + r₂) < bit A .Y (q * t + r₁) ∨
    bit B .Y (q * t + r₂) < bit B .Y (q * t + r₁)

/-- The second quantity of `eq:sort-order` increases strictly when two lists with equal sums on the
two words are replaced by their minimum and maximum, and neither list was contained in the
other. The minimum has equal sums on the two words. -/
private theorem sort_score_lt (s : Finset ℕ) (n : ℤ) (a₁ a₂ b₁ b₂ : ℕ → ℤ)
    (old₁ : ∑ t ∈ s, a₁ t = ∑ t ∈ s, b₁ t) (old₂ : ∑ t ∈ s, a₂ t = ∑ t ∈ s, b₂ t)
    (new : ∑ t ∈ s, min (a₁ t) (a₂ t) = ∑ t ∈ s, min (b₁ t) (b₂ t))
    (first : ∃ t ∈ s, a₂ t < a₁ t ∨ b₂ t < b₁ t)
    (second : ∃ t ∈ s, a₁ t < a₂ t ∨ b₁ t < b₂ t) :
    (2 * ∑ t ∈ s, a₁ t - n) ^ 2 + (2 * ∑ t ∈ s, b₁ t - n) ^ 2 +
        ((2 * ∑ t ∈ s, a₂ t - n) ^ 2 + (2 * ∑ t ∈ s, b₂ t - n) ^ 2) <
      (2 * ∑ t ∈ s, min (a₁ t) (a₂ t) - n) ^ 2 + (2 * ∑ t ∈ s, min (b₁ t) (b₂ t) - n) ^ 2 +
        ((2 * ∑ t ∈ s, max (a₁ t) (a₂ t) - n) ^ 2 +
          (2 * ∑ t ∈ s, max (b₁ t) (b₂ t) - n) ^ 2) := by
  have total (c d : ℕ → ℤ) : ∑ t ∈ s, max (c t) (d t) =
      ∑ t ∈ s, c t + ∑ t ∈ s, d t - ∑ t ∈ s, min (c t) (d t) := by
    rw [eq_sub_iff_add_eq', ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun t _ => min_add_max _ _
  have strict : (∑ t ∈ s, min (a₁ t) (a₂ t)) < ∑ t ∈ s, a₁ t := by
    obtain ⟨t, ht, gt | gt⟩ := first
    · exact sum_lt_sum (fun _ _ => min_le_left _ _) ⟨t, ht, (min_le_right _ _).trans_lt gt⟩
    · rw [new, old₁]
      exact sum_lt_sum (fun _ _ => min_le_left _ _) ⟨t, ht, (min_le_right _ _).trans_lt gt⟩
  have strict' : (∑ t ∈ s, min (a₁ t) (a₂ t)) < ∑ t ∈ s, a₂ t := by
    obtain ⟨t, ht, gt | gt⟩ := second
    · exact sum_lt_sum (fun _ _ => min_le_right _ _) ⟨t, ht, (min_le_left _ _).trans_lt gt⟩
    · rw [new, old₂]
      exact sum_lt_sum (fun _ _ => min_le_right _ _) ⟨t, ht, (min_le_left _ _).trans_lt gt⟩
  rw [total a₁, total b₁, ← old₁, ← old₂, ← new]
  have gain := mul_pos (sub_pos.2 strict) (sub_pos.2 strict')
  nlinarith only [gain]

/-- **The sorted pair has a chart.** Sorting two incomparable lists of the same horizon of a
minimal counterexample, with a nonzero retained lag `q * a`, produces a pair with a common
template at its exact divisor. That divisor is a multiple of `q` dividing the lag. -/
theorem SameAgeSorted.commonTemplate_of_incomparable {N p : ℕ} {C C' : Diagram}
    {LF LS : List (Option (Label × ℕ))} {P : SortPadding N p C C' LF LS} {r₁ r₂ a : ℕ}
    (S : SameAgeSorted P r₁ r₂ a) (h : IsMinimal N P.A P.B P.q)
    (lt : r₂ < r₁) (r₁q : r₁ < P.q) (inside : r₁ < P.F - 1 ∨ P.F ≤ r₂)
    (first : Exceeds P.A P.B P.q (horizon (span P.A) P.q r₁) r₁ r₂)
    (second : Exceeds P.A P.B P.q (horizon (span P.A) P.q r₁) r₂ r₁) :
    P.q ∣ gridDivisor S.hD S.hE ∧ gridDivisor S.hD S.hE ∣ P.q * a ∧
      CommonTemplate (gridDivisor S.hD S.hE) S.D S.E := by
  classical
  have q0 := Nat.zero_lt_of_lt r₁q
  have r₂q := lt.trans r₁q
  have M0 := h.toCounterexample.blocks_pos
  have shortRoom := P.shortRoom
  have Fq : P.F - 1 < P.q := by omega
  have width : span P.A % P.q = P.F - 1 := by
    rw [P.spanA, Nat.mul_add_mod, Nat.mod_eq_of_lt Fq]
  have horEq : horizon (span P.A) P.q r₂ = horizon (span P.A) P.q r₁ := by
    have side : r₂ ≤ P.F - 1 ↔ r₁ ≤ P.F - 1 := by
      have fullRoom := P.fullRoom
      omega
    simp only [horizon, width, side]
  set H := horizon (span P.A) P.q r₁ with hH
  have fits {r t : ℕ} (rq : r < P.q) (ht : t ≤ horizon (span P.A) P.q r) :
      P.q * t + r ≤ span P.A :=
    (age_le_horizon q0 rq M0).1 ht
  have fullRoom := P.fullRoom
  have off₁ : r₁ ≠ span P.A % P.q := by rw [width]; omega
  have off₂ : r₂ ≠ span P.A % P.q := by rw [width]; omega
  have below {r t : ℕ} (rq : r < P.q) (off : r ≠ span P.A % P.q)
      (le : P.q * t + r ≤ span P.A) : P.q * t + r < span P.A := by
    refine lt_of_le_of_ne le fun e => off ?_
    rw [← e, Nat.mul_add_mod, Nat.mod_eq_of_lt rq]
  have modq (r t : ℕ) (rq : r < P.q) : (P.q * t + r) % P.q = r := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt rq]
  have divq (r t : ℕ) (rq : r < P.q) : (P.q * t + r) / P.q * P.q = P.q * t := by
    rw [Nat.mul_add_div q0, Nat.div_eq_of_lt rq, add_zero, mul_comm]
  -- the sorted bits, age by age
  have sorted (Z W : Diagram)
      (ZX : ∀ n ≤ span P.A, bit Z .X n = bit W .X n)
      (ZY : ∀ n ≤ span P.A, bit Z .Y n =
        if n < span P.A ∧ n % P.q = r₁ then min (bit W .Y n) (bit W .Y (n / P.q * P.q + r₂))
        else if n < span P.A ∧ n % P.q = r₂ then
          max (bit W .Y (n / P.q * P.q + r₁)) (bit W .Y n)
        else bit W .Y n) :
      (∀ t ≤ H, bit Z .Y (P.q * t + r₁) =
          min (bit W .Y (P.q * t + r₁)) (bit W .Y (P.q * t + r₂))) ∧
      (∀ t ≤ H, bit Z .Y (P.q * t + r₂) =
          max (bit W .Y (P.q * t + r₁)) (bit W .Y (P.q * t + r₂))) ∧
      ∀ x : Label × ℕ, x.2 < P.q → x ≠ (.Y, r₁) → x ≠ (.Y, r₂) →
        ∀ t ≤ horizon (span P.A) P.q x.2,
          bit Z x.1 (P.q * t + x.2) = bit W x.1 (P.q * t + x.2) := by
    refine ⟨fun t ht => ?_, fun t ht => ?_, fun x xq n₁ n₂ t ht => ?_⟩
    · have le := fits r₁q ht
      rw [ZY _ le, ite_eq_left ⟨below r₁q off₁ le, modq _ _ r₁q⟩, divq _ _ r₁q]
    · have le := fits r₂q (horEq.symm ▸ ht)
      rw [ZY _ le, ite_eq_right (fun e => lt.ne ((modq _ _ r₂q).symm.trans e.2)),
        ite_eq_left ⟨below r₂q off₂ le, modq _ _ r₂q⟩, divq _ _ r₂q]
    · have le := fits xq ht
      obtain ⟨l, r⟩ := x
      change r < P.q at xq
      cases l
      · exact ZX _ le
      have m := modq r t xq
      change bit Z .Y (P.q * t + r) = bit W .Y (P.q * t + r)
      change P.q * t + r ≤ span P.A at le
      rw [ZY _ le, ite_eq_right (fun e => n₁ (by rw [← m, e.2])),
        ite_eq_right (fun e => n₂ (by rw [← m, e.2]))]
  obtain ⟨D₁, D₂, Drest⟩ := sorted S.D P.A S.DX S.DY
  obtain ⟨E₁, E₂, Erest⟩ := sorted S.E P.B S.EX S.EY
  set o₁ : Label × ℕ := (.Y, r₁) with ho₁
  set o₂ : Label × ℕ := (.Y, r₂) with ho₂
  have ne : o₁ ≠ o₂ := fun e => lt.ne' (congrArg Prod.snd e)
  have horD (r : ℕ) : horizon (span S.D) P.q r = horizon (span P.A) P.q r := by rw [S.spanD]
  have rest : ∀ x : Label × ℕ, x.2 < P.q → x ≠ o₁ → x ≠ o₂ →
      slotData S.D S.E P.q x = slotData P.A P.B P.q x ∧
        (SlotConstant S.D S.E P.q x ↔ SlotConstant P.A P.B P.q x) := by
    intro x xq n₁ n₂
    have bits (t : ℕ) (ht : t ≤ horizon (span P.A) P.q x.2) :=
      And.intro (Drest x xq n₁ n₂ t ht) (Erest x xq n₁ n₂ t ht)
    refine ⟨?_, slotConstant_congr (horD x.2) bits⟩
    unfold slotData
    rw [S.spanD]
    refine Prod.ext rfl (funext fun t => ?_)
    dsimp only
    split_ifs with ht
    · rw [(bits t ht).1, (bits t ht).2]
    · rfl
  -- both operands are nonconstant
  have operand : o₁ ∈ varying P.A P.B P.q ∧ o₂ ∈ varying P.A P.B P.q := by
    obtain ⟨t, ht, gt⟩ := first
    obtain ⟨u, hu, gu⟩ := second
    have bin (W : Diagram) (hW : IsConnectedSkew W) (sW : span W = span P.A)
        {r t : ℕ} (rq : r < P.q) (ht : t ≤ horizon (span P.A) P.q r) :
        bit W .Y (P.q * t + r) = 0 ∨ bit W .Y (P.q * t + r) = 1 :=
      Grids.bit_binary hW .Y (sW.symm ▸ fits rq ht)
    have sB : span P.B = span P.A := P.spanB
    constructor
    · refine mem_varying.2 ⟨r₁q, fun ⟨c, hc⟩ => ?_⟩
      have at_t := hc t ht
      have at_u := hc u hu
      change bit P.A .Y (P.q * t + r₁) = c ∧ bit P.B .Y (P.q * t + r₁) = c at at_t
      change bit P.A .Y (P.q * u + r₁) = c ∧ bit P.B .Y (P.q * u + r₁) = c at at_u
      have a₁ := bin P.A h.left rfl r₂q (horEq.symm ▸ ht)
      have a₂ := bin P.B h.right sB r₂q (horEq.symm ▸ ht)
      have b₁ := bin P.A h.left rfl r₂q (horEq.symm ▸ hu)
      have b₂ := bin P.B h.right sB r₂q (horEq.symm ▸ hu)
      omega
    · refine mem_varying.2 ⟨r₂q, fun ⟨c, hc⟩ => ?_⟩
      have at_t := hc t (show t ≤ horizon (span P.A) P.q r₂ from horEq.symm ▸ ht)
      have at_u := hc u (show u ≤ horizon (span P.A) P.q r₂ from horEq.symm ▸ hu)
      change bit P.A .Y (P.q * t + r₂) = c ∧ bit P.B .Y (P.q * t + r₂) = c at at_t
      change bit P.A .Y (P.q * u + r₂) = c ∧ bit P.B .Y (P.q * u + r₂) = c at at_u
      have a₁ := bin P.A h.left rfl r₁q ht
      have a₂ := bin P.B h.right sB r₁q ht
      have b₁ := bin P.A h.left rfl r₁q hu
      have b₂ := bin P.B h.right sB r₁q hu
      omega
  have subset : varying S.D S.E P.q ⊆ varying P.A P.B P.q := by
    intro x hx
    obtain ⟨xq, nc⟩ := mem_varying.1 hx
    by_cases n₁ : x = o₁
    · exact n₁ ▸ operand.1
    by_cases n₂ : x = o₂
    · exact n₂ ▸ operand.2
    exact mem_varying.2 ⟨xq, fun c => nc ((rest x xq n₁ n₂).2.2 c)⟩
  -- the sorted pair is a nonliteral coequal pair with the same lag
  have nonliteral : ¬IsTranslate S.D S.E := by
    intro tr
    refine S.lag.differ ?_
    have s : span S.E = span S.D := S.spanE.trans S.spanD.symm
    rw [SkewExistenceAyb.uA_congr S.hE S.hD s fun k hk => by
      have w := words_of_isTranslate S.hD tr (k := k) (by omega)
      exact ⟨w.1.symm, w.2.symm⟩]
  have lag0 : 0 < P.q * a := by
    refine Nat.pos_of_ne_zero fun z => S.lag.differ ?_
    rw [z, uA_zero, uA_zero]
  have coeffLag : coeff (P.q * a) (ratio S.hD S.hE) ≠ 0 := by
    intro zero
    obtain ⟨j, j0, -, hj, du, dl⟩ :=
      exists_first_coeff_ratio S.hD S.hE S.coequal nonliteral
    have jlag : j = P.q * a := by
      rcases lt_trichotomy j (P.q * a) with lo | eq | hi
      · exact (du (S.lag.agree j lo)).elim
      · exact eq
      · exact (S.lag.differ (dl _ hi)).elim
    exact hj (jlag.symm ▸ zero)
  have dvdLag : gridDivisor S.hD S.hE ∣ P.q * a :=
    gridDivisor_dvd lag0 S.lag.lt_span.le coeffLag
  have qdvd : P.q ∣ gridDivisor S.hD S.hE := dvd_gridDivisor fun j hj nz =>
    not_not.mp fun nd => nz (S.grid j hj nd)
  refine ⟨qdvd, dvdLag, ?_⟩
  by_contra noTemplate
  set f := gridDivisor S.hD S.hE with hf
  have f0 : 0 < f := Nat.pos_of_dvd_of_pos dvdLag lag0
  have qf : P.q ≤ f := Nat.le_of_dvd f0 qdvd
  have blocks : span S.D / f ≤ span P.A / P.q := by
    rw [S.spanD]
    exact Nat.div_le_div_left qf q0
  have CE : Counterexample N S.D S.E f :=
    { left := S.hD, right := S.hE, coequal := S.coequal, nonliteral := nonliteral
      divisor := hf.symm, one_lt := lt_of_lt_of_le h.one_lt qf
      blocks := le_trans (Nat.mul_le_mul_left 2 blocks) h.blocks
      noTemplate := noTemplate }
  -- a larger divisor has fewer blocks
  have fq : f = P.q := by
    obtain ⟨e, he⟩ := qdvd
    have e0 : e ≠ 0 := fun z => by simp [he, z] at f0
    by_contra bad
    have e1 : 1 < e := by
      have : e ≠ 1 := fun z => bad (by rw [he, z, mul_one])
      omega
    have min := h.minBlocks _ _ _ CE
    rw [S.spanD, he, ← Nat.div_div_eq_div_mul] at min
    exact not_le_of_gt (Nat.div_lt_self M0 e1) min
  rw [fq] at CE
  have blocksEq : span S.D / P.q = span P.A / P.q := by rw [S.spanD]
  -- the three quantities
  set M := span P.A / P.q with hM
  let len (x : Label × ℕ) := horizon (span P.A) P.q x.2 + 1
  have lengths (Z W : Diagram) (sZ : span Z = span P.A) :
      listLength Z W P.q = ∑ x ∈ varying Z W P.q, len x := by
    refine sum_congr rfl fun x _ => ?_
    rw [← horizon_eq_lastAge, sZ]
  have lenD := lengths S.D S.E S.spanD
  have lenA := lengths P.A P.B rfl
  have le : listLength S.D S.E P.q ≤ listLength P.A P.B P.q := by
    rw [lenD, lenA]
    exact sum_le_sum_of_subset subset
  have ge := h.minLength _ _ _ CE blocksEq
  have lenEq := le_antisymm le ge
  have same : varying S.D S.E P.q = varying P.A P.B P.q := by
    refine Subset.antisymm subset fun x hx => ?_
    by_contra out
    have le' := sum_le_sum_of_subset (f := len)
      (show varying S.D S.E P.q ⊆ (varying P.A P.B P.q).erase x from fun y hy =>
        mem_erase.2 ⟨fun e => out (e ▸ hy), subset hy⟩)
    have split := sum_erase_add _ len hx
    rw [← lenD] at le'
    rw [← lenA] at split
    have : 0 < len x := Nat.succ_pos _
    omega
  have pair : ({o₁, o₂} : Finset (Label × ℕ)) ⊆ varying P.A P.B P.q := by
    intro x hx
    rcases mem_insert.1 hx with e | e
    · exact e ▸ operand.1
    · exact (mem_singleton.1 e).symm ▸ operand.2
  have split (g : Label × ℕ → ℤ) :
      ∑ x ∈ varying P.A P.B P.q, g x =
        ∑ x ∈ varying P.A P.B P.q \ {o₁, o₂}, g x + (g o₁ + g o₂) := by
    rw [← sum_sdiff pair, sum_pair ne]
  have others : ∀ x ∈ varying P.A P.B P.q \ {o₁, o₂},
      slotData S.D S.E P.q x = slotData P.A P.B P.q x := by
    intro x hx
    obtain ⟨hv, out⟩ := mem_sdiff.1 hx
    rw [mem_insert, mem_singleton, not_or] at out
    exact (rest x (mem_varying.1 hv).1 out.1 out.2).1
  -- the list of an operand, in either pair
  have data (Z W : Diagram) (sZ : span Z = span P.A) (r : ℕ)
      (hr : horizon (span P.A) P.q r = H) :
      (slotData Z W P.q (.Y, r)).1 = decide (¬r ≤ span P.A % P.q) ∧
      lastAge M (slotData Z W P.q (.Y, r)).1 = H ∧
      ∀ t ∈ range (H + 1), (slotData Z W P.q (.Y, r)).2 t =
        (bit Z .Y (P.q * t + r), bit W .Y (P.q * t + r)) := by
    refine ⟨by simp only [slotData, sZ], ?_, fun t ht => ?_⟩
    · have e := horizon_eq_lastAge Z W P.q (.Y, r)
      rw [sZ] at e
      exact e.symm.trans hr
    · have le : t ≤ H := Nat.lt_succ_iff.1 (mem_range.1 ht)
      simp only [slotData, sZ, hr, ite_eq_left le]
  have short : (decide (¬r₂ ≤ span P.A % P.q)) = decide (¬r₁ ≤ span P.A % P.q) := by
    refine decide_eq_decide.2 (not_congr ?_)
    have fullRoom := P.fullRoom
    rw [width]
    omega
  have firstEq : sortFirst S.D S.E P.q = sortFirst P.A P.B P.q := by
    unfold sortFirst
    rw [blocksEq, ← hM, same, split, split]
    congr 1
    · exact sum_congr rfl fun x hx => by rw [others x hx]
    obtain ⟨d1s, d1l, d1⟩ := data S.D S.E S.spanD r₁ hH.symm
    obtain ⟨d2s, d2l, d2⟩ := data S.D S.E S.spanD r₂ horEq
    obtain ⟨a1s, a1l, a1⟩ := data P.A P.B rfl r₁ hH.symm
    obtain ⟨a2s, a2l, a2⟩ := data P.A P.B rfl r₂ horEq
    simp only [← ho₁, ← ho₂] at d1s d1l d1 d2s d2l d2 a1s a1l a1 a2s a2l a2
    rw [d1l, d2l, a1l, a2l, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun t ht => ?_
    have tH : t ≤ H := Nat.lt_succ_iff.1 (mem_range.1 ht)
    rw [d1 t ht, d2 t ht, a1 t ht, a2 t ht, d1s, d2s, a1s, a2s, short, D₁ t tH, D₂ t tH,
      E₁ t tH, E₂ t tH]
    dsimp only
    have sumA := min_add_max (bit P.A .Y (P.q * t + r₁)) (bit P.A .Y (P.q * t + r₂))
    have sumB := min_add_max (bit P.B .Y (P.q * t + r₁)) (bit P.B .Y (P.q * t + r₂))
    rw [← mul_add, ← mul_add]
    congr 1
    omega
  have secondGt : sortSecond P.A P.B P.q < sortSecond S.D S.E P.q := by
    unfold sortSecond
    rw [blocksEq, ← hM, same, split, split]
    refine add_lt_add_of_le_of_lt (sum_congr rfl fun x hx => by rw [others x hx]).le ?_
    -- equal populations of the slots on the two words
    have counts (Z W : Diagram) (hZ : IsConnectedSkew Z) (hW : IsConnectedSkew W)
        (co : cellSchur Z = cellSchur W) (sZ : span Z = span P.A) (sW : span W = span P.A)
        (grid : ∀ j ≤ span Z, ¬P.q ∣ j → coeff j (ratio hZ hW) = 0)
        (r : ℕ) (rq : r < P.q) (hr : horizon (span P.A) P.q r = H) :
        ∑ t ∈ range (H + 1), bit Z .Y (P.q * t + r) =
          ∑ t ∈ range (H + 1), bit W .Y (P.q * t + r) := by
      have c := slot_counts hZ hW co q0 grid .Y rq
      have z := slot_sum_ages Z .Y rq (show 0 < span Z / P.q by rw [sZ]; exact M0)
      have w := slot_sum_ages W .Y rq (show 0 < span W / P.q by rw [sW]; exact M0)
      rw [sZ, hr] at z
      rw [sW, hr] at w
      rw [sZ] at c
      exact z.symm.trans (c.trans w)
    have sB : span P.B = span P.A := P.spanB
    have old (r : ℕ) (rq : r < P.q) (hr : horizon (span P.A) P.q r = H) :=
      counts P.A P.B h.left h.right h.coequal rfl sB h.toCounterexample.grid r rq hr
    have new := counts S.D S.E S.hD S.hE S.coequal S.spanD S.spanE S.grid r₁ r₁q hH.symm
    rw [sum_congr rfl (fun t ht => D₁ t (Nat.lt_succ_iff.1 (mem_range.1 ht))),
      sum_congr rfl (fun t ht => E₁ t (Nat.lt_succ_iff.1 (mem_range.1 ht)))] at new
    have old₁ := old r₁ r₁q hH.symm
    have old₂ := old r₂ r₂q horEq
    have signed (f : ℕ → ℤ) :
        ∑ t ∈ range (H + 1), (2 * f t - 1) = 2 * ∑ t ∈ range (H + 1), f t - (H + 1 : ℕ) := by
      rw [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, mul_one]
    have value (Z W : Diagram) (sZ : span Z = span P.A) (r : ℕ)
        (hr : horizon (span P.A) P.q r = H) :
        (∑ i ∈ range (lastAge M (slotData Z W P.q (.Y, r)).1 + 1),
              (2 * ((slotData Z W P.q (.Y, r)).2 i).1 - 1)) ^ 2 +
          (∑ i ∈ range (lastAge M (slotData Z W P.q (.Y, r)).1 + 1),
              (2 * ((slotData Z W P.q (.Y, r)).2 i).2 - 1)) ^ 2 =
        (2 * ∑ t ∈ range (H + 1), bit Z .Y (P.q * t + r) - (H + 1 : ℕ)) ^ 2 +
          (2 * ∑ t ∈ range (H + 1), bit W .Y (P.q * t + r) - (H + 1 : ℕ)) ^ 2 := by
      obtain ⟨-, hl, hd⟩ := data Z W sZ r hr
      rw [hl, ← signed, ← signed]
      congr 2
      · exact sum_congr rfl fun t ht => by rw [hd t ht]
      · exact sum_congr rfl fun t ht => by rw [hd t ht]
    simp only [ho₁, ho₂]
    rw [value S.D S.E S.spanD r₁ hH.symm, value S.D S.E S.spanD r₂ horEq,
      value P.A P.B rfl r₁ hH.symm, value P.A P.B rfl r₂ horEq,
      sum_congr rfl (fun t ht => D₁ t (Nat.lt_succ_iff.1 (mem_range.1 ht))),
      sum_congr rfl (fun t ht => D₂ t (Nat.lt_succ_iff.1 (mem_range.1 ht))),
      sum_congr rfl (fun t ht => E₁ t (Nat.lt_succ_iff.1 (mem_range.1 ht))),
      sum_congr rfl (fun t ht => E₂ t (Nat.lt_succ_iff.1 (mem_range.1 ht)))]
    refine sort_score_lt _ _ _ _ _ _ old₁ old₂ new ?_ ?_
    · obtain ⟨t, ht, gt⟩ := first
      exact ⟨t, mem_range.2 (Nat.lt_succ_iff.2 ht), gt⟩
    · obtain ⟨t, ht, gt⟩ := second
      exact ⟨t, mem_range.2 (Nat.lt_succ_iff.2 ht), gt⟩
  exact not_le_of_gt secondGt (h.maxSecond _ _ _ CE blocksEq lenEq firstEq)

/-! ## Listed slots and block lengths of the padding -/

/-- Only listed first-label positions of the padding can carry a nonconstant slot. -/
theorem SortPadding.listed_of_varying {N p : ℕ} {C C' : Diagram}
    {LF LS : List (Option (Label × ℕ))} (P : SortPadding N p C C' LF LS)
    {x : Label × ℕ} (hx : x ∈ varying P.A P.B P.q) :
    x.1 = .Y ∧ ((∃ i y, LF[i]? = some (some y) ∧ x.2 = 2 * p + 1 + i) ∨
      ∃ i y, LS[i]? = some (some y) ∧ x.2 = P.F + (2 * p + 1 + i)) := by
  have q0 := Nat.zero_lt_of_lt P.counterexample.one_lt
  have M0 := P.counterexample.blocks_pos
  obtain ⟨l, s⟩ := x
  obtain ⟨sq, nc⟩ := mem_varying.1 hx
  change s < P.q at sq
  have fits {t : ℕ} (ht : t ≤ horizon (span P.A) P.q s) : P.q * t + s ≤ span P.A :=
    (age_le_horizon q0 sq M0).1 ht
  by_contra out
  apply nc
  by_cases sF : s < P.F
  · have un : l = .Y → 2 * p + 1 ≤ s → ∀ y, LF[s - (2 * p + 1)]? ≠ some (some y) :=
      fun hl Js y get => out ⟨hl, .inl ⟨_, y, get, (Nat.add_sub_cancel' Js).symm⟩⟩
    obtain ⟨c, hc⟩ := padBit_unlisted p _ LF l s un
    refine ⟨c, fun t ht => ?_⟩
    have data := P.fullBits l t s sF (fits ht)
    exact ⟨data.1.trans (hc C t), data.2.trans (hc C' t)⟩
  · obtain ⟨u, rfl⟩ : ∃ u, s = P.F + u := ⟨s - P.F, by omega⟩
    have un : l = .Y → 2 * p + 1 ≤ u → ∀ y, LS[u - (2 * p + 1)]? ≠ some (some y) :=
      fun hl Js y get => out ⟨hl, .inr ⟨_, y, get, by
        change P.F + u = P.F + (2 * p + 1 + (u - (2 * p + 1)))
        rw [Nat.add_sub_cancel' Js]⟩⟩
    obtain ⟨c, hc⟩ := padBit_unlisted p _ LS l u un
    refine ⟨c, fun t ht => ?_⟩
    have data := P.shortBits l t u sq (fits ht)
    exact ⟨data.1.trans (hc C t), data.2.trans (hc C' t)⟩

/-- The height increment of a padded block. -/
private theorem padded_increment {C A : Diagram} {p J t a n : ℕ}
    {L : List (Option (Label × ℕ))} (nd : L.reduceOption.Nodup) (room : J + L.length ≤ n)
    (bits : ∀ l s, s < n → bit A l (a + s) = padBit C p J L l t s) :
    ∑ x ∈ ({.X, .Y} : Finset Label) ×ˢ Ico a (a + n), bit A x.1 x.2 =
      2 * J + L.length + ∑ x ∈ L.reduceOption.toFinset, bit C x.1 (p * t + x.2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le room
  rw [sum_product_right, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have pair (s : ℕ) (hs : s < J + L.length + m) :
      ∑ l ∈ ({.X, .Y} : Finset Label), bit A l (a + s) =
        padBit C p J L .X t s + padBit C p J L .Y t s := by
    rw [sum_pair (by decide), bits .X s hs, bits .Y s hs]
  rw [sum_congr rfl (fun s hs => pair s (mem_range.1 hs)), sum_range_add, sum_range_add]
  have low : ∑ s ∈ range J, (padBit C p J L .X t s + padBit C p J L .Y t s) = 2 * J := by
    rw [sum_congr rfl (g := fun _ => (2 : ℤ)) (fun s hs => by
      simp only [padBit, ite_eq_left (mem_range.1 hs)]
      rfl)]
    simp [mul_comm]
  have items : ∑ i ∈ range L.length,
      (padBit C p J L .X t (J + i) + padBit C p J L .Y t (J + i)) =
        L.length + ∑ x ∈ L.reduceOption.toFinset, bit C x.1 (p * t + x.2) := by
    rw [← sum_items L nd fun x => bit C x.1 (p * t + x.2)]
    have one (i : ℕ) (hi : i < L.length) :
        padBit C p J L .X t (J + i) + padBit C p J L .Y t (J + i) =
          1 + (L[i]?.join).elim 0 (fun x => bit C x.1 (p * t + x.2)) := by
      simp only [padBit, show ¬J + i < J by omega, ite_false,
        ite_eq_left (show J + i < J + L.length by omega), Nat.add_sub_cancel_left]
      cases (L[i]?).join with
      | none => rfl
      | some x => rfl
    rw [sum_congr rfl (fun i hi => one i (mem_range.1 hi)), sum_add_distrib]
    simp
  have falls : ∑ s ∈ range m,
      (padBit C p J L .X t (J + L.length + s) + padBit C p J L .Y t (J + L.length + s)) = 0 :=
    sum_eq_zero fun s _ => by
      simp only [padBit, show ¬J + L.length + s < J by omega,
        show ¬J + L.length + s < J + L.length by omega, ite_false, add_zero]
  rw [low, items, falls]
  ring

/-- The two block lengths of the padding in terms of the listed slots. Appending a neutral
position to a listing therefore changes the parity of its block. -/
theorem SortPadding.block_lengths {N p : ℕ} {C C' : Diagram}
    {LF LS : List (Option (Label × ℕ))} (P : SortPadding N p C C' LF LS)
    (M0 : 0 < span C / p) (ndF : LF.reduceOption.Nodup) (ndS : LS.reduceOption.Nodup) :
    (P.F : ℤ) = 2 * (2 * p + 1 : ℕ) + LF.length +
        ∑ x ∈ LF.reduceOption.toFinset, bit C x.1 x.2 - heightTo C (span C % p + 1) ∧
    (P.q : ℤ) - P.F = 2 * (2 * p + 1 : ℕ) + LS.length +
        ∑ x ∈ LS.reduceOption.toFinset, bit C x.1 x.2 -
          (heightTo C p - heightTo C (span C % p + 1)) := by
  have fullRoom := P.fullRoom
  have shortRoom := P.shortRoom
  have zero (V : Diagram) : heightTo V 0 = 0 := by simp [heightTo]
  have full := heightTo_block P.A P.q 0 0 P.F
  have short := heightTo_block P.A P.q 0 P.F (P.q - P.F)
  have incF := padded_increment (C := C) (A := P.A) (p := p) (J := 2 * p + 1) (t := 0) (a := 0)
    (n := P.F) ndF fullRoom.le (fun l s hs => by
      have := (P.fullBits l 0 s hs (by rw [P.spanA]; omega)).1
      simpa using this)
  have incS := padded_increment (C := C) (A := P.A) (p := p) (J := 2 * p + 1) (t := 0) (a := P.F)
    (n := P.q - P.F) ndS (by omega) (fun l s hs => by
      have le : P.q ≤ P.q * (span C / p) := Nat.le_mul_of_pos_right _ M0
      have := (P.shortBits l 0 s (by omega) (by rw [P.spanA]; omega)).1
      simpa using this)
  simp only [mul_zero, zero_add, add_zero] at full short incF incS
  rw [zero, incF, zero_add] at full
  rw [incS, show P.F + (P.q - P.F) = P.q by omega] at short
  have fh := (P.fullHeight 0 (Nat.zero_le _)).1
  simp only [mul_zero, zero_add] at fh
  have ah := (P.ageHeight 1 M0).1
  simp only [mul_one] at ah
  have cast : ((P.q - P.F : ℕ) : ℤ) = P.q - P.F := Int.natCast_sub (by omega)
  rw [cast] at short
  constructor
  · omega
  · omega

/-- Items padded on the right sit at the even indices. -/
private theorem even_of_get_interleave {α : Type*} (l : List α) (t : List (Option α))
    (ht : t = [] ∨ t = [none]) {i : ℕ} {y : α}
    (get : (interleave (fun _ => true) l ++ t)[i]? = some (some y)) : i % 2 = 0 := by
  induction l generalizing i with
  | nil =>
    rcases ht with rfl | rfl
    · simp [interleave] at get
    · cases i <;> simp [interleave] at get
  | cons x l ih =>
    match i with
    | 0 => rfl
    | 1 => simp [interleave] at get
    | i + 2 =>
      have : (interleave (fun _ => true) l ++ t)[i]? = some (some y) := by
        simpa [interleave] using get
      have := ih this
      omega

/-! ## The case of a large initial full exit -/

/-- **A sorted chart from a minimal counterexample.** If the height after the full part of the
first age is at least two, then after balanced padding two incomparable full lists can be sorted
so that the sorted pair has the old lag in ages and a common template at its exact divisor. The
constant-one companion needed for the choice is one of the padding slots. The padding is laid
out as in `subsec:reverse-sort`: the period is even, the receiver `r₁` of the minimum is odd,
the other nonconstant slots are even first-label positions, both operands descend, and a
difference of the two words remains outside the operands. -/
theorem exists_sorted_chart_of_large_exit {N p : ℕ} {C C' : Diagram} (h : IsMinimal N C C' p)
    (large : 2 ≤ heightTo C (span C % p + 1)) :
    ∃ (q : ℕ) (A B : Diagram) (LF LS : List (Option (Label × ℕ)))
      (P : SortPadding N q A B LF LS) (r₁ r₂ a : ℕ) (S : SameAgeSorted P r₁ r₂ a),
      IsMinimal N P.A P.B P.q ∧ span P.A / P.q = span C / p ∧
      r₂ < r₁ ∧ r₁ < P.F - 1 ∧
      IsLag h.left h.right (p * a) ∧ IsLag S.hD S.hE (P.q * a) ∧
      P.q ∣ gridDivisor S.hD S.hE ∧ gridDivisor S.hD S.hE ∣ P.q * a ∧
      CommonTemplate (gridDivisor S.hD S.hE) S.D S.E ∧ 0 < r₂ ∧
      Exceeds P.A P.B P.q (horizon (span P.A) P.q r₁) r₁ r₂ ∧
      Exceeds P.A P.B P.q (horizon (span P.A) P.q r₁) r₂ r₁ ∧
      (∀ k ≤ span P.A, k < P.q * a → ∀ l, bit P.A l k = bit P.B l k) ∧
      Even P.q ∧ Odd P.F ∧ Odd r₁ ∧ Even r₂ ∧
      (∀ x ∈ varying P.A P.B P.q, x.1 = .Y ∧ (x.2 ≠ r₁ → Even x.2)) ∧
      (∀ r, r = r₁ ∨ r = r₂ → bit P.A .Y r = 1 ∧ bit P.B .Y r = 1 ∧
        bit P.A .Y (P.q * (span P.A / P.q) + r) = 0 ∧
        bit P.B .Y (P.q * (span P.A / P.q) + r) = 0) ∧
      ∃ k ≤ span P.A, k % P.q ≠ r₁ ∧ k % P.q ≠ r₂ ∧ bit P.A .Y k ≠ bit P.B .Y k := by
  classical
  -- an exhaustive listing of the nonconstant slots of a pair
  have listing (V W : Diagram) (r : ℕ) :
      ∃ LF LS : List (Option (Label × ℕ)), LF.reduceOption.Nodup ∧ LS.reduceOption.Nodup ∧
        (∀ x, some x ∈ LF ↔ x ∈ varying V W r ∧ x.2 ≤ span V % r) ∧
        ∀ x, some x ∈ LS ↔ x ∈ varying V W r ∧ span V % r < x.2 := by
    have red (s : Finset (Label × ℕ)) : (s.toList.map some).reduceOption = s.toList := by
      simp [List.reduceOption, List.filterMap_map]
    refine ⟨((varying V W r).filter fun y => y.2 ≤ span V % r).toList.map some,
      ((varying V W r).filter fun y => span V % r < y.2).toList.map some,
      by rw [red]; exact nodup_toList _, by rw [red]; exact nodup_toList _,
      fun x => by simp, fun x => by simp⟩
  obtain ⟨LF₁, LS₁, ndF₁, ndS₁, memF₁, memS₁⟩ := listing C C' p
  obtain ⟨P₁, a, oldLag, padLag⟩ :=
    exists_sortPadding h.toCounterexample LF₁ LS₁ ndF₁ ndS₁ memF₁ memS₁
  have h₁ : IsMinimal N P₁.A P₁.B P₁.q := P₁.isMinimal h ndF₁ ndS₁ memF₁ memS₁
  have q0 := Nat.zero_lt_of_lt h₁.one_lt
  have room₁ := P₁.fullRoom
  have room₂ := P₁.shortRoom
  have Fq : P₁.F - 1 < P₁.q := by omega
  have div₁ : span P₁.A / P₁.q = span C / p := by
    rw [P₁.spanA, Nat.mul_add_div q0, Nat.div_eq_of_lt Fq, add_zero]
  have width : span P₁.A % P₁.q = P₁.F - 1 := by
    rw [P₁.spanA, Nat.mul_add_mod, Nat.mod_eq_of_lt Fq]
  have companion : ∀ t ≤ span P₁.A / P₁.q,
      visitBit P₁.A P₁.q t (.X, 0) = 1 ∧ visitBit P₁.B P₁.q t (.X, 0) = 1 := by
    intro t ht
    have le := Nat.mul_le_mul_left P₁.q ht
    have fit : P₁.q * t + 0 ≤ span P₁.A := by
      rw [P₁.spanA, ← div₁]
      omega
    have data := P₁.fullBits .X t 0 (by omega) fit
    have one (W : Diagram) : padBit W p (2 * p + 1) LF₁ .X t 0 = 1 := ite_eq_left (by omega)
    exact ⟨data.1.trans (one _), data.2.trans (one _)⟩
  have exit : 2 ≤ heightTo P₁.A (span P₁.A % P₁.q + 1) := by
    have e := (P₁.fullHeight 0 (Nat.zero_le _)).1
    simp only [mul_zero, zero_add] at e
    rw [width, Nat.sub_add_cancel (by omega : 1 ≤ P₁.F), e]
    exact large
  obtain ⟨b, x, y, z, hx, hy, xy, yx, zx, zy, zs, early, zN, changed⟩ :=
    choose_full_sort_of_large_exit h₁ (companion := (.X, 0)) (Nat.zero_le _) companion exit
  have zp := mem_slots.1 zs
  have xw := mem_fullSlots.1 (mem_inter.1 hx).1
  have yw := mem_fullSlots.1 (mem_inter.1 hy).1
  have xvar := (mem_inter.1 hx).2
  have yvar := (mem_inter.1 hy).2
  have ne_xy : x ≠ y := fun e => xy (e ▸ fun _ _ => ⟨le_rfl, le_rfl⟩)
  have M0 := h₁.toCounterexample.blocks_pos
  -- the layout: `y` at index one, `x` at index two, all other items at the parity of an even slot
  set VF := (varying P₁.A P₁.B P₁.q).filter fun u => u.2 ≤ span P₁.A % P₁.q with hVF
  set VS := (varying P₁.A P₁.B P₁.q).filter fun u => span P₁.A % P₁.q < u.2 with hVS
  set R := ((VF.erase x).erase y).toList with hR
  set base : List (Option (Label × ℕ)) :=
    [none, some y, some x] ++ interleave (fun _ => true) R with hbase
  set baseS : List (Option (Label × ℕ)) := interleave (fun _ => true) VS.toList with hbaseS
  set cF : ℤ := base.length + ∑ u ∈ VF, bit P₁.A u.1 u.2 -
    heightTo P₁.A (span P₁.A % P₁.q + 1) with hcF
  set cS : ℤ := baseS.length + ∑ u ∈ VS, bit P₁.A u.1 u.2 -
    (heightTo P₁.A P₁.q - heightTo P₁.A (span P₁.A % P₁.q + 1)) with hcS
  set tF : List (Option (Label × ℕ)) := if Even cF then [none] else [] with htF
  set tS : List (Option (Label × ℕ)) := if Even cS then [none] else [] with htS
  have tF' : tF = [] ∨ tF = [none] := by
    rw [htF]
    split_ifs <;> simp
  have tS' : tS = [] ∨ tS = [none] := by
    rw [htS]
    split_ifs <;> simp
  set LF := base ++ tF with hLF
  set LS := baseS ++ tS with hLS
  have ro (t : List (Option (Label × ℕ))) (ht : t = [] ∨ t = [none]) : t.reduceOption = [] := by
    rcases ht with rfl | rfl <;> rfl
  have roF : LF.reduceOption = y :: x :: R := by
    rw [hLF, hbase, List.reduceOption_append, List.reduceOption_append, reduceOption_interleave,
      ro tF tF', List.append_nil]
    rfl
  have roS : LS.reduceOption = VS.toList := by
    rw [hLS, hbaseS, List.reduceOption_append, reduceOption_interleave, ro tS tS', List.append_nil]
  have xF : x ∈ VF := mem_filter.2 ⟨xvar, xw⟩
  have yF : y ∈ VF := mem_filter.2 ⟨yvar, yw⟩
  have memR (u : Label × ℕ) : u ∈ R ↔ u ≠ y ∧ u ≠ x ∧ u ∈ VF := by
    rw [hR, mem_toList, mem_erase, mem_erase]
  have ndF : LF.reduceOption.Nodup := by
    rw [roF, List.nodup_cons, List.nodup_cons, List.mem_cons, memR, memR]
    exact ⟨fun c => c.elim (fun e => ne_xy e.symm) (fun c => c.1 rfl), fun c => c.2.1 rfl,
      nodup_toList _⟩
  have ndS : LS.reduceOption.Nodup := roS.symm ▸ nodup_toList _
  have setF : LF.reduceOption.toFinset = VF := by
    ext u
    rw [roF, List.mem_toFinset, List.mem_cons, List.mem_cons, memR]
    constructor
    · rintro (rfl | rfl | c)
      exacts [yF, xF, c.2.2]
    · intro hu
      by_cases e₁ : u = y
      · exact .inl e₁
      by_cases e₂ : u = x
      · exact .inr (.inl e₂)
      exact .inr (.inr ⟨e₁, e₂, hu⟩)
  have setS : LS.reduceOption.toFinset = VS := by rw [roS, toList_toFinset]
  have memF : ∀ u, some u ∈ LF ↔
      u ∈ varying P₁.A P₁.B P₁.q ∧ u.2 ≤ span P₁.A % P₁.q := fun u => by
    rw [← List.reduceOption_mem_iff, ← List.mem_toFinset, setF, hVF, mem_filter]
  have memS : ∀ u, some u ∈ LS ↔
      u ∈ varying P₁.A P₁.B P₁.q ∧ span P₁.A % P₁.q < u.2 := fun u => by
    rw [← List.reduceOption_mem_iff, ← List.mem_toFinset, setS, hVS, mem_filter]
  have ui : LF[2]? = some (some x) := rfl
  have vj : LF[1]? = some (some y) := rfl
  have zu := zx
  have zv := zy
  obtain ⟨P, a', lag', ⟨S⟩⟩ := exists_same_age_sort_from_minimal h₁ LF LS ndF ndS memF memS
    false (x := x) (y := y) (i := 2) (j := 1) one_lt_two ui vj
    (survives_of_first_age zp zN changed zu zv early)
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at S
  have aa : a' = a := by
    have eq : P₁.q * a' = P₁.q * a := by
      rcases lt_trichotomy (P₁.q * a') (P₁.q * a) with lo | eq | hi
      · exact (lag'.differ (padLag.agree _ lo)).elim
      · exact eq
      · exact (padLag.differ (lag'.agree _ hi)).elim
    exact Nat.eq_of_mul_eq_mul_left q0 eq
  subst a'
  have hP := P.isMinimal h₁ ndF ndS memF memS
  have Q0 := Nat.zero_lt_of_lt hP.one_lt
  have itemU := P.item false (i := 2) (x := x) ui
  have itemV := P.item false (i := 1) (x := y) vj
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at itemU itemV
  obtain ⟨-, r₁q, r₁F, bitsU⟩ := itemU
  obtain ⟨-, r₂q, -, bitsV⟩ := itemV
  have lt : 2 * P₁.q + 1 + 1 < 2 * P₁.q + 1 + 2 := by omega
  have PF : P.F - 1 < P.q := by have := P.shortRoom; omega
  have div : span P.A / P.q = span P₁.A / P₁.q := by
    rw [P.spanA, Nat.mul_add_div Q0, Nat.div_eq_of_lt PF, add_zero]
  have hor : horizon (span P.A) P.q (2 * P₁.q + 1 + 2) = span P₁.A / P₁.q := by
    have w : span P.A % P.q = P.F - 1 := by
      rw [P.spanA, Nat.mul_add_mod, Nat.mod_eq_of_lt PF]
    rw [horizon, w, ite_eq_left r₁F.le, div]
  have fit (t r : ℕ) (ht : t ≤ span P₁.A / P₁.q) (rF : r < P.F - 1) :
      P.q * t + r ≤ span P.A := by
    have le := Nat.mul_le_mul_left P.q ht
    rw [P.spanA]
    omega
  have exceeds (u v : Label × ℕ) (r s : ℕ)
      (bu : ∀ t, P.q * t + r ≤ span P.A →
        bit P.A .Y (P.q * t + r) = bit P₁.A u.1 (P₁.q * t + u.2) ∧
        bit P.B .Y (P.q * t + r) = bit P₁.B u.1 (P₁.q * t + u.2))
      (bv : ∀ t, P.q * t + s ≤ span P.A →
        bit P.A .Y (P.q * t + s) = bit P₁.A v.1 (P₁.q * t + v.2) ∧
        bit P.B .Y (P.q * t + s) = bit P₁.B v.1 (P₁.q * t + v.2))
      (rF : r < P.F - 1) (sF : s < P.F - 1)
      (nle : ¬fullListLE P₁.A P₁.B P₁.q u v) :
      Exceeds P.A P.B P.q (span P₁.A / P₁.q) r s := by
    unfold fullListLE at nle
    push Not at nle
    obtain ⟨t, ht, ne⟩ := nle
    refine ⟨t, ht, ?_⟩
    rw [(bu t (fit t r ht rF)).1, (bu t (fit t r ht rF)).2, (bv t (fit t s ht sF)).1,
      (bv t (fit t s ht sF)).2]
    by_cases c : visitBit P₁.A P₁.q t u ≤ visitBit P₁.A P₁.q t v
    · exact .inr (ne c)
    · exact .inl (lt_of_not_ge c)
  have r₂F : 2 * P₁.q + 1 + 1 < P.F - 1 := lt.trans r₁F
  have ex₁ := hor.symm ▸ exceeds x y _ _ bitsU bitsV r₁F r₂F xy
  have ex₂ := hor.symm ▸ exceeds y x _ _ bitsV bitsU r₂F r₁F yx
  obtain ⟨qd, dl, chart⟩ := S.commonTemplate_of_incomparable hP lt r₁q (.inl r₁F) ex₁ ex₂
  have agree : ∀ k ≤ span P.A, k < P.q * a → ∀ l, bit P.A l k = bit P.B l k := by
    refine P.agree_before_age (fun w hw => ?_) fun k hk l => ?_
    · exact hw.elim (fun m => (mem_varying.1 ((memF w).1 m).1).1)
        (fun m => (mem_varying.1 ((memS w).1 m).1).1)
    have spans : span P₁.A = span P₁.B := P₁.spanB.symm
    have eq := word_eq_of_lt_lag h₁.left h₁.right spans padLag hk
    cases l
    · change 1 - wordX P₁.A k = 1 - wordX P₁.B k
      rw [eq.1]
    · exact eq.2.symm
  -- the parities of the two blocks
  have lengths := P.block_lengths M0 ndF ndS
  rw [setF, setS] at lengths
  have oddF : Odd (P.F : ℤ) := by
    have e : (P.F : ℤ) = 2 * (2 * P₁.q + 1 : ℕ) + (cF + tF.length) := by
      rw [lengths.1, hLF, List.length_append, hcF]
      push_cast
      ring
    rw [e, Int.odd_iff, htF]
    split_ifs with c <;> rw [Int.even_iff] at c <;> simp <;> omega
  have oddS : Odd ((P.q : ℤ) - P.F) := by
    have e : (P.q : ℤ) - P.F = 2 * (2 * P₁.q + 1 : ℕ) + (cS + tS.length) := by
      rw [lengths.2, hLS, List.length_append, hcS]
      push_cast
      ring
    rw [e, Int.odd_iff, htS]
    split_ifs with c <;> rw [Int.even_iff] at c <;> simp <;> omega
  have oF : Odd P.F := by exact_mod_cast oddF
  have evenq : Even P.q := by
    have : Even (P.q : ℤ) := by
      have := oddS.add_odd oddF
      rwa [sub_add_cancel] at this
    exact_mod_cast this
  have Fm := Nat.odd_iff.1 oF
  have positions : ∀ u ∈ varying P.A P.B P.q,
      u.1 = .Y ∧ (u.2 ≠ 2 * P₁.q + 1 + 2 → Even u.2) := by
    intro u hu
    obtain ⟨lab, cases⟩ := P.listed_of_varying hu
    refine ⟨lab, fun ne => Nat.even_iff.2 ?_⟩
    rcases cases with ⟨i, v, get, e⟩ | ⟨i, v, get, e⟩
    · have i0 : i ≠ 0 := by
        rintro rfl
        cases get
      have i2 : i ≠ 2 := fun c => ne (c ▸ e)
      have parity : i % 2 = 1 := by
        by_cases i1 : i = 1
        · rw [i1]
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 3 := ⟨i - 3, by omega⟩
        have : (interleave (fun _ => true) R ++ tF)[j]? = some (some v) := by
          simpa [hLF, hbase] using get
        have := even_of_get_interleave R tF tF' this
        omega
      omega
    · have := even_of_get_interleave VS.toList tS tS' get
      omega
  have ends : ∀ r, r = 2 * P₁.q + 1 + 2 ∨ r = 2 * P₁.q + 1 + 1 →
      bit P.A .Y r = 1 ∧ bit P.B .Y r = 1 ∧
        bit P.A .Y (P.q * (span P.A / P.q) + r) = 0 ∧
        bit P.B .Y (P.q * (span P.A / P.q) + r) = 0 := by
    have one (u : Label × ℕ) (uv : u ∈ varying P₁.A P₁.B P₁.q)
        (uw : u.2 ≤ span P₁.A % P₁.q) (r : ℕ) (rF : r < P.F - 1)
        (bu : ∀ t, P.q * t + r ≤ span P.A →
          bit P.A .Y (P.q * t + r) = bit P₁.A u.1 (P₁.q * t + u.2) ∧
          bit P.B .Y (P.q * t + r) = bit P₁.B u.1 (P₁.q * t + u.2)) :
        bit P.A .Y r = 1 ∧ bit P.B .Y r = 1 ∧
          bit P.A .Y (P.q * (span P.A / P.q) + r) = 0 ∧
          bit P.B .Y (P.q * (span P.A / P.q) + r) = 0 := by
      have d := h₁.full_descends uv uw
      have z := bu 0 (fit 0 r (Nat.zero_le _) rF)
      have e := bu _ (fit _ r le_rfl rF)
      simp only [mul_zero, zero_add] at z
      rw [div]
      exact ⟨z.1.trans d.1, z.2.trans d.2.1, e.1.trans d.2.2.1, e.2.trans d.2.2.2⟩
    rintro r (rfl | rfl)
    · exact one x xvar xw _ r₁F bitsU
    · exact one y yvar yw _ r₂F bitsV
  have outside : ∃ k ≤ span P.A, k % P.q ≠ 2 * P₁.q + 1 + 2 ∧ k % P.q ≠ 2 * P₁.q + 1 + 1 ∧
      bit P.A .Y k ≠ bit P.B .Y k := by
    have zvar : z ∈ varying P₁.A P₁.B P₁.q := by
      refine mem_varying.2 ⟨zp, fun ⟨c, hc⟩ => changed ?_⟩
      have hh := hc b ((age_le_horizon q0 zp M0).2 zN.le)
      exact hh.1.trans hh.2.symm
    have witness (r : ℕ) (rq : r < P.q) (n₁ : r ≠ 2 * P₁.q + 1 + 2)
        (n₂ : r ≠ 2 * P₁.q + 1 + 1) (le : P.q * b + r ≤ span P.A)
        (bits : bit P.A .Y (P.q * b + r) = bit P₁.A z.1 (P₁.q * b + z.2) ∧
          bit P.B .Y (P.q * b + r) = bit P₁.B z.1 (P₁.q * b + z.2)) :
        ∃ k ≤ span P.A, k % P.q ≠ 2 * P₁.q + 1 + 2 ∧ k % P.q ≠ 2 * P₁.q + 1 + 1 ∧
          bit P.A .Y k ≠ bit P.B .Y k := by
      have m : (P.q * b + r) % P.q = r := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt rq]
      refine ⟨_, le, m.symm ▸ n₁, m.symm ▸ n₂, ?_⟩
      rw [bits.1, bits.2]
      exact changed
    have bM : b ≤ horizon (span P₁.A) P₁.q z.2 := (age_le_horizon q0 zp M0).2 zN.le
    rcases le_or_gt z.2 (span P₁.A % P₁.q) with zf | zs
    · obtain ⟨i, hi, gi⟩ := List.getElem_of_mem ((memF z).2 ⟨zvar, zf⟩)
      have get : LF[i]? = some (some z) := by rw [List.getElem?_eq_getElem hi, gi]
      have item := P.item false (i := i) (x := z) get
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at item
      obtain ⟨-, rq, rF, bits⟩ := item
      have age : b ≤ span P₁.A / P₁.q := by rwa [horizon, ite_eq_left zf] at bM
      refine witness _ rq (fun e => zx ?_) (fun e => zy ?_) (fit b _ age rF)
        (bits b (fit b _ age rF))
      · have : i = 2 := by omega
        rw [this, ui] at get
        exact (Option.some.inj (Option.some.inj get)).symm
      · have : i = 1 := by omega
        rw [this, vj] at get
        exact (Option.some.inj (Option.some.inj get)).symm
    · obtain ⟨i, hi, gi⟩ := List.getElem_of_mem ((memS z).2 ⟨zvar, zs⟩)
      have get : LS[i]? = some (some z) := by rw [List.getElem?_eq_getElem hi, gi]
      have item := P.item true (i := i) (x := z) get
      simp only [↓reduceIte] at item
      obtain ⟨-, rq, rF, bits⟩ := item
      have age : b + 1 ≤ span P₁.A / P₁.q := by
        rw [horizon, ite_eq_right (not_le_of_gt zs)] at bM
        omega
      have le : P.q * b + (P.F + (2 * P₁.q + 1 + i)) ≤ span P.A := by
        have := Nat.mul_le_mul_left P.q age
        rw [mul_add, mul_one] at this
        rw [P.spanA]
        omega
      exact witness _ rq (by omega) (by omega) le (bits b le)
  exact ⟨P₁.q, P₁.A, P₁.B, LF, LS, P, _, _, a, S, hP, div.trans div₁, lt, r₁F, oldLag, S.lag,
    qd, dl, chart, by omega, ex₁, ex₂, agree, evenq, oF,
    Nat.odd_iff.2 (by omega), Nat.even_iff.2 (by omega), positions, ends, outside⟩

end SkewExistenceAyb.PhaseCoords.SortForm
