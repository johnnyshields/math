/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Grids.Descends
import SkewExistenceAyb.Boundary.CutWindowBridge
import SkewExistenceAyb.SortForm.PaddingBridge

/-!
# Choosing the operands before padding

`subsec:binary-choice`: the two same-age alternatives avoid a differing slot; in the
short-to-full sort the last forward aligned row retains a difference, while some full slot
changes outside the operands. These need not be the same difference. The directed height
criterion is supplied by the occupation of the smallest short slot.
-/

namespace SkewExistenceAyb.PhaseCoords.SortForm

open Finset SkewGluing SkewRestorationClock.Words SkewRestorationClock.Domino
open SkewExistenceAyb.Grids SkewExistenceAyb.Induction

/-- A finite nonempty family with a total, transitive relation has a least member. -/
private theorem exists_least_of_total {α : Type*} (rel : α → α → Prop)
    (refl : ∀ x, rel x x) (trans : ∀ {x y z}, rel x y → rel y z → rel x z)
    (s : Finset α) (hne : s.Nonempty) (total : ∀ x ∈ s, ∀ y ∈ s, rel x y ∨ rel y x) :
    ∃ z ∈ s, ∀ x ∈ s, rel z x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (not_nonempty_empty hne).elim
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp hs, insert_empty]
      exact ⟨a, mem_singleton_self _, fun x hx => (mem_singleton.1 hx).symm ▸ refl a⟩
    obtain ⟨z, hz, lower⟩ :=
      ih hs (fun x hx y hy => total x (mem_insert_of_mem hx) y (mem_insert_of_mem hy))
    rcases total a (mem_insert_self _ _) z (mem_insert_of_mem hz) with az | za
    · refine ⟨a, mem_insert_self _ _, fun x hx => ?_⟩
      rcases mem_insert.1 hx with rfl | hx
      · exact refl _
      · exact trans az (lower x hx)
    · refine ⟨z, mem_insert_of_mem hz, fun x hx => ?_⟩
      rcases mem_insert.1 hx with rfl | hx
      · exact za
      · exact lower x hx

/-- If the number of supersets of any member is capped, an incomparable pair remains after
removing the chosen differing list, provided the remaining family exceeds that cap. -/
theorem exists_incomparable_avoiding {α : Type*} {s : Finset α} {z : α} {m : ℕ}
    (rel : α → α → Prop) (refl : ∀ x, rel x x) (trans : ∀ {x y z}, rel x y → rel y z → rel x z)
    [∀ x y, Decidable (rel x y)]
    (cap : ∀ x ∈ s, (s.filter (rel x)).card ≤ m) (size : m + 1 < s.card) :
    ∃ x ∈ s, ∃ y ∈ s, x ≠ z ∧ y ≠ z ∧ ¬rel x y ∧ ¬rel y x := by
  classical
  let L := s.erase z
  have big : m < L.card := by
    by_cases hz : z ∈ s
    · have h := card_erase_of_mem hz
      dsimp [L]
      omega
    · rw [show L = s from erase_eq_of_notMem hz]
      omega
  by_contra! none
  obtain ⟨x, hx, least⟩ := exists_least_of_total rel refl trans L (card_pos.1 (by omega))
    (fun a ha b hb => by
      obtain ⟨az, as'⟩ := mem_erase.1 ha
      obtain ⟨bz, bs'⟩ := mem_erase.1 hb
      by_cases h : rel a b
      · exact .inl h
      · exact .inr (none a as' b bs' az bz h))
  have le := card_le_card (show L ⊆ s.filter (rel x) from
    fun y hy => mem_filter.2 ⟨(mem_erase.1 hy).2, least y hy⟩)
  exact not_le_of_gt big (le.trans (cap x (mem_erase.1 hx).2))

/-- Given disjoint same-age sorts, one avoids any particular original difference. -/
theorem disjoint_sorts_avoid {α : Type*} {x y u v z : α}
    (xu : x ≠ u) (xv : x ≠ v) (yu : y ≠ u) (yv : y ≠ v) :
    (z ≠ x ∧ z ≠ y) ∨ (z ≠ u ∧ z ≠ v) := by
  classical
  by_cases a : z = x
  · exact .inr ⟨fun e => xu (a.symm.trans e), fun e => xv (a.symm.trans e)⟩
  by_cases b : z = y
  · exact .inr ⟨fun e => yu (b.symm.trans e), fun e => yv (b.symm.trans e)⟩
  · exact .inl ⟨a, b⟩

/-! ## Directed selection in the last differing aligned row -/

/-- Values in a directed row after the short item `z` has given its excess to `x`. -/
noncomputable def sortAlignedRow {α : Type*} (z x : α) (f : α → ℤ) (i : α) : ℤ := by
  classical
  exact if i = z then min (f z) (f x) else if i = x then max (f z) (f x) else f i

/-- If a directed sort erases a differing row, both its operands differed there. This uses
conservation of the two operands' occupancy, not an outside difference. -/
theorem both_differ_of_erased_row {α : Type*} {family : Finset α} {z x : α}
    (hz : z ∈ family) (hx : x ∈ family) (zx : z ≠ x) {f g : α → ℤ}
    (diff : ∃ i ∈ family, f i ≠ g i)
    (erased : ∀ i ∈ family, sortAlignedRow z x f i = sortAlignedRow z x g i) :
    f z ≠ g z ∧ f x ≠ g x := by
  classical
  have lo : min (f z) (f x) = min (g z) (g x) := by simpa [sortAlignedRow] using erased z hz
  have hi : max (f z) (f x) = max (g z) (g x) := by
    simpa [sortAlignedRow, zx.symm] using erased x hx
  have sum : f z + f x = g z + g x := by omega
  have impossible : ¬(f z = g z ∧ f x = g x) := by
    rintro ⟨hz, hx⟩
    obtain ⟨i, im, hi⟩ := diff
    by_cases iz : i = z
    · exact hi (iz.symm ▸ hz)
    by_cases ix : i = x
    · exact hi (ix.symm ▸ hx)
    · exact hi (by simpa [sortAlignedRow, iz, ix] using erased i im)
  exact ⟨fun hz => impossible ⟨hz, by omega⟩, fun hx => impossible ⟨by omega, hx⟩⟩

/-- Choose which full slot receives the short slot. The other full slot changes somewhere,
and the first differing aligned row still differs after sorting. Those are separate assertions. -/
theorem choose_directed_operand {α : Type*} {family : Finset α} {z x y : α} {f g : α → ℤ}
    (hz : z ∈ family) (hx : x ∈ family) (hy : y ∈ family)
    (zx : z ≠ x) (zy : z ≠ y) (xy : x ≠ y)
    (changes : α → Prop) (detect : ∀ i, f i ≠ g i → changes i)
    (fullChanges : changes x ∨ changes y) (diff : ∃ i ∈ family, f i ≠ g i) :
    (changes y ∧ ∃ i ∈ family, sortAlignedRow z x f i ≠ sortAlignedRow z x g i) ∨
    (changes x ∧ ∃ i ∈ family, sortAlignedRow z y f i ≠ sortAlignedRow z y g i) := by
  classical
  by_cases cy : changes y
  · by_cases keep : ∃ i ∈ family, sortAlignedRow z x f i ≠ sortAlignedRow z x g i
    · exact .inl ⟨cy, keep⟩
    have ex : ∀ i ∈ family, sortAlignedRow z x f i = sortAlignedRow z x g i :=
      fun i im => not_not.mp (fun h => keep ⟨i, im, h⟩)
    have dx := (both_differ_of_erased_row hz hx zx diff ex).2
    exact .inr ⟨detect x dx, x, hx, by simpa [sortAlignedRow, zx.symm, xy] using dx⟩
  · refine .inr ⟨fullChanges.resolve_right cy, ?_⟩
    by_contra! no
    exact cy (detect y (both_differ_of_erased_row hz hy zy diff no).2)

/-! ## Charges and heights on the original words -/

/-- The nonconstant full family. -/
noncomputable def varyingFull (A B : Diagram) (p : ℕ) : Finset (Label × ℕ) :=
  fullSlots (span A % p) ∩ varying A B p

/-- The nonconstant short family. -/
noncomputable def varyingShort (A B : Diagram) (p : ℕ) : Finset (Label × ℕ) :=
  shortSlots p (span A % p) ∩ varying A B p

/-- The bit of an original slot at one of its visits. -/
def visitBit (A : Diagram) (p t : ℕ) (x : Label × ℕ) : ℤ := bit A x.1 (p * t + x.2)

/-- The threshold subtracted from the occupied varying short bits in one block. -/
noncomputable def shortThreshold (A B : Diagram) (p : ℕ) : ℤ :=
  (p : ℤ) - 1 - (span A % p : ℕ) -
    ∑ x ∈ shortSlots p (span A % p) \ varyingShort A B p, visitBit A p 0 x

/-- The original entering height of the next complete age, computed from the short charge.
This is valid on each word with the same threshold. -/
theorem short_height_charge {A B : Diagram} {N p : ℕ} (h : Counterexample N A B p) {t : ℕ}
    (ht : t < span A / p) :
    (heightTo A (p * (t + 1)) = heightTo A (p * t + (span A % p + 1)) +
      (∑ x ∈ varyingShort A B p, visitBit A p t x) - shortThreshold A B p) ∧
    (heightTo B (p * (t + 1)) = heightTo B (p * t + (span A % p + 1)) +
      (∑ x ∈ varyingShort A B p, visitBit B p t x) - shortThreshold A B p) := by
  classical
  have p0 : 0 < p := Nat.zero_lt_of_lt h.one_lt
  have w := Nat.mod_lt (span A) p0
  let S := shortSlots p (span A % p)
  let V := varyingShort A B p
  have sub : V ⊆ S := inter_subset_left
  have fixed (x : Label × ℕ) (hx : x ∈ S \ V) :
      visitBit A p t x = visitBit A p 0 x ∧ visitBit B p t x = visitBit A p 0 x := by
    obtain ⟨hs, hv⟩ := mem_sdiff.1 hx
    obtain ⟨short, lt⟩ := mem_shortSlots.1 hs
    have con : SlotConstant A B p x := by
      by_contra nc
      exact hv (mem_inter.2 ⟨hs, mem_varying.2 ⟨lt, nc⟩⟩)
    obtain ⟨b, hb⟩ := con
    have a0 := (hb 0 (Nat.zero_le _)).1
    have th : t ≤ horizon (span A) p x.2 := by
      rw [horizon, ite_eq_right (not_le_of_gt short)]
      omega
    change visitBit A p 0 x = b at a0
    rw [a0]
    exact hb t th
  constructor
  · rw [heightTo_short A w, shortThreshold, ← sum_sdiff sub]
    change _ + ((∑ x ∈ S \ V, visitBit A p t x) + ∑ x ∈ V, visitBit A p t x) - _ = _
    rw [sum_congr rfl (fun x hx => (fixed x hx).1)]
    ring
  · rw [heightTo_short B w, shortThreshold, ← sum_sdiff sub]
    change _ + ((∑ x ∈ S \ V, visitBit B p t x) + ∑ x ∈ V, visitBit B p t x) - _ = _
    rw [sum_congr rfl (fun x hx => (fixed x hx).2)]
    ring

/-- The two boundary heights of the full family add up to the number of varying full slots. -/
theorem full_count_eq_boundaries {A B : Diagram} {N p : ℕ} (h : IsMinimal N A B p) :
    ((varyingFull A B p).card : ℤ) =
      heightTo A (span A % p + 1) + heightTo A (p * (span A / p)) ∧
    ((varyingFull A B p).card : ℤ) =
      heightTo B (span A % p + 1) + heightTo B (p * (span A / p)) := by
  classical
  have p0 : 0 < p := Nat.zero_lt_of_lt h.one_lt
  let S := fullSlots (span A % p)
  let V := varyingFull A B p
  let M := span A / p
  let f (C : Diagram) (x : Label × ℕ) := visitBit C p 0 x - visitBit C p M x
  have sub : V ⊆ S := inter_subset_left
  have const (x) (hx : x ∈ S \ V) : f A x = 0 ∧ f B x = 0 := by
    obtain ⟨hs, hv⟩ := mem_sdiff.1 hx
    have ws := mem_fullSlots.1 hs
    have con : SlotConstant A B p x := by
      by_contra nc
      exact hv (mem_inter.2 ⟨hs, mem_varying.2 ⟨ws.trans_lt (Nat.mod_lt _ p0), nc⟩⟩)
    obtain ⟨b, hb⟩ := con
    have hm : M ≤ horizon (span A) p x.2 := by simp [horizon, ws, M]
    exact ⟨sub_eq_zero.mpr ((hb 0 (Nat.zero_le _)).1.trans (hb M hm).1.symm),
      sub_eq_zero.mpr ((hb 0 (Nat.zero_le _)).2.trans (hb M hm).2.symm)⟩
  have one (x) (hx : x ∈ V) : f A x = 1 ∧ f B x = 1 := by
    obtain ⟨h1, h2, h3, h4⟩ := h.full_descends (mem_inter.1 hx).2
      (mem_fullSlots.1 (mem_inter.1 hx).1)
    simpa [f, M, visitBit] using And.intro (show bit A x.1 x.2 -
      bit A x.1 (p * (span A / p) + x.2) = 1 by rw [h1, h3, sub_zero])
      (show bit B x.1 x.2 - bit B x.1 (p * (span A / p) + x.2) = 1 by rw [h2, h4, sub_zero])
  have a : (∑ x ∈ S, f A x) = (V.card : ℤ) := by
    rw [← sum_sdiff sub, sum_eq_zero (fun x hx => (const x hx).1), zero_add,
      sum_congr rfl (fun x hx => (one x hx).1)]
    simp
  have b : (∑ x ∈ S, f B x) = (V.card : ℤ) := by
    rw [← sum_sdiff sub, sum_eq_zero (fun x hx => (const x hx).2), zero_add,
      sum_congr rfl (fun x hx => (one x hx).2)]
    simp
  have iA := sum_indicator h.left p
  have iB := sum_indicator h.right p
  rw [h.toCounterexample.spans] at iB
  constructor
  · exact a.symm.trans (by simpa [S, M, f, visitBit] using iA)
  · exact b.symm.trans (by simpa [S, M, f, visitBit] using iB)

/-- If the smallest short slot is occupied, the next age starts at height at least two
provided the short threshold is strictly below the size of the short family. -/
theorem smallest_short_safe {A B : Diagram} {N p : ℕ} (h : Counterexample N A B p)
    {z : Label × ℕ} (small : ∀ x ∈ varyingShort A B p, ∀ t < span A / p,
      visitBit A p t z ≤ visitBit A p t x ∧ visitBit B p t z ≤ visitBit B p t x)
    (threshold : shortThreshold A B p < ((varyingShort A B p).card : ℤ)) :
    (∀ t < span A / p, visitBit A p t z = 1 → 1 < heightTo A (p * (t + 1))) ∧
    (∀ t < span A / p, visitBit B p t z = 1 → 1 < heightTo B (p * (t + 1))) := by
  have p0 : 0 < p := Nat.zero_lt_of_lt h.one_lt
  let M := span A / p
  let w := span A % p
  let S := varyingShort A B p
  have wlt : w < p := Nat.mod_lt _ p0
  have dec : p * M + w = span A := Nat.div_add_mod _ _
  have fits (t : ℕ) (ht : t < M) : p * t + p ≤ span A := by
    have le := Nat.mul_le_mul_left p (show t + 1 ≤ M by omega)
    rw [mul_add, mul_one] at le
    omega
  have block (C : Diagram) (hC : IsConnectedSkew C) (sC : span C = span A) (t : ℕ) (ht : t < M)
      (occ : ∀ x ∈ S, 1 ≤ visitBit C p t x)
      (charge : heightTo C (p * (t + 1)) = heightTo C (p * t + (w + 1)) +
        (∑ x ∈ S, visitBit C p t x) - shortThreshold A B p) :
      1 < heightTo C (p * (t + 1)) := by
    have hb := fits t ht
    have ones : ∀ x ∈ S, visitBit C p t x = 1 := by
      intro x hx
      have xr := (mem_shortSlots.1 (mem_inter.1 hx).1).2
      have bin := Grids.bit_binary hC x.1 (k := p * t + x.2) (by rw [sC]; omega)
      have one := occ x hx
      change 1 ≤ bit C x.1 (p * t + x.2) at one
      exact bin.resolve_left (by omega)
    rw [sum_congr rfl ones, sum_const, nsmul_eq_mul, mul_one] at charge
    have pos := heightTo_pos hC (n := p * t + (w + 1)) (by omega) (by rw [sC]; omega)
    change shortThreshold A B p < (S.card : ℤ) at threshold
    omega
  exact ⟨fun t ht hz => block A h.left rfl t ht (fun x hx => hz ▸ (small x hx t ht).1)
      (short_height_charge h ht).1,
    fun t ht hz => block B h.right h.spans t ht (fun x hx => hz ▸ (small x hx t ht).2)
      (short_height_charge h ht).2⟩

/-- With exactly two varying full slots, the first exit and last entrance of the full family
both have height one. -/
theorem full_boundary_heights_of_two {A B : Diagram} {N p : ℕ} (h : IsMinimal N A B p)
    (two : (varyingFull A B p).card = 2) :
    (heightTo A (span A % p + 1) = 1 ∧ heightTo A (p * (span A / p)) = 1) ∧
    (heightTo B (span A % p + 1) = 1 ∧ heightTo B (p * (span A / p)) = 1) := by
  have p0 : 0 < p := Nat.zero_lt_of_lt h.one_lt
  have M0 := h.toCounterexample.blocks_pos
  have dec := Nat.div_add_mod (span A) p
  have w := Nat.mod_lt (span A) p0
  have pM := Nat.le_mul_of_pos_right p M0
  have pos (C : Diagram) (hC : IsConnectedSkew C) (sC : span C = span A) :
      0 < heightTo C (span A % p + 1) ∧ 0 < heightTo C (p * (span A / p)) :=
    ⟨heightTo_pos hC (by omega) (by rw [sC]; omega),
      heightTo_pos hC (by omega) (by rw [sC]; omega)⟩
  obtain ⟨a, b⟩ := full_count_eq_boundaries h
  rw [two] at a b
  obtain ⟨a0, aM⟩ := pos A h.left rfl
  obtain ⟨b0, bM⟩ := pos B h.right h.toCounterexample.spans
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- The first and last short blocks bound the short-family threshold between zero and the
number of nonconstant short slots. -/
theorem short_threshold_bounds {A B : Diagram} {N p : ℕ} (h : IsMinimal N A B p)
    (two : (varyingFull A B p).card = 2) :
    0 ≤ shortThreshold A B p ∧ shortThreshold A B p ≤ (varyingShort A B p).card := by
  let M := span A / p
  let w := span A % p
  let S := varyingShort A B p
  have M0 := h.toCounterexample.blocks_pos
  have p0 : 0 < p := Nat.zero_lt_of_lt h.one_lt
  have pw : w < p := Nat.mod_lt _ p0
  have dec : p * M + w = span A := Nat.div_add_mod _ _
  obtain ⟨⟨first, last⟩, _⟩ := full_boundary_heights_of_two h two
  have final := (short_height_charge h.toCounterexample (t := M - 1) (by omega)).1
  rw [show (M - 1) + 1 = span A / p by omega, last] at final
  have firstRow := (short_height_charge h.toCounterexample (t := 0) M0).1
  rw [Nat.zero_add, mul_one, mul_zero, zero_add, first] at firstRow
  have fp := heightTo_pos h.left (n := p) p0 (by
    have le : p ≤ p * M := Nat.le_mul_of_pos_right p M0
    omega)
  have mp := heightTo_pos h.left (n := p * (M - 1) + (w + 1)) (by omega) (by
    have le := Nat.mul_le_mul_left p (show M - 1 + 1 ≤ M by omega)
    rw [mul_add, mul_one] at le
    omega)
  have zl : 0 ≤ ∑ x ∈ S, visitBit A p (M - 1) x := by
    refine sum_nonneg fun x hx => ?_
    have xp := (mem_shortSlots.1 (mem_inter.1 hx).1).2
    have le := Nat.mul_le_mul_left p (show M - 1 + 1 ≤ M by omega)
    rw [mul_add, mul_one] at le
    have bin := Grids.bit_binary h.left x.1 (k := p * (M - 1) + x.2) (by omega)
    change 0 ≤ bit A x.1 (p * (M - 1) + x.2)
    omega
  have up : (∑ x ∈ S, visitBit A p 0 x) ≤ S.card := by
    calc
      _ ≤ ∑ _x ∈ S, (1 : ℤ) := by
        refine sum_le_sum fun x hx => ?_
        have xp := (mem_shortSlots.1 (mem_inter.1 hx).1).2
        have pM : p ≤ p * M := Nat.le_mul_of_pos_right p M0
        have bin := Grids.bit_binary h.left x.1 (k := x.2) (by omega)
        simpa [visitBit] using (show bit A x.1 x.2 ≤ 1 by omega)
      _ = _ := by simp
  change _ = heightTo A (p * (M - 1) + (w + 1)) +
    (∑ x ∈ S, visitBit A p (M - 1) x) - shortThreshold A B p at final
  change heightTo A p = 1 + (∑ x ∈ S, visitBit A p 0 x) - shortThreshold A B p at firstRow
  change 0 ≤ shortThreshold A B p ∧ shortThreshold A B p ≤ (S.card : ℤ)
  constructor <;> linarith

/-- The least simultaneous short list exists when the varying short lists form a nonempty chain. -/
theorem exists_smallest_short {A B : Diagram} {p : ℕ}
    (nonempty : (varyingShort A B p).Nonempty)
    (chain : ∀ x ∈ varyingShort A B p, ∀ y ∈ varyingShort A B p,
      (∀ t < span A / p,
        visitBit A p t x ≤ visitBit A p t y ∧ visitBit B p t x ≤ visitBit B p t y) ∨
      (∀ t < span A / p,
        visitBit A p t y ≤ visitBit A p t x ∧ visitBit B p t y ≤ visitBit B p t x)) :
    ∃ z ∈ varyingShort A B p, ∀ x ∈ varyingShort A B p, ∀ t < span A / p,
      visitBit A p t z ≤ visitBit A p t x ∧ visitBit B p t z ≤ visitBit B p t x := by
  classical
  exact exists_least_of_total (fun x y => ∀ t < span A / p,
      visitBit A p t x ≤ visitBit A p t y ∧ visitBit B p t x ≤ visitBit B p t y)
    (fun _ _ _ => ⟨le_rfl, le_rfl⟩) (fun a b t ht => ⟨(a t ht).1.trans (b t ht).1,
      (a t ht).2.trans (b t ht).2⟩) _ nonempty chain

/-- The greatest short list gives the reverse safety bound: at a zero of that list all varying
short slots are zero, so the preceding full exit is at least two when the threshold is positive. -/
theorem greatest_short_reverse_boundary {A B : Diagram} {N p : ℕ} (h : Counterexample N A B p)
    {z : Label × ℕ} (large : ∀ x ∈ varyingShort A B p, ∀ t < span A / p,
      visitBit A p t x ≤ visitBit A p t z ∧ visitBit B p t x ≤ visitBit B p t z)
    (threshold : 0 < shortThreshold A B p) :
    (∀ t < span A / p, visitBit A p t z = 0 → 1 < heightTo A (p * t + (span A % p + 1))) ∧
    (∀ t < span A / p, visitBit B p t z = 0 → 1 < heightTo B (p * t + (span A % p + 1))) := by
  have p0 := Nat.zero_lt_of_lt h.one_lt
  let M := span A / p
  let w := span A % p
  let S := varyingShort A B p
  have dec : p * M + w = span A := Nat.div_add_mod _ _
  have block (C : Diagram) (hC : IsConnectedSkew C) (sC : span C = span A) (t : ℕ) (ht : t < M)
      (occ : ∀ x ∈ S, visitBit C p t x ≤ 0)
      (charge : heightTo C (p * (t + 1)) = heightTo C (p * t + (w + 1)) +
        (∑ x ∈ S, visitBit C p t x) - shortThreshold A B p) :
      1 < heightTo C (p * t + (w + 1)) := by
    have fit := Nat.mul_le_mul_left p (show t + 1 ≤ M by omega)
    have none : ∀ x ∈ S, visitBit C p t x = 0 := by
      intro x hx
      have xr := (mem_shortSlots.1 (mem_inter.1 hx).1).2
      have eq := fit
      rw [mul_add, mul_one] at eq
      have b := Grids.bit_binary hC x.1 (k := p * t + x.2) (by rw [sC]; omega)
      have h' := occ x hx
      change bit C x.1 (p * t + x.2) ≤ 0 at h'
      exact b.resolve_right (by omega)
    rw [sum_eq_zero none, add_zero] at charge
    have pos := heightTo_pos hC (n := p * (t + 1)) (Nat.mul_pos p0 (by omega)) (by rw [sC]; omega)
    omega
  exact ⟨fun t ht hz => block A h.left rfl t ht (fun x hx => hz ▸ (large x hx t ht).1)
      (short_height_charge h ht).1,
    fun t ht hz => block B h.right h.spans t ht (fun x hx => hz ▸ (large x hx t ht).2)
      (short_height_charge h ht).2⟩

/-- The greatest original short list is safe after turning, at the reflected and complemented
short slot. The bound is checked at the actual turned complete-age boundary. -/
theorem greatest_short_safe_after_turn {A B : Diagram} {N p : ℕ} (h : Counterexample N A B p)
    {z : Label × ℕ} (hz : z ∈ shortSlots p (span A % p))
    (large : ∀ x ∈ varyingShort A B p, ∀ t < span A / p,
      visitBit A p t x ≤ visitBit A p t z ∧ visitBit B p t x ≤ visitBit B p t z)
    (threshold : 0 < shortThreshold A B p) :
    let z' := (z.1.swap, span A % p + p - z.2)
    (∀ t < span A / p, visitBit (rotate A) p t z' = 1 →
      1 < heightTo (rotate A) (p * (t + 1))) ∧
    ∀ t < span A / p, visitBit (rotate B) p t z' = 1 →
      1 < heightTo (rotate B) (p * (t + 1)) := by
  let M := span A / p
  let w := span A % p
  have dec : p * M + w = span A := Nat.div_add_mod _ _
  have p0 := Nat.zero_lt_of_lt h.one_lt
  obtain ⟨wz, zp⟩ := mem_shortSlots.1 hz
  obtain ⟨a, b⟩ := greatest_short_reverse_boundary h large threshold
  have safe (C : Diagram) (hC : IsConnectedSkew C) (sC : span C = span A)
      (boundary : ∀ u < M, visitBit C p u z = 0 → 1 < heightTo C (p * u + (w + 1)))
      (t : ℕ) (ht : t < M) (occ : visitBit (rotate C) p t (z.1.swap, w + p - z.2) = 1) :
      1 < heightTo (rotate C) (p * (t + 1)) := by
    let u := M - (t + 1)
    have uM : u < M := by dsimp [u]; omega
    have eq : p * u + p * (t + 1) = p * M := by
      rw [← mul_add, Nat.sub_add_cancel (show t + 1 ≤ M by omega)]
    have em : p * t + (w + p - z.2) + (p * u + z.2) = span A := by
      rw [mul_add, mul_one] at eq
      omega
    have le : p * t + (w + p - z.2) ≤ span C := by rw [sC]; omega
    change bit (rotate C) z.1.swap (p * t + (w + p - z.2)) = 1 at occ
    rw [bit_rotate hC le, sC, show span A - (p * t + (w + p - z.2)) = p * u + z.2 by omega,
      Label.swap_swap] at occ
    have base := boundary u uM (by change bit C z.1 (p * u + z.2) = 0; omega)
    have p1 := Nat.mul_pos p0 (Nat.succ_pos t)
    have htC : p * (t + 1) - 1 < span C := by rw [sC]; omega
    have rot := heightB_rotate hC htC
    have ht' : heightTo (rotate C) (p * (t + 1)) = heightB (rotate C) (p * (t + 1) - 1) := by
      nth_rw 1 [show p * (t + 1) = (p * (t + 1) - 1) + 1 by omega]
      rfl
    rw [ht', rot, sC, show span A - 1 - (p * (t + 1) - 1) = p * u + w by omega]
    have hbase : heightTo C (p * u + (w + 1)) = heightB C (p * u + w) := by
      rw [← add_assoc]
      rfl
    rwa [← hbase]
  exact ⟨safe A h.left rfl a, safe B h.right h.spans b⟩

/-! ## The first relevant row in the original words -/

/-- The forward aligned row: full age `t`, short age `t - 1`.
At row zero the short positions do not exist. -/
def alignedBit (A : Diagram) (p w t : ℕ) (x : Label × ℕ) : ℤ :=
  if x.2 ≤ w then visitBit A p t x
  else if t = 0 then 0 else visitBit A p (t - 1) x

/-- A physical position lies in the corresponding original aligned row. -/
theorem alignedBit_at_position (A : Diagram) {p w i : ℕ} (l : Label) :
    alignedBit A p w (i / p + if i % p ≤ w then 0 else 1) (l, i % p) = bit A l i := by
  have dec := Nat.div_add_mod i p
  by_cases full : i % p ≤ w
  · simp only [alignedBit, full, ite_true, add_zero, visitBit, dec]
  · simp only [alignedBit, full, ite_false, Nat.add_sub_cancel, visitBit, dec]
    rw [ite_eq_right (Nat.succ_ne_zero (i / p))]

/-- A nonliteral pair differs at a last forward aligned row. Every subsequent row agrees and
therefore precedes the difference after turning. -/
theorem exists_last_differing_aligned_row {A B : Diagram} {N p : ℕ} (h : Counterexample N A B p) :
    ∃ t ≤ span A / p, (∃ x ∈ slots p, alignedBit A p (span A % p) t x ≠
      alignedBit B p (span A % p) t x) ∧
      ∀ s ≤ span A / p, t < s → ∀ x ∈ slots p, alignedBit A p (span A % p) s x =
        alignedBit B p (span A % p) s x := by
  classical
  have p0 := Nat.zero_lt_of_lt h.one_lt
  let M := span A / p
  let w := span A % p
  let differs (t : ℕ) := ∃ x ∈ slots p, alignedBit A p w t x ≠ alignedBit B p w t x
  let rows := (range (M + 1)).filter differs
  have different : ∃ i < span A, ∃ l, bit A l i ≠ bit B l i := by
    by_contra! same
    have words (k : ℕ) (hk : k < span A) : wordX A k = wordX B k ∧ wordY A k = wordY B k := by
      have x := same k hk .X
      change 1 - wordX A k = 1 - wordX B k at x
      exact ⟨by omega, same k hk .Y⟩
    exact h.nonliteral (eq_translate_of_window_words h.left h.right (p := span A) (w := 0)
      (by exact SkewRestorationClock.Words.span_pos h.left) (by simp) (by simp [h.spans])
      (fun k _ hk => words k hk) (fun k _ hk => words k (by simpa using hk)))
  obtain ⟨i, iN, l, hl⟩ := different
  let row := i / p + if i % p ≤ w then 0 else 1
  have rowM : row ≤ M := by
    have dec := Nat.div_add_mod i p
    have spanDec : p * M + w = span A := Nat.div_add_mod _ _
    have wp : w < p := Nat.mod_lt _ p0
    by_cases f : i % p ≤ w
    · have eq : row = i / p := by simp [row, f]
      by_contra! bad
      have le := Nat.mul_le_mul_left p (show M + 1 ≤ i / p by omega)
      rw [mul_add, mul_one] at le
      omega
    · have eq : row = i / p + 1 := by simp [row, f]
      by_contra! bad
      have le := Nat.mul_le_mul_left p (show M ≤ i / p by omega)
      omega
  have diff : differs row := ⟨(l, i % p), mem_slots.2 (Nat.mod_lt _ p0), by
    rw [show row = i / p + (if i % p ≤ w then 0 else 1) from rfl,
      alignedBit_at_position A, alignedBit_at_position B]
    exact hl⟩
  have nonempty : rows.Nonempty := ⟨row, mem_filter.2 ⟨mem_range.2 (by omega), diff⟩⟩
  obtain ⟨hm, hd⟩ := mem_filter.1 (max'_mem rows nonempty)
  refine ⟨rows.max' nonempty, by have := mem_range.mp hm; omega, hd, ?_⟩
  intro s sM ms x hx
  by_contra ne
  have h' : s ∈ rows := mem_filter.2 ⟨mem_range.2 (by omega), ⟨x, hx, ne⟩⟩
  exact (not_le_of_gt ms) (le_max' rows _ h')

/-- Later original aligned rows agree if and only if the associated proper prefix of the
genuinely turned words agrees (only the forward implication is needed below). -/
theorem turns_agree_before_aligned_row {A B : Diagram} {N p t : ℕ}
    (h : Counterexample N A B p) (tM : t ≤ span A / p)
    (later : ∀ s ≤ span A / p, t < s → ∀ x ∈ slots p, alignedBit A p (span A % p) s x =
      alignedBit B p (span A % p) s x) :
    ∀ j < p * (span A / p - t), ∀ l, bit (rotate A) l j = bit (rotate B) l j := by
  have p0 := Nat.zero_lt_of_lt h.one_lt
  let M := span A / p
  let w := span A % p
  have m := h.spans
  have dec : p * M + w = span A := Nat.div_add_mod _ _
  have wp : w < p := Nat.mod_lt _ p0
  intro j hj l
  change j < p * (M - t) at hj
  have mul := Nat.mul_le_mul_left p (Nat.sub_le M t)
  have jN : j ≤ span A := by omega
  let i := span A - j
  let row := i / p + if i % p ≤ w then 0 else 1
  have iN : i ≤ span A := Nat.sub_le _ _
  have eq := Nat.div_add_mod i p
  have splitSum : p * (M - t) + p * t = p * M := by rw [← mul_add, Nat.sub_add_cancel tM]
  have past : p * t + w < i := by dsimp [i]; omega
  have ⟨later', atMost⟩ : t < row ∧ row ≤ M := by
    by_cases f : i % p ≤ w
    · have r : row = i / p := by simp [row, f]
      rw [r]
      constructor
      · by_contra! neg
        have := Nat.mul_le_mul_left p neg
        omega
      · by_contra! pos
        have e := Nat.mul_le_mul_left p (show M + 1 ≤ i / p by omega)
        rw [mul_add, mul_one] at e
        omega
    · have r : row = i / p + 1 := by simp [row, f]
      rw [r]
      constructor
      · by_contra! neg
        have e := Nat.mul_le_mul_left p neg
        rw [mul_add, mul_one] at e
        have := Nat.mod_lt i p0
        omega
      · by_contra! pos
        have := Nat.mul_le_mul_left p (show M ≤ i / p by omega)
        omega
  have bit := later row atMost later' (l.swap, i % p) (mem_slots.2 (Nat.mod_lt _ p0))
  rw [show row = i / p + (if i % p ≤ w then 0 else 1) from rfl,
    alignedBit_at_position A, alignedBit_at_position B] at bit
  rw [bit_rotate h.left jN, bit_rotate h.right (m.symm ▸ jN), m, bit]

/-- Choose the forward directed operands using the original words. The chosen full slot's
complement among the two full candidates changes somewhere, while the actual min/max row
comparison is nonzero in the last differing aligned row. The same short-slot safety bound
then applies regardless of which full slot is chosen. -/
theorem directed_choice_at_last_row {A B : Diagram} {N p : ℕ} (h : Counterexample N A B p)
    {x y z : Label × ℕ} (xy : x ≠ y)
    (xFull : x ∈ fullSlots (span A % p)) (yFull : y ∈ fullSlots (span A % p))
    (zShort : z ∈ shortSlots p (span A % p))
    (changed : (∃ t ≤ span A / p, visitBit A p t x ≠ visitBit B p t x) ∨
      ∃ t ≤ span A / p, visitBit A p t y ≠ visitBit B p t y)
    (small : ∀ u ∈ varyingShort A B p, ∀ t < span A / p,
      visitBit A p t z ≤ visitBit A p t u ∧ visitBit B p t z ≤ visitBit B p t u)
    (threshold : shortThreshold A B p < ((varyingShort A B p).card : ℤ)) :
    ∃ t ≤ span A / p, ∃ r o : Label × ℕ, ((r = x ∧ o = y) ∨ (r = y ∧ o = x)) ∧
      (∃ s ≤ span A / p, visitBit A p s o ≠ visitBit B p s o) ∧
      (∃ i ∈ slots p, sortAlignedRow z r (alignedBit A p (span A % p) t) i ≠
        sortAlignedRow z r (alignedBit B p (span A % p) t) i) ∧
      (∀ j < p * (span A / p - t), ∀ l, bit (rotate A) l j = bit (rotate B) l j) ∧
      (∀ j < span A / p, visitBit A p j z = 1 → 1 < heightTo A (p * (j + 1))) ∧
      (∀ j < span A / p, visitBit B p j z = 1 → 1 < heightTo B (p * (j + 1))) := by
  have p0 := Nat.zero_lt_of_lt h.one_lt
  have wp := Nat.mod_lt (span A) p0
  have xw := mem_fullSlots.1 xFull
  have yw := mem_fullSlots.1 yFull
  obtain ⟨zw, zp⟩ := mem_shortSlots.1 zShort
  have zx : z ≠ x := fun eq => (not_lt_of_ge xw) (eq ▸ zw)
  have zy : z ≠ y := fun eq => (not_lt_of_ge yw) (eq ▸ zw)
  obtain ⟨t, tM, diff, later⟩ := exists_last_differing_aligned_row h
  let change (u : Label × ℕ) := ∃ j ≤ span A / p,
    alignedBit A p (span A % p) j u ≠ alignedBit B p (span A % p) j u
  have changed' : change x ∨ change y := by
    rcases changed with ⟨j, hj, ne⟩ | ⟨j, hj, ne⟩
    · exact .inl ⟨j, hj, by simpa [alignedBit, xw] using ne⟩
    · exact .inr ⟨j, hj, by simpa [alignedBit, yw] using ne⟩
  have keep := choose_directed_operand (mem_slots.2 zp) (mem_slots.2 (xw.trans_lt wp))
    (mem_slots.2 (yw.trans_lt wp)) zx zy xy change (fun i ne => ⟨t, tM, ne⟩) changed' diff
  have before := turns_agree_before_aligned_row h tM later
  obtain ⟨safeA, safeB⟩ := smallest_short_safe h small threshold
  rcases keep with ⟨⟨j, hj, c⟩, keep⟩ | ⟨⟨j, hj, c⟩, keep⟩
  · exact ⟨t, tM, x, y, .inl ⟨rfl, rfl⟩, ⟨j, hj, by simpa [alignedBit, yw] using c⟩,
      keep, before, safeA, safeB⟩
  · exact ⟨t, tM, y, x, .inr ⟨rfl, rfl⟩, ⟨j, hj, by simpa [alignedBit, xw] using c⟩,
      keep, before, safeA, safeB⟩

/-! ## The actual min/max on padded aligned rows -/

/-- The padded directed sort acts on each aligned row by exactly `sortAlignedRow`, including
the initial row where the short entry is absent and the donor head is unchanged. -/
theorem alignedBit_of_directed_sort {A D : Diagram} (hA : IsConnectedSkew A)
    {q r₁ r₂ t : ℕ} (short : span A % q < r₁) (r₁q : r₁ < q) (full : r₂ < span A % q)
    (ht : t ≤ span A / q)
    (DX : ∀ n ≤ span A, bit D .X n = bit A .X n)
    (DY : ∀ n ≤ span A, bit D .Y n =
      if n < span A ∧ n % q = r₁ then min (bit A .Y n) (bit A .Y ((n / q + 1) * q + r₂))
      else if n < span A ∧ n % q = r₂ ∧ 1 ≤ n / q then
        max (bit A .Y ((n / q - 1) * q + r₁)) (bit A .Y n)
      else bit A .Y n) :
    ∀ u ∈ slots q, alignedBit D q (span A % q) t u =
      sortAlignedRow (.Y, r₁) (.Y, r₂) (alignedBit A q (span A % q) t) u := by
  let M := span A / q
  let w := span A % q
  have q0 := Nat.zero_lt_of_lt r₁q
  have dec : q * M + w = span A := Nat.div_add_mod _ _
  have wq : w < q := Nat.mod_lt _ q0
  have rq : r₂ < q := full.trans wq
  have neg : ¬r₁ ≤ span A % q := not_le_of_gt short
  have fullFit (r : ℕ) (hr : r ≤ w) : q * t + r ≤ span A := by
    have le : q * t ≤ q * M := Nat.mul_le_mul_left q ht
    omega
  have shortFit (r : ℕ) (hr : r < q) (t0 : 0 < t) : q * (t - 1) + r < span A := by
    have le : q * (t - 1 + 1) ≤ q * M := Nat.mul_le_mul_left q (by omega)
    rw [mul_add, mul_one] at le
    omega
  have split (s r : ℕ) (hr : r < q) : (q * s + r) % q = r ∧ (q * s + r) / q = s := by
    rw [mul_comm q s, Nat.mul_add_mod', Nat.mod_eq_of_lt hr,
      Nat.add_comm, Nat.add_mul_div_right _ _ q0, Nat.div_eq_of_lt hr, zero_add]
    exact ⟨rfl, rfl⟩
  rintro ⟨l, r⟩ hr
  have hq := mem_slots.1 hr
  cases l
  · simp only [sortAlignedRow, Prod.mk.injEq, reduceCtorEq, false_and, ite_false, alignedBit]
    by_cases hr : r ≤ w
    · rw [ite_eq_left hr, ite_eq_left hr, visitBit, visitBit, DX _ (fullFit r hr)]
    · rw [ite_eq_right hr, ite_eq_right hr]
      by_cases z : t = 0
      · simp [z]
      · rw [ite_eq_right z, ite_eq_right z, visitBit, visitBit,
          DX _ (shortFit r hq (Nat.pos_of_ne_zero z)).le]
  by_cases rz : r = r₁
  · subst r
    rw [sortAlignedRow, ite_eq_left rfl]
    simp only [alignedBit, neg, ite_false, full.le, ite_true, visitBit]
    by_cases z : t = 0
    · rw [ite_eq_left z, ite_eq_left z, z]
      have b := Grids.bit_binary hA .Y (fullFit r₂ full.le)
      change 0 = min 0 (bit A .Y (q * 0 + r₂))
      rw [z] at b
      omega
    · have t0 := Nat.pos_of_ne_zero z
      have fit := shortFit r₁ r₁q t0
      obtain ⟨mod, div⟩ := split (t - 1) r₁ r₁q
      simp only [z, ite_false]
      rw [DY _ fit.le, ite_eq_left ⟨fit, mod⟩, div, Nat.sub_add_cancel (by omega), mul_comm t q]
  by_cases rr : r = r₂
  · subst r
    have nr : ((Label.Y, r₂) : Label × ℕ) ≠ (.Y, r₁) := fun h => rz (Prod.mk.inj h).2
    rw [sortAlignedRow, ite_eq_right nr, ite_eq_left rfl]
    simp only [alignedBit, full.le, ite_true, neg, ite_false, visitBit]
    have fit : q * t + r₂ < span A := by
      have le : q * t ≤ q * M := Nat.mul_le_mul_left q ht
      omega
    obtain ⟨mod, div⟩ := split t r₂ rq
    rw [DY _ fit.le, mod, div, ite_eq_right (fun h => rz h.2)]
    by_cases z : t = 0
    · rw [ite_eq_right (fun h => by omega), ite_eq_left z]
      have b := Grids.bit_binary hA .Y fit.le
      omega
    · rw [ite_eq_left ⟨fit, rfl, by omega⟩, ite_eq_right z, mul_comm (t - 1) q]
  have nz : ((Label.Y, r) : Label × ℕ) ≠ (.Y, r₁) := fun h => rz (Prod.mk.inj h).2
  have nr : ((Label.Y, r) : Label × ℕ) ≠ (.Y, r₂) := fun h => rr (Prod.mk.inj h).2
  rw [sortAlignedRow, ite_eq_right nz, ite_eq_right nr]
  simp only [alignedBit]
  by_cases f : r ≤ w
  · rw [ite_eq_left f, ite_eq_left f, visitBit, visitBit, DY _ (fullFit r f), (split t r hq).1,
      ite_eq_right (fun h => rz h.2), ite_eq_right (fun h => rr h.2.1)]
  rw [ite_eq_right f, ite_eq_right f]
  by_cases z : t = 0
  · simp [z]
  · rw [ite_eq_right z, ite_eq_right z, visitBit, visitBit,
      DY _ (shortFit r hq (Nat.pos_of_ne_zero z)).le, (split (t - 1) r hq).1,
      ite_eq_right (fun h => rz h.2), ite_eq_right (fun h => rr h.2.1)]

/-- A difference in a padded aligned row becomes a bit difference in its reflected age.
The zero head of the virtual short entry cannot witness a difference. -/
theorem exists_turn_difference_of_alignedBit {D E : Diagram} (hD : IsConnectedSkew D)
    (hE : IsConnectedSkew E) (spanEq : span D = span E) {q t : ℕ} (q0 : 0 < q)
    (ht : t ≤ span D / q)
    (diff : ∃ x ∈ slots q, alignedBit D q (span D % q) t x ≠ alignedBit E q (span D % q) t x) :
    ∃ k, q * (span D / q - t) ≤ k ∧ k < q * (span D / q - t + 1) ∧ k < span D ∧
      ∃ l, bit (rotate D) l k ≠ bit (rotate E) l k := by
  let M := span D / q
  let w := span D % q
  let b := M - t
  have dec : q * M + w = span D := Nat.div_add_mod _ _
  have wq := Nat.mod_lt (span D) q0
  obtain ⟨⟨l, r⟩, hr, hd⟩ := diff
  have rq : r < q := mem_slots.1 hr
  have existsPos : ∃ j ≤ span D, q * b ≤ span D - j ∧ span D - j < q * (b + 1) ∧
      bit D l j ≠ bit E l j := by
    by_cases f : r ≤ w
    · have qsum : q * b + q * t = q * M := by rw [← mul_add, Nat.sub_add_cancel ht]
      have le := Nat.mul_le_mul_left q ht
      refine ⟨q * t + r, by omega, by omega, ?_, ?_⟩
      · rw [mul_add, mul_one]
        omega
      · simpa [alignedBit, visitBit, show r ≤ span D % q from f] using hd
    have t0 : 0 < t := by
      by_contra! h
      have z : t = 0 := by omega
      exact hd (by simp [alignedBit, show ¬r ≤ span D % q from f, z])
    have qsum : q * b + q * (t - 1) + q = q * M := by
      calc
        _ = q * (b + (t - 1) + 1) := by rw [mul_add, mul_add, mul_one]
        _ = q * M := by congr 1; dsimp [b]; omega
    refine ⟨q * (t - 1) + r, by omega, by omega, ?_, ?_⟩
    · rw [mul_add, mul_one]
      omega
    · simpa [alignedBit, visitBit, show ¬r ≤ span D % q from f, t0.ne'] using hd
  obtain ⟨j, jN, lo, hi, dif⟩ := existsPos
  have j0 : 0 < j := Nat.pos_of_ne_zero fun z => dif (by rw [z, bit_zero, bit_zero])
  let k := span D - j
  have kN : k < span D := by
    have := SkewRestorationClock.Words.span_pos hD
    dsimp [k]
    omega
  refine ⟨k, lo, hi, kN, l.swap, ?_⟩
  rw [bit_rotate hD kN.le, bit_rotate hE (spanEq ▸ kN.le), ← spanEq, Label.swap_swap,
    show span D - k = j by dsimp [k]; omega]
  exact fun eq => dif (by omega)

/-- The actual sorted aligned-row difference is enough to certify the retained lag.
In particular the difference may be on the operand which was sorted. -/
theorem DirectedSorted.lag_on_turn_of_aligned_row {N p : ℕ} {C C' : Diagram}
    {LF LS : List (Option (Label × ℕ))} {P : SortPadding N p C C' LF LS} {r₁ r₂ a t : ℕ}
    (S : DirectedSorted P r₁ r₂) (r₁q : r₁ < P.q) (r₂0 : 0 < r₂)
    (short : P.F ≤ r₁) (full : r₂ < P.F - 1) (ht : t ≤ span P.A / P.q)
    (oldLag : IsLag P.counterexample.left P.counterexample.right (P.q * a))
    (ab : a ≤ span P.A / P.q - t)
    (before : ∀ n < P.q * (span P.A / P.q - t), ∀ l, bit (rotate P.A) l n = bit (rotate P.B) l n)
    (diff : ∃ u ∈ slots P.q,
      sortAlignedRow (.Y, r₁) (.Y, r₂) (alignedBit P.A P.q (span P.A % P.q) t) u ≠
        sortAlignedRow (.Y, r₁) (.Y, r₂) (alignedBit P.B P.q (span P.A % P.q) t) u) :
    IsLag (isConnectedSkew_rotate S.hD) (isConnectedSkew_rotate S.hE) (P.q * a) := by
  have q0 := Nat.zero_lt_of_lt r₁q
  have width : span P.A % P.q = P.F - 1 := by
    have room := P.shortRoom
    rw [P.spanA, mul_comm P.q, Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]
  have short' : span P.A % P.q < r₁ := by
    have room := P.fullRoom
    omega
  have full' : r₂ < span P.A % P.q := by rwa [width]
  have A := alignedBit_of_directed_sort P.counterexample.left short' r₁q full' ht S.DX S.DY
  have B := alignedBit_of_directed_sort P.counterexample.right
    (P.spanB.symm ▸ short') r₁q (P.spanB.symm ▸ full') (P.spanB.symm ▸ ht)
    (fun n hn => S.EX n (P.spanB ▸ hn)) (fun n hn => by
      rw [P.spanB] at hn ⊢
      exact S.EY n hn)
  obtain ⟨u, um, ud⟩ := diff
  have d' : alignedBit S.D P.q (span S.D % P.q) t u ≠
      alignedBit S.E P.q (span S.D % P.q) t u := by
    rw [S.spanD, A u um, ← P.spanB, B u um, P.spanB]
    exact ud
  obtain ⟨k, lo, hi, fit, nonzero⟩ :=
    exists_turn_difference_of_alignedBit S.hD S.hE (S.spanD.trans S.spanE.symm) q0
      (S.spanD.symm ▸ ht) ⟨u, um, d'⟩
  rw [S.spanD] at lo hi fit
  exact S.lag_on_turn_of_difference r₁q r₂0 (by omega) short oldLag ab lo hi fit before nonzero

/-! ## Choosing a same-age sort -/

/-- Simultaneous inclusion of two full lists, read on the original pair. -/
def fullListLE (A B : Diagram) (p : ℕ) (x y : Label × ℕ) : Prop :=
  ∀ t ≤ span A / p, visitBit A p t x ≤ visitBit A p t y ∧ visitBit B p t x ≤ visitBit B p t y

open Classical in
/-- A differing slot outside a capped full-family incomparability edge can be chosen at the
first differing age of the original pair. Either the predecessor or the successor bound works. -/
theorem choose_full_sort_at_first_age {A B : Diagram} {N p m : ℕ} (h : Counterexample N A B p)
    (size : m + 1 < (varyingFull A B p).card)
    (cap :
      (∀ x ∈ varyingFull A B p,
        ((varyingFull A B p).filter (fun y => fullListLE A B p x y)).card ≤ m) ∨
      (∀ x ∈ varyingFull A B p,
        ((varyingFull A B p).filter (fun y => fullListLE A B p y x)).card ≤ m)) :
    ∃ a x y z, x ∈ varyingFull A B p ∧ y ∈ varyingFull A B p ∧
      ¬fullListLE A B p x y ∧ ¬fullListLE A B p y x ∧ z ≠ x ∧ z ≠ y ∧ z ∈ slots p ∧
      (∀ k < p * a, ∀ l, bit A l k = bit B l k) ∧
      p * a + z.2 < span A ∧ visitBit A p a z ≠ visitBit B p a z := by
  classical
  have p0 := Nat.zero_lt_of_lt h.one_lt
  obtain ⟨a, early, l, r, rp, rN, dif⟩ := exists_first_differing_age
    h.left h.right h.coequal h.nonliteral p0
  let z : Label × ℕ := (l, r)
  have refl (u : Label × ℕ) : fullListLE A B p u u := fun _ _ => ⟨le_rfl, le_rfl⟩
  have trans {u v w : Label × ℕ} (uv : fullListLE A B p u v) (vw : fullListLE A B p v w) :
      fullListLE A B p u w := fun t ht =>
    ⟨(uv t ht).1.trans (vw t ht).1, (uv t ht).2.trans (vw t ht).2⟩
  rcases cap with c | c
  · obtain ⟨x, hx, y, hy, nx, ny, xy, yx⟩ :=
      exists_incomparable_avoiding (z := z) (fullListLE A B p) refl trans c size
    exact ⟨a, x, y, z, hx, hy, xy, yx, nx.symm, ny.symm, mem_slots.2 rp, early, rN, dif⟩
  · obtain ⟨x, hx, y, hy, nx, ny, yx, xy⟩ :=
      exists_incomparable_avoiding (z := z) (fun x y => fullListLE A B p y x) refl
        (fun hyx hzy => trans hzy hyx) c size
    exact ⟨a, x, y, z, hx, hy, xy, yx, nx.symm, ny.symm, mem_slots.2 rp, early, rN, dif⟩

/-- If a full and a short sort are both available, the first differing original list selects
one of the two disjoint operand pairs without moving that difference. -/
theorem choose_disjoint_sorts_at_first_age {A B : Diagram} {N p : ℕ}
    (h : Counterexample N A B p) {x y u v : Label × ℕ}
    (xf : x ∈ fullSlots (span A % p)) (yf : y ∈ fullSlots (span A % p))
    (us : u ∈ shortSlots p (span A % p)) (vs : v ∈ shortSlots p (span A % p)) :
    ∃ a z, z ∈ slots p ∧ (∀ k < p * a, ∀ l, bit A l k = bit B l k) ∧
      p * a + z.2 < span A ∧ visitBit A p a z ≠ visitBit B p a z ∧
      ((z ≠ x ∧ z ≠ y) ∨ (z ≠ u ∧ z ≠ v)) := by
  obtain ⟨a, early, l, r, rp, rN, ne⟩ := exists_first_differing_age h.left h.right h.coequal
    h.nonliteral (Nat.zero_lt_of_lt h.one_lt)
  have apart {x u : Label × ℕ} (xf : x ∈ fullSlots (span A % p))
      (us : u ∈ shortSlots p (span A % p)) : x ≠ u := by
    rintro rfl
    exact (not_lt_of_ge (mem_fullSlots.1 xf)) (mem_shortSlots.1 us).1
  exact ⟨a, (l, r), mem_slots.2 rp, early, rN, ne,
    disjoint_sorts_avoid (apart xf us) (apart xf vs) (apart yf us) (apart yf vs)⟩

/-- A differing outside slot at the first differing age gives the `survives` hypothesis of
`exists_same_age_sort_from_minimal`. The age is determined by the original words. -/
theorem survives_of_first_age {A B : Diagram} {p a : ℕ} {x y z : Label × ℕ}
    (zp : z.2 < p) (zN : p * a + z.2 < span A)
    (diff : visitBit A p a z ≠ visitBit B p a z) (zx : z ≠ x) (zy : z ≠ y)
    (before : ∀ k < p * a, ∀ l, bit A l k = bit B l k) :
    ∀ b, (∀ k < p * b, ∀ l, bit A l k = bit B l k) →
      (∃ l r, r < p ∧ p * b + r < span A ∧ bit A l (p * b + r) ≠ bit B l (p * b + r)) →
      ∃ u : Label × ℕ, u ≠ x ∧ u ≠ y ∧ u.2 < p ∧ p * b + u.2 < span A ∧
        bit A u.1 (p * b + u.2) ≠ bit B u.1 (p * b + u.2) := by
  intro b early ⟨l, r, rp, rN, hd⟩
  rcases lt_trichotomy b a with lo | rfl | hi
  · have step := Nat.mul_le_mul_left p (show b + 1 ≤ a by omega)
    rw [mul_add, mul_one] at step
    exact (hd (before _ (by omega) l)).elim
  · exact ⟨z, zx, zy, zp, zN, diff⟩
  · have step := Nat.mul_le_mul_left p (show a + 1 ≤ b by omega)
    rw [mul_add, mul_one] at step
    exact (diff (early _ (by omega) z.1)).elim

/-- The full-family charge is the number of occupied varying slots minus the final entrance
height. Constant slots have the same contribution at every visit. -/
theorem full_height_charge {A B : Diagram} {N p : ℕ} (h : IsMinimal N A B p) {t : ℕ}
    (ht : t ≤ span A / p) :
    (heightTo A (p * t + (span A % p + 1)) = heightTo A (p * t) +
      (∑ x ∈ varyingFull A B p, visitBit A p t x) - heightTo A (p * (span A / p))) ∧
    (heightTo B (p * t + (span A % p + 1)) = heightTo B (p * t) +
      (∑ x ∈ varyingFull A B p, visitBit B p t x) - heightTo B (p * (span A / p))) := by
  classical
  let M := span A / p
  let w := span A % p
  let T := fullSlots w
  let V := varyingFull A B p
  have dec : p * M + w = span A := Nat.div_add_mod _ _
  have sub : V ⊆ T := inter_subset_left
  have eq (x) (hx : x ∈ T \ V) :
      visitBit A p t x = visitBit A p M x ∧ visitBit B p t x = visitBit B p M x := by
    obtain ⟨hs, hn⟩ := mem_sdiff.1 hx
    have xw := mem_fullSlots.1 hs
    have xp := xw.trans_lt (Nat.mod_lt _ (Nat.zero_lt_of_lt h.one_lt))
    have con : SlotConstant A B p x := by
      by_contra bad
      exact hn (mem_inter.2 ⟨hs, mem_varying.2 ⟨xp, bad⟩⟩)
    obtain ⟨v, hv⟩ := con
    have hor : horizon (span A) p x.2 = M := by
      rw [horizon, ite_eq_left (show x.2 ≤ span A % p from xw)]
    rw [hor] at hv
    exact ⟨(hv t ht).1.trans (hv M le_rfl).1.symm, (hv t ht).2.trans (hv M le_rfl).2.symm⟩
  have zeros (x) (hx : x ∈ V) : visitBit A p M x = 0 ∧ visitBit B p M x = 0 := by
    obtain ⟨-, -, ha, hb⟩ := h.full_descends (mem_inter.1 hx).2
      (mem_fullSlots.1 (mem_inter.1 hx).1)
    exact ⟨ha, hb⟩
  have block (C : Diagram) (hC : IsConnectedSkew C) (sC : span C = span A)
      (same : ∀ x ∈ T \ V, visitBit C p t x = visitBit C p M x)
      (clear : ∀ x ∈ V, visitBit C p M x = 0) :
      heightTo C (p * t + (w + 1)) = heightTo C (p * t) +
        (∑ x ∈ V, visitBit C p t x) - heightTo C (p * M) := by
    have endH := heightTo_full C p w M
    rw [show p * M + (w + 1) = span C + 1 by omega, heightTo_end hC] at endH
    change 0 = heightTo C (p * M) + (∑ x ∈ T, visitBit C p M x) - _ at endH
    rw [← sum_sdiff sub, sum_eq_zero clear, add_zero] at endH
    rw [heightTo_full]
    change _ + (∑ x ∈ T, visitBit C p t x) - _ = _
    rw [← sum_sdiff sub, sum_congr rfl same]
    linarith
  exact ⟨block A h.left rfl (fun x hx => (eq x hx).1) (fun x hx => (zeros x hx).1),
    block B h.right h.toCounterexample.spans (fun x hx => (eq x hx).2) (fun x hx => (zeros x hx).2)⟩

open Classical in
/-- With an all-one full companion, the nested shortening gives the manuscript's cap on
supersets, including the slot itself. The all-one companion is present in the balanced padded
layout. The height assumptions are on the full exits at age zero. -/
theorem full_superset_cap {A B : Diagram} {N p : ℕ} (h : IsMinimal N A B p)
    {companion : Label × ℕ} (cw : companion.2 ≤ span A % p)
    (one : ∀ t ≤ span A / p, visitBit A p t companion = 1 ∧ visitBit B p t companion = 1)
    (initialA : 2 ≤ heightTo A (span A % p + 1)) (initialB : 2 ≤ heightTo B (span A % p + 1))
    {x : Label × ℕ} (hx : x ∈ varyingFull A B p) :
    (((varyingFull A B p).filter (fullListLE A B p x)).card : ℤ) ≤
      heightTo A (p * (span A / p)) := by
  classical
  let M := span A / p
  let w := span A % p
  let T := fullSlots w
  let V := varyingFull A B p
  let K := V.filter (fullListLE A B p x)
  have p0 := Nat.zero_lt_of_lt h.one_lt
  have wp := Nat.mod_lt (span A) p0
  have dec : p * M + w = span A := Nat.div_add_mod _ _
  have sub : K ⊆ V := filter_subset _ _
  have xw := mem_fullSlots.1 (mem_inter.1 hx).1
  have xd := h.full_descends (mem_inter.1 hx).2 xw
  have different : companion ≠ x := by
    intro e
    have c : SlotConstant A B p companion := ⟨1, fun t ht =>
      one t (by simpa [horizon, cw] using ht)⟩
    exact (mem_varying.1 (mem_inter.1 hx).2).2 (e ▸ c)
  have ends : heightTo A (p * M) = heightTo B (p * M) := by
    have a := heightTo_full A p w M
    have b := heightTo_full B p w M
    rw [show p * M + (w + 1) = span A + 1 by omega, heightTo_end h.left] at a
    rw [show p * M + (w + 1) = span B + 1 by have := h.toCounterexample.spans; omega,
      heightTo_end h.right] at b
    have eq : ∑ i ∈ T, bit A i.1 (p * M + i.2) = ∑ i ∈ T, bit B i.1 (p * M + i.2) := by
      refine sum_congr rfl fun i hi => ?_
      have iw := mem_fullSlots.1 hi
      have c := (h.toCounterexample.common_ends (iw.trans_lt wp)).2
      rw [horizon, ite_eq_left (show i.2 ≤ span A % p from iw)] at c
      exact c
    change 0 = heightTo A (p * M) + ∑ i ∈ T, bit A i.1 (p * M + i.2) - _ at a
    change 0 = heightTo B (p * M) + ∑ i ∈ T, bit B i.1 (p * M + i.2) - _ at b
    linarith
  by_contra! large
  change heightTo A (p * M) < (K.card : ℤ) at large
  have room (C : Diagram) (hC : IsConnectedSkew C) (spanC : span C = span A)
      (init : 2 ≤ heightTo C (w + 1)) (endC : heightTo C (p * M) < (K.card : ℤ))
      (charge : ∀ t ≤ M, heightTo C (p * t + (w + 1)) = heightTo C (p * t) +
        (∑ u ∈ V, visitBit C p t u) - heightTo C (p * M))
      (occupy : ∀ u ∈ K, ∀ t ≤ M, visitBit C p t x ≤ visitBit C p t u) :
      ∀ t < M, visitBit C p t x < heightTo C (p * t + (w + 1)) := by
    intro t ht
    have tfit := Nat.mul_le_mul_left p (show t + 1 ≤ M by omega)
    rw [mul_add, mul_one] at tfit
    have heights := heightTo_pos hC (n := p * t + (w + 1)) (by omega) (by rw [spanC]; omega)
    have bin (u : Label × ℕ) (hu : u ∈ V) : visitBit C p t u = 0 ∨ visitBit C p t u = 1 := by
      have le := mem_fullSlots.1 (mem_inter.1 hu).1
      exact Grids.bit_binary hC u.1 (by rw [spanC]; omega)
    rcases bin x hx with z | o
    · rwa [z]
    by_cases zero : t = 0
    · rw [o, zero, mul_zero, zero_add]
      omega
    have ci : (K.card : ℤ) = ∑ u ∈ K, visitBit C p t u := by
      rw [sum_congr rfl (g := fun _ => (1 : ℤ)) (fun u hu => ?_)]
      · simp
      · have le := occupy u hu t ht.le
        rw [o] at le
        exact (bin u (sub hu)).resolve_left (by omega)
    have cv : (∑ u ∈ K, visitBit C p t u) ≤ ∑ u ∈ V, visitBit C p t u :=
      sum_le_sum_of_subset_of_nonneg sub (fun u hu _ => by rcases bin u hu with e | e <;> simp [e])
    have enter := heightTo_pos hC (n := p * t) (Nat.mul_pos p0 (Nat.pos_of_ne_zero zero))
      (by rw [spanC]; omega)
    have ch := charge t ht.le
    rw [o]
    linarith
  have roomA := room A h.left rfl initialA large (fun j hj => (full_height_charge h hj).1)
    (fun u hu j hj => ((mem_filter.1 hu).2 j hj).1)
  have roomB := room B h.right h.toCounterexample.spans initialB (ends ▸ large)
    (fun j hj => (full_height_charge h hj).2) (fun u hu j hj => ((mem_filter.1 hu).2 j hj).2)
  have xvar := (mem_varying.1 (mem_inter.1 hx).2).2
  refine h.no_shortening different cw xw 1 ?_ ?_ ?_ ?_ ?_ ?_ (.inr xvar)
  · simpa [visitBit] using (one 0 (Nat.zero_le _)).1
  · simpa [visitBit] using (one 0 (Nat.zero_le _)).2
  · simpa using xd.2.2.1
  · simpa using xd.2.2.2
  · rintro _ C (rfl | rfl)
    · exact ⟨xd.1, fun t ht _ => (one t ht).1⟩
    · exact ⟨xd.2.1, fun t ht _ => (one t ht).2⟩
  · intro _ C hC
    rcases hC with ha | hb
    · subst C
      refine ⟨fun t t0 ht => ?_, roomA⟩
      rw [show bit A companion.1 (p * t + companion.2) = 1 from (one t ht).1]
      have le : p * t ≤ p * M := Nat.mul_le_mul_left p ht
      have := heightTo_pos h.left (n := p * t) (Nat.mul_pos p0 t0) (by omega)
      omega
    · subst C
      refine ⟨fun t t0 ht => ?_, roomB⟩
      rw [show bit B companion.1 (p * t + companion.2) = 1 from (one t ht).2]
      have le : p * t ≤ p * M := Nat.mul_le_mul_left p ht
      have := heightTo_pos h.right (n := p * t) (Nat.mul_pos p0 t0)
        (by rw [h.toCounterexample.spans]; omega)
      omega

/-- With two varying full lists and a nonempty short chain, there is a safe short operand
either in the original reading or after turning. In the latter case it comes from the
greatest original short list. -/
theorem choose_safe_short_orientation {A B : Diagram} {N p : ℕ} (h : IsMinimal N A B p)
    (two : (varyingFull A B p).card = 2) (nonempty : (varyingShort A B p).Nonempty)
    (chain : ∀ x ∈ varyingShort A B p, ∀ y ∈ varyingShort A B p,
      (∀ t < span A / p,
        visitBit A p t x ≤ visitBit A p t y ∧ visitBit B p t x ≤ visitBit B p t y) ∨
      (∀ t < span A / p,
        visitBit A p t y ≤ visitBit A p t x ∧ visitBit B p t y ≤ visitBit B p t x)) :
    (∃ z ∈ varyingShort A B p,
      (∀ t < span A / p, visitBit A p t z = 1 → 1 < heightTo A (p * (t + 1))) ∧
      ∀ t < span A / p, visitBit B p t z = 1 → 1 < heightTo B (p * (t + 1))) ∨
    (shortThreshold A B p = ((varyingShort A B p).card : ℤ) ∧
      ∃ z ∈ varyingShort A B p, let z' := (z.1.swap, span A % p + p - z.2)
        (∀ t < span A / p, visitBit (rotate A) p t z' = 1 →
          1 < heightTo (rotate A) (p * (t + 1))) ∧
        ∀ t < span A / p, visitBit (rotate B) p t z' = 1 →
          1 < heightTo (rotate B) (p * (t + 1))) := by
  classical
  let S := varyingShort A B p
  by_cases lt : shortThreshold A B p < (S.card : ℤ)
  · obtain ⟨z, hz, small⟩ := exists_smallest_short nonempty chain
    exact .inl ⟨z, hz, smallest_short_safe h.toCounterexample small lt⟩
  have pos : 0 < shortThreshold A B p := by
    have hpos : 0 < S.card := card_pos.2 nonempty
    omega
  let reverse (x y : Label × ℕ) : Prop := ∀ t < span A / p,
    visitBit A p t y ≤ visitBit A p t x ∧ visitBit B p t y ≤ visitBit B p t x
  obtain ⟨z, hz, large⟩ := exists_least_of_total reverse (fun _ _ _ => ⟨le_rfl, le_rfl⟩)
    (fun a b t ht => ⟨(b t ht).1.trans (a t ht).1, (b t ht).2.trans (a t ht).2⟩)
    S nonempty (fun x hx y hy => (chain x hx y hy).symm)
  exact .inr ⟨le_antisymm (short_threshold_bounds h two).2 (le_of_not_gt lt), z, hz,
    greatest_short_safe_after_turn h.toCounterexample (mem_inter.1 hz).1 large pos⟩

/-! ## Reading the selected row in the padded diagrams -/

/-- The first-label residue assigned by padding to an original varying slot. -/
noncomputable def SortPadding.placedSlot {N p : ℕ} {A B : Diagram}
    {LF LS : List (Option (Label × ℕ))} (P : SortPadding N p A B LF LS) (x : Label × ℕ) :
    Label × ℕ :=
  if x.2 ≤ span A % p then (.Y, 2 * p + 1 + LF.idxOf (some x))
  else (.Y, P.F + (2 * p + 1 + LS.idxOf (some x)))

private theorem get_idx {α : Type*} [BEq α] [LawfulBEq α] (L : List α) {x : α} (h : x ∈ L) :
    L[L.idxOf x]? = some x := by
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.2 h), List.getElem_idxOf]

/-- A placed slot is interior and carries the original aligned row value in both words. -/
theorem SortPadding.placedSlot_data {N p : ℕ} {A B : Diagram}
    {LF LS : List (Option (Label × ℕ))} (P : SortPadding N p A B LF LS)
    (memF : ∀ x, some x ∈ LF ↔ x ∈ varying A B p ∧ x.2 ≤ span A % p)
    (memS : ∀ x, some x ∈ LS ↔ x ∈ varying A B p ∧ span A % p < x.2)
    {x : Label × ℕ} (hx : x ∈ varying A B p) :
    P.placedSlot x ∈ slots P.q ∧
      (if x.2 ≤ span A % p then (P.placedSlot x).2 < P.F - 1 else P.F ≤ (P.placedSlot x).2) ∧
      ∀ t ≤ span A / p,
        alignedBit P.A P.q (span P.A % P.q) t (P.placedSlot x) = alignedBit A p (span A % p) t x ∧
        alignedBit P.B P.q (span P.A % P.q) t (P.placedSlot x) =
          alignedBit B p (span A % p) t x := by
  classical
  have room := P.shortRoom
  have wq : P.F - 1 < P.q := by omega
  have width : span P.A % P.q = P.F - 1 := by
    rw [P.spanA, mul_comm P.q, Nat.mul_add_mod', Nat.mod_eq_of_lt wq]
  by_cases full : x.2 ≤ span A % p
  · have m := (memF x).2 ⟨hx, full⟩
    obtain ⟨-, qlt, Flt, carry⟩ := P.item false (by simpa using get_idx LF m)
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at qlt Flt carry
    let r := 2 * p + 1 + LF.idxOf (some x)
    have place : P.placedSlot x = (.Y, r) := by
      simp only [SortPadding.placedSlot, full, ite_true, r]
    rw [place, width]
    refine ⟨mem_slots.2 qlt, ite_eq_left full ▸ Flt, fun t ht => ?_⟩
    have le := Nat.mul_le_mul_left P.q ht
    have bit := carry t (by rw [P.spanA]; omega)
    have fr : r ≤ P.F - 1 := Flt.le
    simpa only [alignedBit, full, ite_true, fr, visitBit] using bit
  · have m := (memS x).2 ⟨hx, lt_of_not_ge full⟩
    obtain ⟨-, qlt, Flt, carry⟩ := P.item true (by simpa using get_idx LS m)
    let r := P.F + (2 * p + 1 + LS.idxOf (some x))
    have rF : P.F ≤ r := Nat.le_add_right _ _
    simp only [↓reduceIte] at qlt carry
    have rq : r < P.q := qlt
    have nr : ¬r ≤ P.F - 1 := by
      have := P.fullRoom
      omega
    have place : P.placedSlot x = (.Y, r) :=
      by simp only [SortPadding.placedSlot, full, ite_false, r]
    rw [place, width]
    refine ⟨mem_slots.2 rq, ite_eq_right full ▸ rF, fun t ht => ?_⟩
    by_cases z : t = 0
    · simp only [alignedBit, z, nr, full, ite_false, ite_true, and_self]
    have le := Nat.mul_le_mul_left P.q (show (t - 1) + 1 ≤ span A / p by omega)
    rw [mul_add, mul_one] at le
    have fit : P.q * (t - 1) + r ≤ span P.A := by rw [P.spanA]; omega
    have bit := carry (t - 1) fit
    simpa only [alignedBit, z, nr, full, ite_false, visitBit] using bit

/-- Different varying slots have different padded positions. -/
theorem SortPadding.placedSlot_injOn {N p : ℕ} {A B : Diagram}
    {LF LS : List (Option (Label × ℕ))} (P : SortPadding N p A B LF LS)
    (memF : ∀ x, some x ∈ LF ↔ x ∈ varying A B p ∧ x.2 ≤ span A % p)
    (memS : ∀ x, some x ∈ LS ↔ x ∈ varying A B p ∧ span A % p < x.2) :
    Set.InjOn P.placedSlot ↑(varying A B p) := by
  classical
  intro x hx y hy e
  have ef := congrArg Prod.snd e
  have fx := (P.placedSlot_data memF memS (show x ∈ varying A B p from hx)).2.1
  have fy := (P.placedSlot_data memF memS (show y ∈ varying A B p from hy)).2.1
  by_cases xF : x.2 ≤ span A % p <;> by_cases yF : y.2 ≤ span A % p
  · have ix : LF.idxOf (some x) = LF.idxOf (some y) := by
      simp only [SortPadding.placedSlot, xF, yF, ↓reduceIte] at ef
      omega
    have eq := (get_idx LF ((memF x).2 ⟨hx, xF⟩)).symm
    rw [ix, get_idx LF ((memF y).2 ⟨hy, yF⟩)] at eq
    exact Option.some.inj (Option.some.inj eq)
  · rw [ite_eq_left xF] at fx
    rw [ite_eq_right yF] at fy
    omega
  · rw [ite_eq_right xF] at fx
    rw [ite_eq_left yF] at fy
    omega
  · have ix : LS.idxOf (some x) = LS.idxOf (some y) := by
      simp only [SortPadding.placedSlot, xF, yF, ↓reduceIte] at ef
      omega
    have eq := (get_idx LS ((memS x).2 ⟨hx, lt_of_not_ge xF⟩)).symm
    rw [ix, get_idx LS ((memS y).2 ⟨hy, lt_of_not_ge yF⟩)] at eq
    exact Option.some.inj (Option.some.inj eq)

/-- Transport the selected nonzero min/max comparison from the original aligned row to the
actual padded one. A differing sorted entry is either an operand or an originally varying slot,
so no unlisted slot is needed for this comparison. -/
theorem SortPadding.sorted_aligned_difference {N p : ℕ} {A B : Diagram}
    {LF LS : List (Option (Label × ℕ))} (P : SortPadding N p A B LF LS)
    (memF : ∀ x, some x ∈ LF ↔ x ∈ varying A B p ∧ x.2 ≤ span A % p)
    (memS : ∀ x, some x ∈ LS ↔ x ∈ varying A B p ∧ span A % p < x.2)
    {z r : Label × ℕ} (hz : z ∈ varying A B p) (hr : r ∈ varying A B p)
    {t : ℕ} (tM : t ≤ span A / p)
    (diff : ∃ u ∈ slots p, sortAlignedRow z r (alignedBit A p (span A % p) t) u ≠
      sortAlignedRow z r (alignedBit B p (span A % p) t) u) :
    ∃ u ∈ slots P.q,
      sortAlignedRow (P.placedSlot z) (P.placedSlot r) (alignedBit P.A P.q (span P.A % P.q) t) u ≠
        sortAlignedRow (P.placedSlot z) (P.placedSlot r)
          (alignedBit P.B P.q (span P.A % P.q) t) u := by
  classical
  obtain ⟨u, us, ud⟩ := diff
  have uv : u ∈ varying A B p := by
    by_cases uz : u = z
    · exact uz.symm ▸ hz
    by_cases ur : u = r
    · exact ur.symm ▸ hr
    refine mem_varying.2 ⟨mem_slots.1 us, ?_⟩
    intro const
    apply ud
    rw [sortAlignedRow, sortAlignedRow, ite_eq_right uz, ite_eq_right uz,
      ite_eq_right ur, ite_eq_right ur]
    obtain ⟨c, hc⟩ := const
    by_cases f : u.2 ≤ span A % p
    · have hit := hc t (by simpa [horizon, f] using tM)
      simpa [alignedBit, f, visitBit] using hit.1.trans hit.2.symm
    by_cases z0 : t = 0
    · simp [alignedBit, f, z0]
    · have hit := hc (t - 1) (by rw [horizon, ite_eq_right f]; omega)
      simpa [alignedBit, f, z0, visitBit] using hit.1.trans hit.2.symm
  obtain ⟨hs, _, ud'⟩ := P.placedSlot_data memF memS uv
  have zd := (P.placedSlot_data memF memS hz).2.2 t tM
  have rd := (P.placedSlot_data memF memS hr).2.2 t tM
  have ud' := ud' t tM
  have iz : (P.placedSlot u = P.placedSlot z) ↔ u = z :=
    ⟨P.placedSlot_injOn memF memS uv hz, congrArg P.placedSlot⟩
  have ir : (P.placedSlot u = P.placedSlot r) ↔ u = r :=
    ⟨P.placedSlot_injOn memF memS uv hr, congrArg P.placedSlot⟩
  refine ⟨P.placedSlot u, hs, ?_⟩
  by_cases ez : u = z
  · simpa only [sortAlignedRow, ite_eq_left ez, ite_eq_left (iz.mpr ez), zd.1, zd.2, rd.1, rd.2]
      using ud
  by_cases er : u = r
  · simpa only [sortAlignedRow, ite_eq_right ez, ite_eq_right (fun h => ez (iz.mp h)),
      ite_eq_left er, ite_eq_left (ir.mpr er), zd.1, zd.2, rd.1, rd.2] using ud
  · simpa only [sortAlignedRow, ite_eq_right ez, ite_eq_right (fun h => ez (iz.mp h)),
      ite_eq_right er, ite_eq_right (fun h => er (ir.mp h)), ud'.1, ud'.2] using ud

/-- Starting with the original short minimum and the two full candidates, choose a full
operand, put the actual lists into the padding, and form the connected directed sort. The
outside full slot changes somewhere and the lag is retained on the genuine turns. No claim
about the primitive chart of the sorted pair is needed. -/
theorem exists_directed_sort_from_original_choice {A B : Diagram} {N p : ℕ}
    (h : Counterexample N A B p)
    (LF LS : List (Option (Label × ℕ))) (ndF : LF.reduceOption.Nodup) (ndS : LS.reduceOption.Nodup)
    (memF : ∀ x, some x ∈ LF ↔ x ∈ varying A B p ∧ x.2 ≤ span A % p)
    (memS : ∀ x, some x ∈ LS ↔ x ∈ varying A B p ∧ span A % p < x.2)
    {x y z : Label × ℕ} (xy : x ≠ y)
    (hx : x ∈ varyingFull A B p) (hy : y ∈ varyingFull A B p) (hz : z ∈ varyingShort A B p)
    (changed : (∃ t ≤ span A / p, visitBit A p t x ≠ visitBit B p t x) ∨
      ∃ t ≤ span A / p, visitBit A p t y ≠ visitBit B p t y)
    (small : ∀ u ∈ varyingShort A B p, ∀ t < span A / p,
      visitBit A p t z ≤ visitBit A p t u ∧ visitBit B p t z ≤ visitBit B p t u)
    (threshold : shortThreshold A B p < ((varyingShort A B p).card : ℤ)) :
    ∃ (P : SortPadding N p A B LF LS) (a : ℕ) (r o : Label × ℕ)
        (S : DirectedSorted P (P.placedSlot z).2 (P.placedSlot r).2),
      ((r = x ∧ o = y) ∨ (r = y ∧ o = x)) ∧
      (∃ s ≤ span A / p, visitBit A p s o ≠ visitBit B p s o) ∧
      IsLag h.left h.right (p * a) ∧
      IsLag (isConnectedSkew_rotate S.hD) (isConnectedSkew_rotate S.hE) (P.q * a) := by
  classical
  let w := span A % p
  let M := span A / p
  have p0 := Nat.zero_lt_of_lt h.one_lt
  obtain ⟨xF, xV⟩ := mem_inter.1 hx
  obtain ⟨yF, yV⟩ := mem_inter.1 hy
  obtain ⟨zS, zV⟩ := mem_inter.1 hz
  obtain ⟨t, tM, r, o, pick, changes, diff, before, safeA, safeB⟩ :=
    directed_choice_at_last_row h xy xF yF zS changed small threshold
  have rFull : r ∈ varyingFull A B p := by
    rcases pick with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hx
    · exact hy
  obtain ⟨rF, rV⟩ := mem_inter.1 rFull
  have rw : r.2 ≤ w := mem_fullSlots.1 rF
  have zw : w < z.2 := (mem_shortSlots.1 zS).1
  obtain ⟨P, a, oldLag, padLag⟩ := exists_sortPadding h LF LS ndF ndS memF memS
  have q0 := Nat.zero_lt_of_lt P.counterexample.one_lt
  have Fq : P.F - 1 < P.q := by have := P.shortRoom; omega
  have div : span P.A / P.q = M := by
    rw [P.spanA, Nat.mul_add_div q0, Nat.div_eq_of_lt Fq, add_zero]
  have mZ := (memS z).2 ⟨zV, zw⟩
  have mR := (memF r).2 ⟨rV, rw⟩
  obtain ⟨S⟩ : Nonempty (DirectedSorted P (P.placedSlot z).2 (P.placedSlot r).2) := by
    simpa only [SortPadding.placedSlot, show ¬z.2 ≤ span A % p from not_le_of_gt zw,
      show r.2 ≤ span A % p from rw, ite_false, ite_true] using
      (P.exists_directed_sort p0 (get_idx LS mZ) (get_idx LF mR) safeA safeB)
  have oldRowDiff : ∃ u ∈ slots p, alignedBit A p w t u ≠ alignedBit B p w t u := by
    by_contra! halls
    obtain ⟨u, hu, nonzero⟩ := diff
    have zs : z ∈ slots p := mem_slots.2 (mem_varying.1 zV).1
    have rs : r ∈ slots p := mem_slots.2 (mem_varying.1 rV).1
    exact nonzero (by
      dsimp only [w] at halls
      rw [sortAlignedRow, sortAlignedRow, halls z zs, halls r rs, halls u hu])
  have b0 : a ≤ M - t := by
    by_contra! bad
    obtain ⟨k, _, kb, kN, l, dk⟩ :=
      exists_turn_difference_of_alignedBit h.left h.right h.spans.symm p0 tM oldRowDiff
    have step := Nat.mul_le_mul_left p (show M - t + 1 ≤ a by omega)
    have turnLag := oldLag.rotate h.left h.right h.coequal
    have eq := word_eq_of_lt_lag (isConnectedSkew_rotate h.left) (isConnectedSkew_rotate h.right)
      (by rw [span_rotate, span_rotate, h.spans]) turnLag (kb.trans_le step)
    apply dk
    cases l
    · change 1 - wordX (rotate A) k = 1 - wordX (rotate B) k
      rw [eq.1]
    · exact eq.2.symm
  have zplace : (.Y, (P.placedSlot z).2) = P.placedSlot z := by
    simp only [SortPadding.placedSlot, show ¬z.2 ≤ span A % p from not_le_of_gt zw, ite_false]
  have rplace : (.Y, (P.placedSlot r).2) = P.placedSlot r := by
    simp only [SortPadding.placedSlot, show r.2 ≤ span A % p from rw, ite_true]
  have zData := (P.placedSlot_data memF memS zV).2.1
  have rData := (P.placedSlot_data memF memS rV).2.1
  rw [ite_eq_right (show ¬z.2 ≤ span A % p from not_le_of_gt zw)] at zData
  rw [ite_eq_left (show r.2 ≤ span A % p from rw)] at rData
  have r₁q := mem_slots.1 (P.placedSlot_data memF memS zV).1
  have r₂0 : 0 < (P.placedSlot r).2 := by
    simp only [SortPadding.placedSlot, show r.2 ≤ span A % p from rw, ite_true]
    omega
  have carry := P.sorted_aligned_difference memF memS zV rV tM diff
  refine ⟨P, a, r, o, S, pick, changes, oldLag, ?_⟩
  refine S.lag_on_turn_of_aligned_row (a := a) (t := t) r₁q r₂0 zData rData (by rwa [div]) padLag
    (by rwa [div]) (fun n hn => ?_) ?_
  · rw [div] at hn
    exact P.agree_turn_before_age h.left h.right h.spans.symm p0
      (Nat.sub_le M t) (fun x hx => ((memF x).1 hx).2)
      (fun x hx => ⟨((memS x).1 hx).2, (mem_varying.1 ((memS x).1 hx).1).1⟩) before n hn
  · rwa [zplace, rplace]

/-- The safe smallest short list has a zero last visit when there are exactly two full descenders:
an occupied last visit would force the final full entrance height above one. -/
theorem smallest_short_last_zero {A B : Diagram} {N p : ℕ} (h : IsMinimal N A B p)
    (two : (varyingFull A B p).card = 2) {z : Label × ℕ}
    (hz : z ∈ varyingShort A B p)
    (small : ∀ u ∈ varyingShort A B p, ∀ t < span A / p,
      visitBit A p t z ≤ visitBit A p t u ∧ visitBit B p t z ≤ visitBit B p t u)
    (threshold : shortThreshold A B p < ((varyingShort A B p).card : ℤ)) :
    visitBit A p (span A / p - 1) z = 0 ∧ visitBit B p (span A / p - 1) z = 0 := by
  let M := span A / p
  have M0 : 0 < M := h.toCounterexample.blocks_pos
  have p0 := Nat.zero_lt_of_lt h.one_lt
  have zp := (mem_shortSlots.1 (mem_inter.1 hz).1).2
  have lt : M - 1 < M := by omega
  have fit : p * (M - 1) + z.2 ≤ span A := by
    have dec : p * M + span A % p = span A := Nat.div_add_mod _ _
    have e : p * ((M - 1) + 1) = p * M := congrArg (p * ·) (Nat.sub_add_cancel (by omega : 1 ≤ M))
    rw [mul_add, mul_one] at e
    omega
  obtain ⟨⟨-, endA⟩, -, endB⟩ := full_boundary_heights_of_two h two
  obtain ⟨sa, sb⟩ := smallest_short_safe h.toCounterexample small threshold
  have next : M - 1 + 1 = M := by omega
  refine ⟨(Grids.bit_binary h.left z.1 fit).resolve_right (fun eq => ?_),
    (Grids.bit_binary h.right z.1
      (h.toCounterexample.spans.symm ▸ fit)).resolve_right (fun eq => ?_)⟩
  · have h' := sa (M - 1) lt eq
    rw [next, endA] at h'
    omega
  · have h' := sb (M - 1) lt eq
    rw [next, endB] at h'
    omega

/-- The crossing in `eq:true-bridge` gives a genuine move for either full operand.
The existence of the crossing is the separate delay/minimality argument. -/
theorem true_bridge_gives_both_moves {C : Diagram} {p i : ℕ} {x y z : Label × ℕ}
    (shortOne : visitBit C p i z = 1)
    (xZero : visitBit C p (i + 1) x = 0) (yZero : visitBit C p (i + 1) y = 0) :
    min (visitBit C p i z) (visitBit C p (i + 1) x) = 0 ∧
    max (visitBit C p i z) (visitBit C p (i + 1) x) = 1 ∧
    min (visitBit C p i z) (visitBit C p (i + 1) y) = 0 ∧
    max (visitBit C p i z) (visitBit C p (i + 1) y) = 1 := by
  rw [shortOne, xZero, yZero]
  decide

/-- With initial full exit at least two, the nested shortening and a constant-one companion
give incomparable full operands avoiding the original first-age difference. -/
theorem choose_full_sort_of_large_exit {A B : Diagram} {N p : ℕ} (h : IsMinimal N A B p)
    {companion : Label × ℕ} (cw : companion.2 ≤ span A % p)
    (one : ∀ t ≤ span A / p, visitBit A p t companion = 1 ∧ visitBit B p t companion = 1)
    (initial : 2 ≤ heightTo A (span A % p + 1)) :
    ∃ a x y z, x ∈ varyingFull A B p ∧ y ∈ varyingFull A B p ∧
      ¬fullListLE A B p x y ∧ ¬fullListLE A B p y x ∧ z ≠ x ∧ z ≠ y ∧ z ∈ slots p ∧
      (∀ k < p * a, ∀ l, bit A l k = bit B l k) ∧
      p * a + z.2 < span A ∧ visitBit A p a z ≠ visitBit B p a z := by
  classical
  let w := span A % p
  let M := span A / p
  have p0 := Nat.zero_lt_of_lt h.one_lt
  have wp := Nat.mod_lt (span A) p0
  have exit (C : Diagram) : heightTo C (w + 1) =
      ∑ x ∈ fullSlots w, bit C x.1 x.2 - (w + 1 : ℕ) := by
    have e := heightTo_full C p w 0
    simpa [heightTo] using e
  have initB : 2 ≤ heightTo B (span A % p + 1) := by
    have eq : ∑ x ∈ fullSlots w, bit A x.1 x.2 = ∑ x ∈ fullSlots w, bit B x.1 x.2 := by
      refine sum_congr rfl fun x hx => ?_
      exact (h.toCounterexample.common_ends ((mem_fullSlots.1 hx).trans_lt wp)).1
    rw [show span A % p = w from rfl, exit B, ← eq, ← exit A]
    exact initial
  let m := (heightTo A (p * M)).toNat
  have dec : p * M + w = span A := Nat.div_add_mod _ _
  have pos : 0 < heightTo A (p * M) := heightTo_pos h.left
    (Nat.mul_pos p0 h.toCounterexample.blocks_pos) (by omega)
  have cast_m : (m : ℤ) = heightTo A (p * M) := Int.toNat_of_nonneg pos.le
  have size : m + 1 < (varyingFull A B p).card := by
    have full := (full_count_eq_boundaries h).1
    change ((varyingFull A B p).card : ℤ) = heightTo A (span A % p + 1) + heightTo A (p * M) at full
    omega
  refine choose_full_sort_at_first_age h.toCounterexample size (.inl fun x hx => ?_)
  have cap := full_superset_cap h cw one initial initB hx
  have eq : (m : ℤ) = heightTo A (p * M) := cast_m
  rw [← eq] at cap
  exact_mod_cast cap

end SkewExistenceAyb.PhaseCoords.SortForm
