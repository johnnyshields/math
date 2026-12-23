/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The capacity of a square weak board (`a22packed:capacity`, parts 1 and 3)

A square weak board has a row list `R` and a column list `C`, with `|R| = |C| = u` its rank, both
inside the fixed interval of coordinates `1, …, d`.  Weakness is the prefix condition: at every
position the rows at or below it do not outnumber the columns at or below it.  The weight is
`a(B) = ∑ R - ∑ C`.

* the rank lies in `[0, d]`; rank zero forces the empty board and rank `d` forces both lists to be
  the whole interval;
* `0 ≤ a(B) ≤ u (d - u)`, with equality on the right exactly when the rows are the last `u`
  coordinates and the columns the first `u`.

Part (2) of the lemma concerns strict components and needs the component structure of a board; it
is not formalized here.
-/

namespace SkewRestorationBash

open Finset

/-- A finite set of positive integers has the sum at least that of an initial segment of the same
size, with equality exactly for the initial segment. -/
theorem sum_ge_of_pos (S : Finset ℕ) (hS : ∀ x ∈ S, 1 ≤ x) :
    S.card * (S.card + 1) ≤ 2 * ∑ x ∈ S, x ∧
      (2 * ∑ x ∈ S, x = S.card * (S.card + 1) → S = Icc 1 S.card) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert m T hlt ih =>
    have hmT : m ∉ T := fun h => lt_irrefl _ (hlt m h)
    have hT : ∀ x ∈ T, 1 ≤ x := fun x hx => hS x (mem_insert_of_mem hx)
    have hm1 : 1 ≤ m := hS m (mem_insert_self _ _)
    obtain ⟨ih1, ih2⟩ := ih hT
    have hsub : T ⊆ Icc 1 (m - 1) := fun x hx => by
      have := hlt x hx; have := hT x hx; simp only [mem_Icc]; omega
    have hcard : T.card + 1 ≤ m := by
      have := card_le_card hsub
      simp only [Nat.card_Icc] at this
      omega
    rw [card_insert_of_notMem hmT, sum_insert hmT]
    refine ⟨by nlinarith, fun heq => ?_⟩
    have h1 : 2 * ∑ x ∈ T, x = T.card * (T.card + 1) := by nlinarith
    have h2 : m = T.card + 1 := by nlinarith
    have hT' := ih2 h1
    ext x
    have hx := Finset.ext_iff.mp hT' x
    simp only [mem_insert, mem_Icc] at hx ⊢
    constructor
    · rintro (h | h)
      · omega
      · have := hx.mp h
        omega
    · intro h
      by_cases hxm : x = m
      · exact Or.inl hxm
      · exact Or.inr (hx.mpr (by omega))

theorem sum_Icc_one (u : ℕ) : 2 * ∑ x ∈ Icc 1 u, x = u * (u + 1) := by
  induction u with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), mul_add, ih]
    ring

/-- The reflection `x ↦ d + 1 - x` of a row list in `1, …, d`: its sum and that of the list add up
to `|R| (d + 1)`. -/
theorem rows_image_sum {d : ℕ} {R : Finset ℕ} (hR : R ⊆ Icc 1 d) :
    ∑ x ∈ R.image (fun r => d + 1 - r), x + ∑ x ∈ R, x = R.card * (d + 1) := by
  have hinj : Set.InjOn (fun r => d + 1 - r) (R : Set ℕ) := by
    intro a ha b hb h
    have := (mem_Icc.mp (hR ha)).2
    have := (mem_Icc.mp (hR hb)).2
    simp only at h
    omega
  rw [sum_image hinj, ← sum_add_distrib]
  rw [sum_congr rfl (g := fun _ => d + 1)]
  · simp
  · intro r hr
    have := (mem_Icc.mp (hR hr)).2
    omega

/-- The row list of a board in `1, …, d` has the largest possible sum exactly when it is the last
`u` coordinates. -/
theorem sum_rows_le {d : ℕ} {R : Finset ℕ} (hR : R ⊆ Icc 1 d) :
    2 * ∑ x ∈ R, x + R.card * (R.card + 1) ≤ 2 * R.card * (d + 1) ∧
      (2 * ∑ x ∈ R, x + R.card * (R.card + 1) = 2 * R.card * (d + 1) →
        R = Icc (d + 1 - R.card) d) := by
  classical
  set S := R.image (fun r => d + 1 - r) with hSdef
  have hinj : Set.InjOn (fun r => d + 1 - r) (R : Set ℕ) := by
    intro a ha b hb h
    have := (mem_Icc.mp (hR ha)).2
    have := (mem_Icc.mp (hR hb)).2
    simp only at h
    omega
  have hcard : S.card = R.card := card_image_of_injOn hinj
  have hpos : ∀ x ∈ S, 1 ≤ x := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
    have := (mem_Icc.mp (hR hr)).2
    omega
  have hsum : ∑ x ∈ S, x + ∑ x ∈ R, x = R.card * (d + 1) := by
    rw [hSdef, sum_image hinj, ← sum_add_distrib]
    rw [sum_congr rfl (g := fun _ => d + 1)]
    · simp
    · intro r hr
      have := (mem_Icc.mp (hR hr)).2
      omega
  obtain ⟨h1, h2⟩ := sum_ge_of_pos S hpos
  rw [hcard] at h1 h2
  refine ⟨by nlinarith, fun heq => ?_⟩
  have hS : 2 * ∑ x ∈ S, x = R.card * (R.card + 1) := by nlinarith
  have hSeq := h2 hS
  ext r
  simp only [mem_Icc]
  have hu : R.card ≤ d := by simpa using card_le_card hR
  constructor
  · intro hr
    have hrd := (mem_Icc.mp (hR hr)).2
    have hmem : d + 1 - r ∈ S := mem_image.mpr ⟨r, hr, rfl⟩
    rw [hSeq, mem_Icc] at hmem
    omega
  · rintro ⟨h3, h4⟩
    have hmem : d + 1 - r ∈ Icc 1 R.card := by simp only [mem_Icc]; omega
    rw [← hSeq] at hmem
    obtain ⟨r', hr', hr'e⟩ := mem_image.mp hmem
    have := (mem_Icc.mp (hR hr')).2
    have : r' = r := by omega
    rwa [← this]

/-- The column list has the least possible sum exactly when it is the first `u` coordinates. -/
theorem sum_cols_ge {d : ℕ} {C : Finset ℕ} (hC : C ⊆ Icc 1 d) :
    C.card * (C.card + 1) ≤ 2 * ∑ x ∈ C, x ∧
      (2 * ∑ x ∈ C, x = C.card * (C.card + 1) → C = Icc 1 C.card) :=
  sum_ge_of_pos C (fun _ hx => (mem_Icc.mp (hC hx)).1)

/-- **Rank (`a22packed:capacity`, part 1).**  The rank lies in `[0, d]`; rank zero is the empty
board and rank `d` forces both lists to be the whole interval. -/
theorem board_rank {d : ℕ} {R C : Finset ℕ} (hR : R ⊆ Icc 1 d) (hC : C ⊆ Icc 1 d)
    (hcard : R.card = C.card) :
    R.card ≤ d ∧ (R.card = 0 → R = ∅ ∧ C = ∅) ∧ (R.card = d → R = Icc 1 d ∧ C = Icc 1 d) := by
  have hRd : R.card ≤ d := by simpa using card_le_card hR
  refine ⟨hRd, fun h => ⟨card_eq_zero.mp h, card_eq_zero.mp (hcard ▸ h)⟩, fun h => ?_⟩
  exact ⟨eq_of_subset_of_card_le hR (by simp [h]),
    eq_of_subset_of_card_le hC (by simp [← hcard, h])⟩

/-- **The weight is at most `u (d - u)` (`a22packed:capacity`, part 3, upper bound).** -/
theorem board_weight_le {d : ℕ} {R C : Finset ℕ} (hR : R ⊆ Icc 1 d) (hC : C ⊆ Icc 1 d)
    (hcard : R.card = C.card) :
    (∑ x ∈ R, (x : ℤ)) - ∑ x ∈ C, (x : ℤ) ≤ (R.card : ℤ) * ((d : ℤ) - R.card) := by
  obtain ⟨h1, -⟩ := sum_rows_le hR
  obtain ⟨h2, -⟩ := sum_cols_ge hC
  rw [← hcard] at h2
  have h1' : 2 * (∑ x ∈ R, (x : ℤ)) + (R.card : ℤ) * (R.card + 1) ≤ 2 * R.card * (d + 1) := by
    zify at h1; exact h1
  have h2' : (R.card : ℤ) * (R.card + 1) ≤ 2 * ∑ x ∈ C, (x : ℤ) := by
    zify at h2; exact h2
  nlinarith

/-- **Equality in the weight bound.**  The weight is `u (d - u)` exactly when the rows are the last
`u` coordinates and the columns the first `u`. -/
theorem board_weight_eq_iff {d : ℕ} {R C : Finset ℕ} (hR : R ⊆ Icc 1 d) (hC : C ⊆ Icc 1 d)
    (hcard : R.card = C.card) :
    (∑ x ∈ R, (x : ℤ)) - ∑ x ∈ C, (x : ℤ) = (R.card : ℤ) * ((d : ℤ) - R.card) ↔
      R = Icc (d + 1 - R.card) d ∧ C = Icc 1 R.card := by
  obtain ⟨h1, e1⟩ := sum_rows_le hR
  obtain ⟨h2, e2⟩ := sum_cols_ge hC
  rw [← hcard] at h2 e2
  have h1' : 2 * (∑ x ∈ R, (x : ℤ)) + (R.card : ℤ) * (R.card + 1) ≤ 2 * R.card * (d + 1) := by
    zify at h1; exact h1
  have h2' : (R.card : ℤ) * (R.card + 1) ≤ 2 * ∑ x ∈ C, (x : ℤ) := by
    zify at h2; exact h2
  constructor
  · intro heq
    have ea : 2 * ∑ x ∈ R, x + R.card * (R.card + 1) = 2 * R.card * (d + 1) := by
      have : 2 * (∑ x ∈ R, (x : ℤ)) + (R.card : ℤ) * (R.card + 1) = 2 * R.card * (d + 1) := by
        nlinarith
      zify; exact this
    have eb : 2 * ∑ x ∈ C, x = R.card * (R.card + 1) := by
      have : 2 * ∑ x ∈ C, (x : ℤ) = (R.card : ℤ) * (R.card + 1) := by nlinarith
      zify; exact this
    exact ⟨e1 ea, e2 eb⟩
  · rintro ⟨hRe, hCe⟩
    have hu : R.card ≤ d := by simpa using card_le_card hR
    have hRsum : 2 * ∑ x ∈ R, x + R.card * (R.card + 1) = 2 * R.card * (d + 1) := by
      have hS : R.image (fun r => d + 1 - r) = Icc 1 R.card := by
        ext y
        simp only [mem_image, mem_Icc]
        constructor
        · rintro ⟨r, hr, rfl⟩
          have := (mem_Icc.mp (hR hr)).2
          have hr' : r ∈ Icc (d + 1 - R.card) d := hRe ▸ hr
          simp only [mem_Icc] at hr'
          omega
        · intro hy
          refine ⟨d + 1 - y, ?_, by omega⟩
          rw [hRe]
          simp only [mem_Icc]
          omega
      have h := rows_image_sum hR
      rw [hS] at h
      have h' := sum_Icc_one R.card
      nlinarith
    have hCsum : 2 * ∑ x ∈ C, x = R.card * (R.card + 1) := by
      rw [hCe]; exact sum_Icc_one _
    have h1'' : 2 * (∑ x ∈ R, (x : ℤ)) + (R.card : ℤ) * (R.card + 1) = 2 * R.card * (d + 1) := by
      zify at hRsum; exact hRsum
    have h2'' : 2 * ∑ x ∈ C, (x : ℤ) = (R.card : ℤ) * (R.card + 1) := by
      zify at hCsum; exact hCsum
    nlinarith

/-- The sum of a set in `1, …, d` is the sum over positions `k < d` of the number of members above
`k`. -/
theorem sum_eq_sum_card_above {d : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 d) :
    ∑ x ∈ S, x = ∑ k ∈ range d, (S.filter (fun x => k < x)).card := by
  have h1 : ∀ x ∈ S, x = ∑ k ∈ range d, if k < x then 1 else 0 := by
    intro x hx
    have hxd := (mem_Icc.mp (hS hx)).2
    rw [← card_filter]
    have : (range d).filter (fun k => k < x) = range x := by
      ext k; simp only [mem_filter, mem_range]; omega
    rw [this, card_range]
  calc ∑ x ∈ S, x = ∑ x ∈ S, ∑ k ∈ range d, (if k < x then 1 else 0) := sum_congr rfl h1
    _ = ∑ k ∈ range d, ∑ x ∈ S, (if k < x then 1 else 0) := sum_comm
    _ = ∑ k ∈ range d, (S.filter (fun x => k < x)).card := by
      refine sum_congr rfl fun k _ => ?_
      rw [card_filter]

/-- **Nonnegative weight of a weak board (`a22packed:capacity`, part 3, lower bound).**  If at every
position the rows at or below it do not outnumber the columns at or below it, the weight
`∑ R - ∑ C` is nonnegative. -/
theorem board_weight_nonneg {d : ℕ} {R C : Finset ℕ} (hR : R ⊆ Icc 1 d) (hC : C ⊆ Icc 1 d)
    (hcard : R.card = C.card)
    (hweak : ∀ k, (R.filter (fun x => x ≤ k)).card ≤ (C.filter (fun x => x ≤ k)).card) :
    ∑ x ∈ C, x ≤ ∑ x ∈ R, x := by
  rw [sum_eq_sum_card_above hR, sum_eq_sum_card_above hC]
  refine sum_le_sum fun k _ => ?_
  have hR' := card_filter_add_card_filter_not (s := R) (fun x => k < x)
  have hC' := card_filter_add_card_filter_not (s := C) (fun x => k < x)
  have e1 : R.filter (fun x => ¬ k < x) = R.filter (fun x => x ≤ k) := by
    ext x; simp only [mem_filter, not_lt]
  have e2 : C.filter (fun x => ¬ k < x) = C.filter (fun x => x ≤ k) := by
    ext x; simp only [mem_filter, not_lt]
  rw [e1] at hR'
  rw [e2] at hC'
  have := hweak k
  omega

end SkewRestorationBash
