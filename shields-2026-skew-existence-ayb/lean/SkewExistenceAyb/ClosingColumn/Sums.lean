/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ClosingColumn.Order

/-!
# The column sum from the ordered subtraction

`subsec:column-law`: at the positions `(K+h, c)` the ordered identity of the free head minus that
of the initial head reduces to `eq:column-sum`, because every entry of the second moving arm
either vanishes or has a zero multiplier.

`Δ i j = [C]_{G+i,G+j} - [C]_{i,j}` in coordinates relative to the two origins, and
`c_y = Δ y c`.  The ordered subtraction, with the common fixed terms and the bracket
`eq:column-bracket` already cancelled, is a hypothesis (`ColumnSubtraction`), as are the two
depths `eq:two-depths` and the vanishing of the second arm past the closing column.
-/

namespace SkewExistenceAyb.ClosingColumn

open Finset SkewExistenceAyb.Slab SkewExistenceAyb.LastColumn

variable {K : Type*} [Field K] {b c d e J N : ℕ} {Q : ℕ → ZMod b → K} {Δ : ℤ → ℤ → K}

/-- The ordered subtraction at `(N+h, c)`: the two moving arms of `eq:padded-arms`, with rows
and columns `(N-u, c)` and `(N+h, c+h+u)`. -/
def ColumnSubtraction (b c e N : ℕ) (Q : ℕ → ZMod b → K) (Δ : ℤ → ℤ → K) (h : ℤ) : Prop :=
  0 = ∑ u ∈ range b, Δ ((N : ℤ) - u) c * (Q u ((h : ZMod b) + N - u) - Q u h)
    + ∑ u ∈ range b, Δ ((N : ℤ) + h) ((c : ℤ) + h + u)
        * (Q u ((((c : ℤ) - e : ℤ)) : ZMod b) + Q u h)

/-- **`eq:column-sum` vanishes** at a direction `h` with `1 ≤ e+h` and `0 < N+h`.  `cut` is the
crossing of the opening by a negative row, `depth` is `eq:two-depths`, and `beyond` the vanishing
of the second arm in the columns past `c`. -/
theorem closingSum_eq_zero_of_subtraction (hQ : SlabLists b d c e Q) (hdc : d ≤ c) (hcb : c < b)
    (heJ : e < J) (hNb : N < b) {h : ℤ} (hh : 1 ≤ (e : ℤ) + h) (hNh : 0 < (N : ℤ) + h)
    (sub : ColumnSubtraction b c e N Q Δ h)
    (cut : ∀ i : ℤ, i < 0 → Δ i c = 0)
    (depth : ∀ i j : ℤ, 0 < i → j < c → Δ i j ≠ 0 → (J : ℤ) ≤ i ∧ (J : ℤ) ≤ c - j)
    (beyond : ∀ u < b, 0 < h + u →
      Δ ((N : ℤ) + h) ((c : ℤ) + h + u)
        * (Q u ((((c : ℤ) - e : ℤ)) : ZMod b) + Q u h) = 0) :
    closingSum Q (fun y => Δ y c) N (h : ZMod b) = 0 := by
  have hed := hQ.e_lt
  have second : ∑ u ∈ range b, Δ ((N : ℤ) + h) ((c : ℤ) + h + u)
      * (Q u ((((c : ℤ) - e : ℤ)) : ZMod b) + Q u h) = 0 := by
    refine sum_eq_zero fun u hu => ?_
    have hub := mem_range.1 hu
    rcases lt_trichotomy (h + u) 0 with hlt | heq | hgt
    · have : Δ ((N : ℤ) + h) ((c : ℤ) + h + u) = 0 := by
        by_contra hne
        have := (depth _ _ hNh (by omega) hne).2
        omega
      rw [this, zero_mul]
    · have hcast : (h : ZMod b) = -(u : ZMod b) := by
        rw [show h = -(u : ℤ) by omega, Int.cast_neg, Int.cast_natCast]
      have : Q u ((((c : ℤ) - e : ℤ)) : ZMod b) + Q u h = 0 := by
        rw [hcast]
        rcases Nat.eq_zero_or_pos u with h0 | h0
        · subst h0
          have := hQ.lead_skew 0
          rw [sub_zero] at this
          rw [Nat.cast_zero, neg_zero, this, neg_add_cancel]
        · have := hQ.skew u (-(u : ZMod b)) h0 hub (by
            rintro ⟨h1, -⟩
            rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
            have := Int.le_of_dvd (by omega) h1
            omega)
          rw [sub_neg_eq_add, sub_add_cancel] at this
          rw [this, neg_add_cancel]
      rw [this, mul_zero]
    · exact beyond u hub hgt
  unfold ColumnSubtraction at sub
  rw [second, add_zero] at sub
  rw [sub, closingSum, ← sum_subset (range_subset_range.2 (show N ≤ b by omega))]
  · refine sum_nbij' (fun y => N - y) (fun u => N - u) ?_ ?_ ?_ ?_ ?_
    · intro y hy
      have := mem_Ioc.1 hy
      exact mem_range.2 (by omega)
    · intro u hu
      have := mem_range.1 hu
      exact mem_Ioc.2 ⟨by omega, by omega⟩
    · intro y hy
      have := mem_Ioc.1 hy
      omega
    · intro u hu
      have := mem_range.1 hu
      omega
    · intro y hy
      have := (mem_Ioc.1 hy).2
      rw [Nat.cast_sub this, Nat.cast_sub this]
      congr 1
      · congr 1
        ring
      · congr 2
        ring
  · intro u _ hu
    have hNu : N ≤ u := not_lt.1 fun h' => hu (mem_range.2 h')
    rcases hNu.eq_or_lt with rfl | hlt
    · simp
    · rw [cut _ (by omega), zero_mul]

variable [CharZero K]

/-- **The nonzero rows from the ordered subtraction.**  With `c_y = Δ y c` and `J` the least
nonzero row, the rows are `A_{t_i}`, `m ≤ i ≤ k`, strictly decreasing in `i`. -/
theorem column_rows_of_subtraction (C : ColumnData) {Q : ℕ → ZMod C.b → K} {Δ : ℤ → ℤ → K}
    (hQ : SlabLists C.b C.d C.c C.e Q)
    (hsucc : ∀ i ≤ C.k, IsSucc C.c C.e Q (C.t i) (C.t (i + 1)))
    (hw : NestedRows C fun y : ℕ => Δ y C.c)
    {J : ℕ} (hJ : J ∈ activeRows C.c fun y : ℕ => Δ y C.c)
    (least : ∀ y ∈ activeRows C.c fun y : ℕ => Δ y C.c, J ≤ y)
    (sub : ∀ N, J ≤ N → N < 2 * J → N < C.b → ∀ h : ℤ, 1 ≤ (C.e : ℤ) + h →
      (C.e : ℤ) + h ≤ C.b → 0 < (N : ℤ) + h → (N : ℤ) + h < C.b + ((C.c : ℤ) - C.e) →
      ¬(C.b : ℤ) ∣ (N : ℤ) + h → (C.e : ℤ) + h ≠ C.c →
      ColumnSubtraction C.b C.c C.e N Q Δ h ∧
        ∀ u < C.b, 0 < h + u → Δ ((N : ℤ) + h) ((C.c : ℤ) + h + u)
          * (Q u ((((C.c : ℤ) - C.e : ℤ)) : ZMod C.b) + Q u h) = 0)
    (cut : ∀ i : ℤ, i < 0 → Δ i C.c = 0)
    (depth : ∀ i j : ℤ, 0 < i → j < C.c → Δ i j ≠ 0 → (J : ℤ) ≤ i ∧ (J : ℤ) ≤ C.c - j) :
    ∃ m ≤ C.k, (activeRows C.c fun y : ℕ => Δ y C.c)
        = (Icc m C.k).image (fun i => C.site (C.t i)) ∧
      (∀ i ∈ Icc m C.k, RowAt C i (C.site (C.t i))) ∧
      StrictAntiOn (fun i => C.site (C.t i)) (Set.Icc m C.k) := by
  have heJ : C.e < J := by
    obtain ⟨i, hi⟩ := hw J hJ
    have hJ0 := (mem_activeRows.1 hJ).1.1
    have hdJ : C.d ∣ J :=
      (C.d_dvd_t (by have := hi.1; omega)).trans (hi.2.1 ▸ C.site_dvd _)
    exact lt_of_lt_of_le C.e_lt (Nat.le_of_dvd hJ0 hdJ)
  refine column_rows hQ hsucc hw hJ least fun N h1 h2 h3 h e1 e2 e3 e4 e5 e6 => ?_
  obtain ⟨s, beyond⟩ := sub N h1 h2 h3 h e1 e2 e3 e4 e5 e6
  exact closingSum_eq_zero_of_subtraction hQ C.d_le C.c_lt heJ h3 e1 e3 s cut depth beyond

end SkewExistenceAyb.ClosingColumn
