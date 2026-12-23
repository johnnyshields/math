/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# Nonnegative height and the order of the `k`-th flags

If at every seat the number of columns up to the seat is at least the number of rows up to it, then
the `k`-th smallest column is at most the `k`-th smallest row.
-/

namespace SkewRestorationBash

namespace Kth

/-- The `k`-th smallest column is at most the `k`-th smallest row when every prefix has at least
as many columns as rows. -/
theorem kth_col_le_kth_row (I C : Finset ℕ) (n : ℕ) (hI : I.card = n) (hC : C.card = n)
    (hh : ∀ x, (I.filter (· ≤ x)).card ≤ (C.filter (· ≤ x)).card) (k : Fin n) :
    C.orderEmbOfFin hC k ≤ I.orderEmbOfFin hI k := by
  classical
  set x := I.orderEmbOfFin hI k with hx
  -- at least `k + 1` rows are at most `x`
  have h1 : k.val + 1 ≤ (I.filter (· ≤ x)).card := by
    have : (Finset.univ.filter (fun i : Fin n => i ≤ k)).image (I.orderEmbOfFin hI) ⊆
        I.filter (· ≤ x) := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      refine Finset.mem_filter.mpr ⟨I.orderEmbOfFin_mem hI i, ?_⟩
      exact (I.orderEmbOfFin hI).monotone (Finset.mem_filter.mp hi).2
    have hcard := Finset.card_le_card this
    rw [Finset.card_image_of_injective _ (I.orderEmbOfFin hI).injective] at hcard
    have : (Finset.univ.filter (fun i : Fin n => i ≤ k)).card = k.val + 1 := by
      have e : Finset.univ.filter (fun i : Fin n => i ≤ k) = Finset.Iic k := by
        ext i; simp
      rw [e, Fin.card_Iic]
    omega
  have h2 : k.val + 1 ≤ (C.filter (· ≤ x)).card := h1.trans (hh x)
  by_contra hlt
  push_neg at hlt
  -- every column at most `x` has index below `k`
  have : C.filter (· ≤ x) ⊆
      (Finset.univ.filter (fun i : Fin n => i < k)).image (C.orderEmbOfFin hC) := by
    intro y hy
    obtain ⟨hyC, hyx⟩ := Finset.mem_filter.mp hy
    have hy' : y ∈ Set.range (C.orderEmbOfFin hC) := by
      rw [Finset.range_orderEmbOfFin]; exact hyC
    obtain ⟨i, rfl⟩ := hy'
    refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    by_contra hik
    push_neg at hik
    have := (C.orderEmbOfFin hC).monotone hik
    omega
  have hcard := Finset.card_le_card this
  have hle : ((Finset.univ.filter (fun i : Fin n => i < k)).image (C.orderEmbOfFin hC)).card ≤
      k.val := by
    refine (Finset.card_image_le).trans ?_
    have e : Finset.univ.filter (fun i : Fin n => i < k) = Finset.Iio k := by
      ext i; simp
    rw [e, Fin.card_Iio]
  omega

/-- With no seat both a row and a column, the `k`-th column is strictly below the `k`-th row. -/
theorem kth_col_lt_kth_row (I C : Finset ℕ) (n : ℕ) (hI : I.card = n) (hC : C.card = n)
    (hh : ∀ x, (I.filter (· ≤ x)).card ≤ (C.filter (· ≤ x)).card) (hd : Disjoint I C)
    (k : Fin n) : C.orderEmbOfFin hC k < I.orderEmbOfFin hI k := by
  refine lt_of_le_of_ne (kth_col_le_kth_row I C n hI hC hh k) fun heq => ?_
  have h1 := I.orderEmbOfFin_mem hI k
  have h2 := C.orderEmbOfFin_mem hC k
  rw [heq] at h2
  exact Finset.disjoint_left.mp hd h1 h2

/-- The `a`-th smallest element is at most `e` when fewer than the number of elements at most `e`
precede it. -/
theorem kth_le_of_lt_card (S : Finset ℕ) (n : ℕ) (hS : S.card = n) (e : ℕ) (a : Fin n)
    (ha : a.val < (S.filter (· ≤ e)).card) : S.orderEmbOfFin hS a ≤ e := by
  classical
  by_contra hlt
  push_neg at hlt
  have : S.filter (· ≤ e) ⊆ (Finset.univ.filter (fun i : Fin n => i < a)).image
      (S.orderEmbOfFin hS) := by
    intro y hy
    obtain ⟨hyS, hye⟩ := Finset.mem_filter.mp hy
    have hy' : y ∈ Set.range (S.orderEmbOfFin hS) := by
      rw [Finset.range_orderEmbOfFin]; exact hyS
    obtain ⟨i, rfl⟩ := hy'
    refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    by_contra hia
    push_neg at hia
    have := (S.orderEmbOfFin hS).monotone hia
    omega
  have hcard := Finset.card_le_card this
  have hle : ((Finset.univ.filter (fun i : Fin n => i < a)).image (S.orderEmbOfFin hS)).card ≤
      a.val := by
    refine (Finset.card_image_le).trans ?_
    have e' : Finset.univ.filter (fun i : Fin n => i < a) = Finset.Iio a := by ext i; simp
    rw [e', Fin.card_Iio]
  omega

/-- The `b`-th smallest element exceeds `e` when at least `b` elements are at most `e` and no more
than `b`. -/
theorem lt_kth_of_card_le (S : Finset ℕ) (n : ℕ) (hS : S.card = n) (e : ℕ) (b : Fin n)
    (hb : (S.filter (· ≤ e)).card ≤ b.val) : e < S.orderEmbOfFin hS b := by
  classical
  by_contra hle
  push_neg at hle
  have : (Finset.univ.filter (fun i : Fin n => i ≤ b)).image (S.orderEmbOfFin hS) ⊆
      S.filter (· ≤ e) := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_filter.mpr ⟨S.orderEmbOfFin_mem hS i, ?_⟩
    exact ((S.orderEmbOfFin hS).monotone (Finset.mem_filter.mp hi).2).trans hle
  have hcard := Finset.card_le_card this
  rw [Finset.card_image_of_injective _ (S.orderEmbOfFin hS).injective] at hcard
  have : (Finset.univ.filter (fun i : Fin n => i ≤ b)).card = b.val + 1 := by
    have e' : Finset.univ.filter (fun i : Fin n => i ≤ b) = Finset.Iic b := by ext i; simp
    rw [e', Fin.card_Iic]
  omega

/-- Zero height at `e` separates the first rows and columns from the rest: the rows below the
`m`-th are at most `e`, the columns from the `m`-th on exceed `e`. -/
theorem sep_of_height_zero (R C : Finset ℕ) (n : ℕ) (hR : R.card = n) (hC : C.card = n) (e : ℕ)
    (h : (R.filter (· ≤ e)).card = (C.filter (· ≤ e)).card) (a b : Fin n)
    (ha : a.val < (R.filter (· ≤ e)).card) (hb : (R.filter (· ≤ e)).card ≤ b.val) :
    R.orderEmbOfFin hR a < C.orderEmbOfFin hC b := by
  have h1 := kth_le_of_lt_card R n hR e a ha
  have h2 := lt_kth_of_card_le C n hC e b (by omega)
  omega

end Kth

end SkewRestorationBash
