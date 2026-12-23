/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-parity-word/lean/SkewParityWord/Intervals/Sorted.lean (hop-history model for the chronological departure colors)
import Mathlib

/-!
# Counting below the entries of a sorted finite set

Formalizes the counting facts about the increasing enumeration `S.orderEmbOfFin` of a finite set
of naturals that «Finite histories and interval ideals» (`sec:intervals`) uses throughout: the
number of elements of `S` below the `i`-th smallest is `i`, and a count of elements satisfying a
monotone condition is a count of indices.  Two enumerated sets compare entrywise exactly when
their counting functions compare.

Sorry-free.
-/

namespace SkewParityWord

open Finset

/-- A count over a finite set is the count of the indices of its increasing enumeration. -/
theorem card_filter_eq_card_orderEmbOfFin {S : Finset ℕ} {k : ℕ} (h : S.card = k)
    (p : ℕ → Prop) [DecidablePred p] :
    (S.filter p).card = (univ.filter fun j : Fin k ↦ p (S.orderEmbOfFin h j)).card := by
  have himg : S.filter p = (univ.filter fun j : Fin k ↦ p (S.orderEmbOfFin h j)).image
      (S.orderEmbOfFin h) := by
    ext x
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hx, hp⟩
      have : x ∈ Set.range (S.orderEmbOfFin h) := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨j, rfl⟩ := this
      exact ⟨j, hp, rfl⟩
    · rintro ⟨j, hp, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem S h j, hp⟩
  rw [himg, card_image_of_injective _ (S.orderEmbOfFin h).injective]

/-- The number of elements of `S` below its `i`-th smallest is `i`. -/
theorem card_filter_lt_orderEmbOfFin {S : Finset ℕ} {k : ℕ} (h : S.card = k) (i : Fin k) :
    (S.filter (· < S.orderEmbOfFin h i)).card = i := by
  rw [card_filter_eq_card_orderEmbOfFin h]
  have : (univ.filter fun j : Fin k ↦ S.orderEmbOfFin h j < S.orderEmbOfFin h i) =
      Finset.Iio i := by
    ext j; simp
  rw [this]; simp

/-- Entrywise comparison of two enumerated sets of equal size is comparison of the counting
functions: `y_i ≤ x_i` for all `i` exactly when `|X ∩ [0,j]| ≤ |Y ∩ [0,j]|` for all `j`. -/
theorem orderEmbOfFin_le_iff_card_le {X Y : Finset ℕ} {r : ℕ} (hX : X.card = r) (hY : Y.card = r) :
    (∀ i : Fin r, Y.orderEmbOfFin hY i ≤ X.orderEmbOfFin hX i) ↔
      ∀ j : ℕ, (X.filter (· ≤ j)).card ≤ (Y.filter (· ≤ j)).card := by
  constructor
  · intro hw j
    rw [card_filter_eq_card_orderEmbOfFin hX, card_filter_eq_card_orderEmbOfFin hY]
    apply card_le_card
    intro i
    simp only [mem_filter, mem_univ, true_and]
    exact fun hi ↦ (hw i).trans hi
  · intro hc i
    by_contra hlt
    replace hlt := not_le.mp hlt
    have h1 := hc (X.orderEmbOfFin hX i)
    rw [card_filter_eq_card_orderEmbOfFin hX, card_filter_eq_card_orderEmbOfFin hY] at h1
    have hsub : (univ.filter fun j : Fin r ↦ Y.orderEmbOfFin hY j ≤ X.orderEmbOfFin hX i) ⊆
        Finset.Iio i := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj
      simp only [mem_Iio]
      by_contra hji
      replace hji := not_lt.mp hji
      have := (Y.orderEmbOfFin hY).monotone hji
      omega
    have hsup : Finset.Iic i ⊆ (univ.filter fun j : Fin r ↦
        X.orderEmbOfFin hX j ≤ X.orderEmbOfFin hX i) := by
      intro j hj
      simp only [mem_Iic] at hj
      simp only [mem_filter, mem_univ, true_and]
      exact (X.orderEmbOfFin hX).monotone hj
    have := card_le_card hsup
    have := card_le_card hsub
    simp only [Fin.card_Iic, Fin.card_Iio] at *
    omega

/-- A sum over the increasing enumeration is the sum over the set. -/
theorem sum_orderEmbOfFin {M : Type*} [AddCommMonoid M] {S : Finset ℕ} {k : ℕ} (h : S.card = k)
    (f : ℕ → M) : ∑ i : Fin k, f (S.orderEmbOfFin h i) = ∑ x ∈ S, f x := by
  conv_rhs => rw [← Finset.image_orderEmbOfFin_univ S h]
  rw [Finset.sum_image (fun a _ b _ hab ↦ (S.orderEmbOfFin h).injective hab)]

end SkewParityWord
