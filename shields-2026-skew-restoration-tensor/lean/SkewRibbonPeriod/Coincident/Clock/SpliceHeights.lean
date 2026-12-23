-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Clock/SpliceHeights.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Clock/SpliceHeights.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Clock/SpliceHeights.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Clock.SpliceCore

/-!
# The common core of the two splices is a connected zero-free diagram

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "Their private height words agree, so their
zero-free cores are identical."

For the first window `E` of a source with parent labels `rowsH`, `colsH` (rows `A` = `rowsEg`,
columns `C` = `colsE`, contact row `r g + τ`), the core `X = A \ C`, `Y = C \ A` has the height
data of a connected diagram of span `r g + u` (`core_heights`): below the marked window the
heights are those of the parent, and over the window they are those of the marked component
`(J, K)` plus the contact row, because the height of the parent at `r g + u + 1` is one.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset Contacts

theorem cnt_sdiff_sub (A C : Finset ℤ) (x : ℤ) :
    (cnt (A \ C) x : ℤ) - cnt (C \ A) x = cnt A x - cnt C x := by
  have h1 : cnt A x = cnt (A \ C) x + cnt (A ∩ C) x := by
    conv_lhs => rw [← sdiff_union_inter A C]
    exact cnt_union_disj (disjoint_sdiff_inter A C) x
  have h2 : cnt C x = cnt (C \ A) x + cnt (A ∩ C) x := by
    have := cnt_union_disj (disjoint_sdiff_inter C A) x
    rw [sdiff_union_inter, inter_comm C A] at this
    exact this
  omega

theorem cnt_filter_le (S : Finset ℤ) {m x : ℤ} (hx : x ≤ m + 1) :
    cnt (S.filter (· ≤ m)) x + cnt S (m + 1) = cnt S x := by
  unfold cnt
  have h := Finset.card_filter_add_card_filter_not (s := S.filter (fun y => x ≤ y))
    (fun y => y ≤ m)
  have e1 : (S.filter (· ≤ m)).filter (fun y => x ≤ y) =
      (S.filter (fun y => x ≤ y)).filter (fun y => y ≤ m) := by
    rw [filter_filter, filter_filter]; exact filter_congr fun y _ => and_comm
  have e2 : (S.filter (fun y => x ≤ y)).filter (fun y => ¬ y ≤ m) = S.filter fun y => m + 1 ≤ y := by
    ext y; simp only [mem_filter]; constructor <;> rintro ⟨h1, h2⟩
    · exact ⟨h1.1, by omega⟩
    · exact ⟨⟨h1, by omega⟩, by omega⟩
  rw [e1]
  rw [e2] at h
  exact h

theorem cnt_eq_card {S : Finset ℤ} (h : ∀ y ∈ S, 0 ≤ y) : cnt S 0 = S.card := by
  unfold cnt
  rw [filter_true_of_mem h]

section Core

variable {rowsH colsH J K : Finset ℤ} {g u r B τ : ℕ}

/-- The rows of the parent in the marked window of band `r` and at least `x` are the rows of `J`
at least `x - r g`, shifted. -/
theorem window_rows (H : SpliceParent rowsH colsH J K g u r B τ) (HJ : Contacts.Heights J K u)
    {x : ℤ} (hx : ((r * g : ℕ) : ℤ) < x) :
    (rowsH.filter (· ≤ ((r * g + u : ℕ) : ℤ))).filter (x ≤ ·) =
      (J.filter ((x - ((r * g : ℕ) : ℤ)) ≤ ·)).image (· + ((r * g : ℕ) : ℤ)) := by
  ext p
  simp only [mem_filter, mem_image]
  constructor
  · rintro ⟨⟨hp, hpm⟩, hxp⟩
    have hj1 : 0 < p - ((r * g : ℕ) : ℤ) := by omega
    have hju : p - ((r * g : ℕ) : ℤ) ≤ u := by push_cast at hpm ⊢; omega
    obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = p - ((r * g : ℕ) : ℤ) := ⟨(p - ((r * g : ℕ) : ℤ)).toNat, by omega⟩
    have hdu : d ≤ u := by omega
    have hp' : p = ((r * g + d : ℕ) : ℤ) := by push_cast at hd ⊢; omega
    rw [hp'] at hp
    have := (H.mark_row r (by have := H.B_pos; omega) d hdu).mp hp
    have hB := H.B_pos
    rcases this with h | ⟨h, -⟩
    · exact ⟨(d : ℤ), ⟨h, by omega⟩, by omega⟩
    · omega
  · rintro ⟨j, ⟨hj, hxj⟩, rfl⟩
    have hjs := HJ.X_sub j hj
    obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = j := ⟨j.toNat, by omega⟩
    have hdu : d ≤ u := by omega
    have hp' : j + ((r * g : ℕ) : ℤ) = ((r * g + d : ℕ) : ℤ) := by push_cast; omega
    refine ⟨⟨?_, ?_⟩, by omega⟩
    · rw [hp']
      exact (H.mark_row r (by have := H.B_pos; omega) d hdu).mpr (Or.inl (by rw [hd]; exact hj))
    · push_cast; omega

theorem window_cols (H : SpliceParent rowsH colsH J K g u r B τ) (HJ : Contacts.Heights J K u)
    {x : ℤ} (hx : ((r * g : ℕ) : ℤ) < x) :
    (colsH.filter (· ≤ ((r * g + u : ℕ) : ℤ))).filter (x ≤ ·) =
      (K.filter ((x - ((r * g : ℕ) : ℤ)) ≤ ·)).image (· + ((r * g : ℕ) : ℤ)) := by
  ext p
  simp only [mem_filter, mem_image]
  constructor
  · rintro ⟨⟨hp, hpm⟩, hxp⟩
    have hj1 : 0 < p - ((r * g : ℕ) : ℤ) := by omega
    have hju : p - ((r * g : ℕ) : ℤ) ≤ u := by push_cast at hpm ⊢; omega
    obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = p - ((r * g : ℕ) : ℤ) := ⟨(p - ((r * g : ℕ) : ℤ)).toNat, by omega⟩
    have hdu : d ≤ u := by omega
    have hp' : p = ((r * g + d : ℕ) : ℤ) := by push_cast at hd ⊢; omega
    rw [hp'] at hp
    have := (H.mark_col r (by have := H.B_pos; omega) d hdu).mp hp
    rcases this with h | ⟨h, -⟩
    · exact ⟨(d : ℤ), ⟨h, by omega⟩, by omega⟩
    · have := H.tau_pos
      have hr := H.r_pos
      omega
  · rintro ⟨j, ⟨hj, hxj⟩, rfl⟩
    have hjs := HJ.Y_sub j hj
    obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = j := ⟨j.toNat, by omega⟩
    have hdu : d ≤ u := by omega
    have hp' : j + ((r * g : ℕ) : ℤ) = ((r * g + d : ℕ) : ℤ) := by push_cast; omega
    refine ⟨⟨?_, ?_⟩, by omega⟩
    · rw [hp']
      exact (H.mark_col r (by have := H.B_pos; omega) d hdu).mpr (Or.inl (by rw [hd]; exact hj))
    · push_cast; omega

/-- **The common core is a connected zero-free diagram of span `r g + u`.** -/
theorem core_heights (H : SpliceParent rowsH colsH J K g u r B τ)
    (HH : Contacts.Heights rowsH colsH (((r + B) * g + u : ℕ) : ℤ))
    (HJ : Contacts.Heights J K u)
    (hδ : cnt rowsH (((r * g + u : ℕ) : ℤ) + 1) = cnt colsH (((r * g + u : ℕ) : ℤ) + 1) + 1) :
    Contacts.Heights (rowsEg rowsH ((r * g + τ : ℕ) : ℤ) ((r * g + u : ℕ) : ℤ) \
        colsE colsH ((r * g + u : ℕ) : ℤ))
      (colsE colsH ((r * g + u : ℕ) : ℤ) \
        rowsEg rowsH ((r * g + τ : ℕ) : ℤ) ((r * g + u : ℕ) : ℤ))
      ((r * g + u : ℕ) : ℤ) := by
  have hτ := H.tau_lt
  have hτ0 := H.tau_pos
  have hB := H.B_pos
  have hr := H.r_pos
  have hug := H.u_lt
  set m : ℤ := ((r * g + u : ℕ) : ℤ) with hm
  set rc : ℤ := ((r * g + τ : ℕ) : ℤ) with hrc
  set A := rowsEg rowsH rc m with hA
  set C := colsE colsH m with hC
  have hrcm : rc ≤ m := by rw [hrc, hm]; exact_mod_cast (by omega)
  have hrc1 : 1 ≤ rc := by rw [hrc]; exact_mod_cast (by omega)
  have hrcP : rc ∉ rowsH.filter (· ≤ m) := by
    intro h
    rw [mem_filter] at h
    have := (H.mark_row r (by omega) τ hτ.le).mp h.1
    rcases this with h1 | ⟨h1, -⟩
    · exact H.tau_notin_J h1
    · omega
  have cA : ∀ x, cnt A x = cnt (rowsH.filter (· ≤ m)) x + if x ≤ rc then 1 else 0 :=
    fun x => cnt_insert hrcP x
  have cC : ∀ x, cnt C x = cnt (colsH.filter (· ≤ m)) x := fun x => rfl
  have hN : m < (((r + B) * g + u : ℕ) : ℤ) := by
    rw [hm]; push_cast
    have : (0 : ℤ) < (B : ℤ) * g := by
      have : 0 < g := by omega
      positivity
    nlinarith
  have hdiff : ∀ x, (cnt (A \ C) x : ℤ) - cnt (C \ A) x = cnt A x - cnt C x :=
    cnt_sdiff_sub A C
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the card
    have hs1 : ∀ y ∈ A \ C, 0 ≤ y := fun y hy => by
      have := (mem_sdiff.mp hy).1
      rw [hA, mem_rowsEg] at this
      rcases this with rfl | ⟨h, -⟩
      · omega
      · exact (H.row_sub y h).1
    have hs2 : ∀ y ∈ C \ A, 0 ≤ y := fun y hy => by
      have := (mem_sdiff.mp hy).1
      rw [hC, mem_colsE] at this
      exact (H.col_sub y this.1).1
    have e1 := cnt_eq_card hs1
    have e2 := cnt_eq_card hs2
    have h0 := hdiff 0
    rw [e1, e2] at h0
    have a1 := cA 0
    have a2 := cC 0
    have b1 := cnt_filter_le rowsH (m := m) (x := 0) (by omega)
    have b2 := cnt_filter_le colsH (m := m) (x := 0) (by omega)
    have c1 := cnt_eq_card (S := rowsH) fun y hy => (H.row_sub y hy).1
    have c2 := cnt_eq_card (S := colsH) fun y hy => (H.col_sub y hy).1
    have hcard := HH.card_eq
    simp only [show (0 : ℤ) ≤ rc from by omega, if_true] at a1
    omega
  · intro x hx
    have := (mem_sdiff.mp hx).1
    rw [hA, mem_rowsEg] at this
    rcases this with rfl | ⟨h, h2⟩
    · exact ⟨hrc1, hrcm⟩
    · exact ⟨(HH.X_sub x h).1, h2⟩
  · intro y hy
    have := (mem_sdiff.mp hy).1
    rw [hC, mem_colsE] at this
    exact ⟨(H.col_sub y this.1).1, this.2⟩
  · intro x hx1 hxm
    have hd := hdiff x
    have a1 := cA x
    have a2 := cC x
    suffices h : (1 : ℤ) ≤ (cnt (A \ C) x : ℤ) - cnt (C \ A) x by omega
    rw [hd]
    by_cases hxr : x ≤ ((r * g : ℕ) : ℤ)
    · have b1 := cnt_filter_le rowsH (m := m) (x := x) (by omega)
      have b2 := cnt_filter_le colsH (m := m) (x := x) (by omega)
      have hp := HH.pos x hx1 (by omega)
      have hxrc : x ≤ rc := by rw [hrc]; push_cast; omega
      simp only [hxrc, if_true] at a1
      omega
    · push Not at hxr
      have w1 := window_rows H HJ hxr
      have w2 := window_cols H HJ hxr
      have k1 : cnt (rowsH.filter (· ≤ m)) x = cnt J (x - ((r * g : ℕ) : ℤ)) := by
        unfold cnt
        rw [w1, card_image_of_injective _ (add_left_injective _)]
      have k2 : cnt (colsH.filter (· ≤ m)) x = cnt K (x - ((r * g : ℕ) : ℤ)) := by
        unfold cnt
        rw [w2, card_image_of_injective _ (add_left_injective _)]
      have hp := HJ.pos (x - ((r * g : ℕ) : ℤ)) (by omega) (by rw [hm] at hxm; push_cast at hxm; omega)
      have hxrc : (if x ≤ rc then 1 else 0 : ℤ) ≥ 0 := by split_ifs <;> omega
      omega

end Core

end SkewRibbonPeriod
