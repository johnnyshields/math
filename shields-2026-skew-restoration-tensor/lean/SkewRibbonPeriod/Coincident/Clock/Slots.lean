-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Clock/Slots.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Clock/Slots.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Clock/Slots.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Clock.Port
import SkewRibbonPeriod.Empty.SeamWindowSets

/-!
# The marked slots of the band lists as windows

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "Put `B_0 = B_L = B_*` ... per-side height
periodicity gives a common literal zero-free core."

The band lists `J_a`, `K_a` of `BandOK` are windows of span `u` in the sense of `SeamWindowSets`:
the rows are `winRows` of the indicator word of `J_a` and the columns `winCols` of that of `K_a`
(`allRows_eq_win`, `allCols_eq_win`).  The restored set of band `a` is `slot a = J_a ∩ K_a`.  The
two partial-sum conditions of `window_standing` hold for every band (`band_sums`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset Contacts

variable {κ u : ℕ}

theorem mem_allRows {J : Fin (κ + 1) → ℕ} {x : ℤ} : x ∈ allRows J ↔ ∃ t, ((J t : ℕ) : ℤ) = x := by
  simp [allRows]

theorem mem_allCols {K : Fin (κ + 1) → ℕ} {x : ℤ} : x ∈ allCols K ↔ ∃ t, ((K t : ℕ) : ℤ) = x := by
  simp [allCols]

/-- The slot (restored set) of a band: the labels that are both rows and columns. -/
def slot (J K : Fin (κ + 1) → ℕ) : Finset ℤ := allRows J ∩ allCols K

/-- The indicator of a finite set of integers. -/
def ind (S : Finset ℤ) (d : ℤ) : ℤ := if d ∈ S then 1 else 0

theorem ind_bits (S : Finset ℤ) (d : ℤ) : ind S d = 0 ∨ ind S d = 1 := by
  unfold ind; split_ifs <;> simp

/-- The number of labels at least `x` among the entries of a list. -/
theorem card_filter_image {n : ℕ} (f : Fin n → ℕ) (hf : Function.Injective f) (x : ℤ) :
    (((univ.image fun t => ((f t : ℕ) : ℤ)).filter fun y => x ≤ y).card) =
      (univ.filter fun t => x ≤ ((f t : ℕ) : ℤ)).card := by
  rw [Finset.filter_image, card_image_of_injective _]
  intro a b hab
  exact hf (Nat.cast_injective (R := ℤ) hab)

theorem sum_ind (S : Finset ℤ) (x : ℤ) (hS : ∀ y ∈ S, y < u) (hx : x ≤ u) :
    ∑ k ∈ Ico x (u : ℤ), ind S k = ((S.filter fun y => x ≤ y).card : ℤ) := by
  unfold ind
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  have : (Ico x (u : ℤ)).filter (· ∈ S) = S.filter fun y => x ≤ y := by
    ext y
    simp only [mem_filter, mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h3, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h2, hS y h1⟩, h1⟩
  rw [this]

section Band

variable {J K : Fin (κ + 1) → ℕ} (h : BandOK u J K)
include h

theorem J_pos (t : Fin (κ + 1)) : 1 ≤ J t := by
  have := h.K_lt t; omega

theorem allRows_eq_win : allRows J = winRows (ind (allRows J)) u := by
  ext x
  rw [mem_winRows, mem_allRows]
  constructor
  · rintro ⟨t, rfl⟩
    by_cases e : J t = u
    · exact Or.inl (by rw [e])
    · refine Or.inr ⟨by exact_mod_cast J_pos h t, ?_, ?_⟩
      · have := h.J_le t; exact_mod_cast lt_of_le_of_ne this e
      · unfold ind; rw [if_pos (mem_allRows.mpr ⟨t, rfl⟩)]
  · rintro (rfl | ⟨-, -, h1⟩)
    · exact ⟨0, by rw [h.J_zero]⟩
    · unfold ind at h1
      by_contra hx
      rw [if_neg (fun h' => hx (mem_allRows.mp h'))] at h1
      exact absurd h1 (by norm_num)

theorem allCols_eq_win : allCols K = winCols (ind (allCols K)) u := by
  ext x
  rw [mem_winCols, mem_allCols]
  constructor
  · rintro ⟨t, rfl⟩
    by_cases e : K t = 0
    · exact Or.inl (by rw [e]; rfl)
    · refine Or.inr ⟨by exact_mod_cast Nat.pos_of_ne_zero e, ?_, ?_⟩
      · have := h.K_lt t; have := h.J_le t; exact_mod_cast (by omega : K t < u)
      · unfold ind; rw [if_pos (mem_allCols.mpr ⟨t, rfl⟩)]
  · rintro (rfl | ⟨-, -, h1⟩)
    · exact ⟨Fin.last κ, by rw [h.K_last]; rfl⟩
    · unfold ind at h1
      by_contra hx
      rw [if_neg (fun h' => hx (mem_allCols.mp h'))] at h1
      exact absurd h1 (by norm_num)

theorem rows_sub : ∀ x ∈ allRows J, 1 ≤ x ∧ x ≤ u := by
  intro x hx
  obtain ⟨t, rfl⟩ := mem_allRows.mp hx
  exact ⟨by exact_mod_cast J_pos h t, by exact_mod_cast h.J_le t⟩

theorem cols_sub : ∀ x ∈ allCols K, 0 ≤ x ∧ x < u := by
  intro x hx
  obtain ⟨t, rfl⟩ := mem_allCols.mp hx
  have := h.K_lt t; have := h.J_le t
  exact ⟨by positivity, by exact_mod_cast (by omega : K t < u)⟩

theorem slot_sub : ∀ z ∈ slot J K, 1 ≤ z ∧ z < u := by
  intro z hz
  obtain ⟨hz1, hz2⟩ := mem_inter.mp hz
  have a1 := (rows_sub h z hz1).1
  have a2 := (cols_sub h z hz2).2
  exact ⟨a1, a2⟩

/-- **The two partial-sum conditions of `window_standing` hold for every band.** -/
theorem band_sums :
    (∀ x : ℤ, 1 ≤ x → x ≤ u →
      ∑ k ∈ Ico x (u : ℤ), (ind (allCols K) k - ind (allRows J) k) ≤ 0) ∧
    ∑ k ∈ Ico 1 (u : ℤ), (ind (allCols K) k - ind (allRows J) k) = 0 := by
  have hJc : ∀ y ∈ allRows J, y < u ∨ y = u := fun y hy => by
    have := (rows_sub h y hy).2; omega
  have hcol : ∀ y ∈ allCols K, y < u := fun y hy => (cols_sub h y hy).2
  -- rows below `u` are the rows other than the top one
  have hrow : ∀ x : ℤ, x ≤ u →
      ∑ k ∈ Ico x (u : ℤ), ind (allRows J) k =
        (((allRows J).filter fun y => x ≤ y).card : ℤ) - 1 := by
    intro x hx
    have e : ∑ k ∈ Ico x (u : ℤ), ind (allRows J) k =
        ∑ k ∈ Ico x (u : ℤ), ind ((allRows J).erase u) k := by
      refine sum_congr rfl fun k hk => ?_
      unfold ind
      have : k ≠ u := by have := (mem_Ico.mp hk).2; omega
      simp [Finset.mem_erase, this]
    rw [e, sum_ind _ x (fun y hy => by
      have := mem_erase.mp hy
      have := (rows_sub h y this.2).2
      omega) hx]
    have hu : (u : ℤ) ∈ allRows J := mem_allRows.mpr ⟨0, by rw [h.J_zero]⟩
    have : ((allRows J).erase u).filter (fun y => x ≤ y) =
        ((allRows J).filter fun y => x ≤ y).erase u := by
      ext y; simp only [mem_filter, mem_erase]; tauto
    rw [this, card_erase_of_mem (by simp [hu, hx])]
    have : 0 < ((allRows J).filter fun y => x ≤ y).card :=
      card_pos.mpr ⟨u, by simp [hu, hx]⟩
    omega
  have hcolsum : ∀ x : ℤ, x ≤ u → ∑ k ∈ Ico x (u : ℤ), ind (allCols K) k =
      (((allCols K).filter fun y => x ≤ y).card : ℤ) := fun x hx => sum_ind _ x hcol hx
  have key : ∀ x : ℤ, 1 ≤ x → x ≤ u →
      ((allCols K).filter fun y => x ≤ y).card + 1 ≤ ((allRows J).filter fun y => x ≤ y).card := by
    intro x hx1 hxu
    unfold allCols allRows
    rw [card_filter_image K h.K_anti.injective, card_filter_image J h.J_anti.injective]
    -- the columns at least `x` inject into the rows at least `x` other than the top row
    have hf : ∀ t ∈ (univ.filter fun t => x ≤ ((K t : ℕ) : ℤ)),
        finRotate (κ + 1) t ∈ (univ.filter fun t : Fin (κ + 1) => x ≤ ((J t : ℕ) : ℤ)).erase 0 := by
      intro t ht
      simp only [mem_filter, mem_univ, true_and] at ht
      have hnl : t ≠ Fin.last κ := by
        rintro rfl; rw [h.K_last] at ht; simp at ht; omega
      have hv : ((finRotate (κ + 1) t : Fin (κ + 1)) : ℕ) = (t : ℕ) + 1 :=
        coe_finRotate_of_ne_last hnl
      obtain ⟨s, rfl⟩ : ∃ s : Fin κ, t = s.castSucc := by
        refine ⟨⟨t, ?_⟩, rfl⟩
        have := t.2
        have : (t : ℕ) ≠ κ := fun e => hnl (Fin.ext (by simpa using e))
        omega
      have e : finRotate (κ + 1) s.castSucc = s.succ := Fin.ext (by rw [hv]; simp)
      rw [e]
      simp only [mem_erase, mem_filter, mem_univ, true_and]
      refine ⟨Fin.succ_ne_zero s, le_trans ht ?_⟩
      exact_mod_cast h.overlap s
    have := card_le_card_of_injOn (finRotate (κ + 1)) hf
      (fun a _ b _ hab => (finRotate (κ + 1)).injective hab)
    have hu : (0 : Fin (κ + 1)) ∈ univ.filter fun t : Fin (κ + 1) => x ≤ ((J t : ℕ) : ℤ) := by
      simp [h.J_zero, hxu]
    rw [card_erase_of_mem hu] at this
    have : 0 < (univ.filter fun t : Fin (κ + 1) => x ≤ ((J t : ℕ) : ℤ)).card :=
      card_pos.mpr ⟨0, hu⟩
    omega
  have hu1 : (1 : ℤ) ≤ u := by
    have := J_pos h 0; rw [h.J_zero] at this; exact_mod_cast this
  refine ⟨fun x hx1 hxu => ?_, ?_⟩
  · rw [sum_sub_distrib, hcolsum x hxu, hrow x hxu]
    have := key x hx1 hxu
    omega
  · rw [sum_sub_distrib, hcolsum 1 hu1, hrow 1 hu1]
    have hk := key 1 le_rfl hu1
    -- all rows are at least `1`, and all but the last column are
    have hr1 : ((allRows J).filter fun y => (1 : ℤ) ≤ y).card = κ + 1 := by
      rw [filter_true_of_mem fun y hy => (rows_sub h y hy).1]
      unfold allRows
      rw [card_image_of_injective _ (fun a b hab => h.J_anti.injective (by exact_mod_cast hab))]
      simp
    have hc1 : ((allCols K).filter fun y => (1 : ℤ) ≤ y).card + 1 = κ + 1 := by
      have : (allCols K).filter (fun y => (1 : ℤ) ≤ y) = (allCols K).erase 0 := by
        ext y; simp only [mem_filter, mem_erase]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨h2, by have := (cols_sub h y h2).1; omega⟩
      rw [this, card_erase_of_mem (mem_allCols.mpr ⟨Fin.last κ, by rw [h.K_last]; rfl⟩)]
      unfold allCols
      rw [card_image_of_injective _ (fun a b hab => h.K_anti.injective (by exact_mod_cast hab))]
      have : 0 < (univ.image fun t : Fin (κ + 1) => ((K t : ℕ) : ℤ)).card :=
        card_pos.mpr ⟨_, mem_image_of_mem _ (mem_univ 0)⟩
      simp only [card_univ, Fintype.card_fin] at this ⊢
      omega
    omega

end Band

end SkewRibbonPeriod
