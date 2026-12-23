/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib
import SkewParityWord.SignedLastEven.Defs
import SkewParityWord.SignedLastEven.Residual

/-!
# Maximal intervals and vacancies

Formalizes `shields-2026-skew-parity-word.tex`, «Cutting at the last even letter»
(`sec:reduction`), the identification of the residual sum of `eq:last-even` with the sum over
vacancies and reverse even hops: the maximal odd intervals `T` of `𝓘_B` correspond to the
vacancies `𝒱` (`FlagPair.maxOdd_ideal`), removing the intervals of `S ⊆ 𝒱` leaves the ideal of
the filled flags (`FlagPair.ideal_sdiff_vacIvl`), the even maximal intervals of `𝓘_B ∖ S`
correspond to the `j` of the reverse even hop (`FlagPair.maxEven_fill`), and the residual states
agree (`FlagPair.stateOfIdeal_residual`).  Together they give
`FlagPair.lastEvenSum_eq_residualCount`.

Sorry-free.
-/

namespace SkewParityWord

open Finset

variable {N r : ℕ}

theorem FlagPair.card_vac_le (F : FlagPair N r) : F.vac.card ≤ N + 1 - r := by
  have hsub : F.X ∪ F.Y ⊆ range (N + 1) := union_subset F.hXI F.hYI
  have h1 : F.vac.card = N + 1 - (F.X ∪ F.Y).card := by
    unfold FlagPair.vac
    rw [card_sdiff_of_subset hsub, card_range]
  have h2 : r ≤ (F.X ∪ F.Y).card := by
    calc r = F.X.card := F.hX.symm
      _ ≤ (F.X ∪ F.Y).card := card_le_card subset_union_left
  omega

open Classical in
/-- Removing the intervals of the vacancies in `S` from `𝓘_B` leaves the interval ideal of the
flags filled at `S`. -/
theorem FlagPair.ideal_sdiff_vacIvl (F : FlagPair N r) (S : Finset ℕ) (hS : S ⊆ F.vac) :
    F.ideal \ S.image F.vacIvl = (F.fill S hS).ideal := by
  have hmem : ∀ a : Ivl, a ∈ S.image F.vacIvl ↔ F.vacStart S a.1 ∧ a.2 = F.disp a.1 := by
    intro a
    rw [mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht, rfl⟩, rfl⟩
    · rintro ⟨⟨t, ht, h1⟩, h2⟩
      refine ⟨t, ht, Prod.ext h1 ?_⟩
      change F.disp (F.vacIvl t).1 = a.2
      rw [h1, h2]
  ext a
  rw [mem_sdiff, FlagPair.mem_ideal, FlagPair.mem_ideal, hmem]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, hn⟩
    refine ⟨h1, h2, ?_⟩
    rw [F.disp_fill S hS h1]
    by_cases hs : F.vacStart S a.1
    · rw [ite_eq_left hs]
      have : a.2 ≠ F.disp a.1 := fun h ↦ hn ⟨hs, h⟩
      omega
    · rw [ite_eq_right hs]; omega
  · rintro ⟨h1, h2, h3⟩
    rw [F.disp_fill S hS h1] at h3
    by_cases hs : F.vacStart S a.1
    · rw [ite_eq_left hs] at h3
      exact ⟨⟨h1, h2, by omega⟩, fun h ↦ by have := h.2; omega⟩
    · rw [ite_eq_right hs] at h3
      exact ⟨⟨h1, h2, h3⟩, fun h ↦ hs h.1⟩

/-- Reindexing the `k`-subsets of an injective image. -/
theorem sum_powersetCard_image {α β M : Type*} [DecidableEq β] [AddCommMonoid M]
    (f : α → β) (s : Finset α) (hf : Set.InjOn f s) (k : ℕ) (g : Finset β → M) :
    ∑ T ∈ (s.image f).powersetCard k, g T = ∑ S ∈ s.powersetCard k, g (S.image f) := by
  symm
  refine Finset.sum_bij (fun S _ ↦ S.image f) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro S hS
    rw [mem_powersetCard] at hS ⊢
    refine ⟨image_subset_image hS.1, ?_⟩
    rw [card_image_of_injOn (hf.mono (by exact_mod_cast hS.1)), hS.2]
  · intro S hS S' hS' h
    rw [mem_powersetCard] at hS hS'
    ext x
    constructor
    · intro hx
      have : f x ∈ S'.image f := h ▸ mem_image_of_mem f hx
      obtain ⟨y, hy, hyx⟩ := mem_image.1 this
      have := hf (hS'.1 hy) (hS.1 hx) hyx
      exact this ▸ hy
    · intro hx
      have : f x ∈ S.image f := h ▸ mem_image_of_mem f hx
      obtain ⟨y, hy, hyx⟩ := mem_image.1 this
      have := hf (hS.1 hy) (hS'.1 hx) hyx
      exact this ▸ hy
  · intro T hT
    rw [mem_powersetCard] at hT
    refine ⟨s.filter (fun a ↦ f a ∈ T), ?_, ?_⟩
    · have himg : (s.filter (fun a ↦ f a ∈ T)).image f = T := by
        ext y
        simp only [mem_image, mem_filter]
        constructor
        · rintro ⟨a, ⟨_, ha⟩, rfl⟩; exact ha
        · intro hy
          obtain ⟨a, ha, rfl⟩ := mem_image.1 (hT.1 hy)
          exact ⟨a, ⟨ha, hy⟩, rfl⟩
      rw [mem_powersetCard]
      refine ⟨filter_subset _ _, ?_⟩
      rw [← hT.2, ← himg, card_image_of_injOn (hf.mono (by
        intro a ha
        simp only [coe_filter, Set.mem_ofPred_eq, SetLike.mem_coe] at ha ⊢
        exact ha.1))]
      rw [himg]
    · ext y
      simp only [mem_image, mem_filter]
      constructor
      · rintro ⟨a, ⟨_, ha⟩, rfl⟩; exact ha
      · intro hy
        obtain ⟨a, ha, rfl⟩ := mem_image.1 (hT.1 hy)
        exact ⟨a, ⟨ha, hy⟩, rfl⟩

open Classical in
/-- The sum of the residual characters of `eq:last-even`, indexed by vacancies and reverse even
hops: the dictionary between maximal odd intervals and vacancies, and between maximal even
intervals of `𝓘_B ∖ S` and reverse even hops. -/
theorem FlagPair.lastEvenSum_eq_residualCount (F : FlagPair N r) (k : ℕ) (v : List Letter) :
    F.lastEvenSum k v = k.factorial * F.residualCount k v := by
  unfold FlagPair.lastEvenSum FlagPair.residualCount
  congr 1
  rw [F.maxOdd_ideal, sum_powersetCard_image F.vacIvl F.vac F.vacIvl_injOn k
    (fun T ↦ ∑ J ∈ maxOf (F.ideal \ T) Letter.E,
      histCount v (ground N) (stateOfIdeal N (F.ideal \ (T ∪ {J}))))]
  refine sum_congr rfl fun S hS ↦ ?_
  have hsub : S ⊆ F.vac := (mem_powersetCard.1 hS).1
  have key : ∀ J, F.ideal \ (S.image F.vacIvl ∪ {J}) = (F.fill S hsub).ideal.erase J := by
    intro J
    have : F.ideal \ (S.image F.vacIvl ∪ {J}) = (F.ideal \ S.image F.vacIvl) \ {J} := by
      ext x; simp only [mem_sdiff, mem_union, not_or]; tauto
    rw [this, F.ideal_sdiff_vacIvl S hsub, Finset.sdiff_singleton_eq_erase]
  simp only [key]
  rw [F.ideal_sdiff_vacIvl S hsub, F.maxEven_fill S hsub,
    sum_image (fun j hj j' hj' h ↦
      F.revIvl_injOn S hsub (by simpa using (mem_filter.1 hj).2)
        (by simpa using (mem_filter.1 hj').2) h), sum_filter]
  refine sum_congr rfl fun j hj ↦ ?_
  by_cases h : F.RevEven S j
  · rw [ite_eq_left h, dite_eq_left ⟨hsub, h⟩, F.stateOfIdeal_residual S hsub j h]
  · rw [ite_eq_right h, dite_eq_right (fun h' ↦ h h'.2)]

end SkewParityWord
