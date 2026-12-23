/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewParityWord.LastEven.Maximal

/-!
# Cutting at the last even letter: the word counts

Formalizes `prop:last-even` of «Cutting at the last even letter» (`sec:reduction`), `eq:last-even`:
for a word `v` and `k ≥ 0`, the number of histories with word `v E O^k` is `k!` times the sum, over
the `k`-subsets `S` of the maximal odd intervals `T` of `𝓘_B` and over the even maximal intervals
`J` of `𝓘_B ∖ S`, of the character of the residual state `𝓘_B ∖ (S ∪ {J})` on `v`.  Each residual
state is a weak state of area one less and native row count `r + k - 1` in the same frame.

The sum on the right of `eq:last-even` is `FlagPair.lastEvenSum`.  `T` is
`maxOf F.ideal Letter.O`: the intervals of odd length of `𝓘_B` that are maximal in the whole ideal.

Sorry-free.
-/

namespace SkewParityWord

open Finset

variable {N r : ℕ}

theorem FlagPair.le_succ (F : FlagPair N r) : r ≤ N + 1 := by
  have := card_le_card F.hYI
  rw [F.hY, card_range] at this
  exact this

/-- The right side of `eq:last-even`. -/
noncomputable def FlagPair.lastEvenSum (F : FlagPair N r) (k : ℕ) (v : List Letter) : ℕ :=
  k.factorial * ∑ S ∈ (maxOf F.ideal Letter.O).powersetCard k,
    ∑ J ∈ maxOf (F.ideal \ S) Letter.E,
    histCount v (ground N) (stateOfIdeal N (F.ideal \ (S ∪ {J})))

/-- The set removed, `S ∪ {J}`, is closed upward in `𝓘_B`, so the residual is a lower ideal. -/
theorem FlagPair.frameIdeal_residual (F : FlagPair N r) {S : Finset Ivl} {J : Ivl}
    (hS : S ⊆ maxOf F.ideal Letter.O) (hJ : J ∈ maxOf (F.ideal \ S) Letter.E) :
    FrameIdeal N (F.ideal \ (S ∪ {J})) := by
  apply frameIdeal_sdiff F.frameIdeal
  intro b hb a ha hba
  rw [mem_union, mem_singleton] at hb ⊢
  by_cases hab : a = b
  · rcases hb with hb | hb
    · exact Or.inl (hab ▸ hb)
    · exact Or.inr (hab.trans hb)
  · have hss : Ivl.ssub b a := ⟨hba, fun h ↦ hab h.symm⟩
    rcases hb with hb | rfl
    · exact absurd hss ((mem_maxOf.1 (hS hb)).2.2 a ha)
    · by_contra hcon
      push Not at hcon
      have hJ' := (mem_maxOf.1 hJ).2.2
      exact hJ' a (mem_sdiff.2 ⟨ha, hcon.1⟩) hss

/-- `eq:last-even`. -/
theorem FlagPair.last_even (F : FlagPair N r) (k : ℕ) (v : List Letter) :
    F.C (v ++ Letter.E :: List.replicate k Letter.O) = F.lastEvenSum k v := by
  have hC : F.C (v ++ Letter.E :: List.replicate k Letter.O) =
      cnt F.ideal (v ++ Letter.E :: List.replicate k Letter.O) := F.C_eq_card_linExts _
  rw [hC, cnt_last_even F.ideal_isLowerIdeal v k]
  unfold FlagPair.lastEvenSum
  congr 1
  apply sum_congr rfl
  intro S hS
  rw [mem_powersetCard] at hS
  apply sum_congr rfl
  intro J hJ
  rw [histCount_ground_stateOfIdeal (F.frameIdeal_residual hS.1 hJ)]
  congr 1
  ext a
  simp only [mem_erase, mem_sdiff, mem_union, mem_singleton]
  tauto

/-- Each summand of `eq:last-even` comes from a weak state of area one less and native row count
`r + k - 1` in the same frame. -/
theorem FlagPair.exists_residual (F : FlagPair N r) {k : ℕ} {S : Finset Ivl} {J : Ivl}
    (hS : S ∈ (maxOf F.ideal Letter.O).powersetCard k)
    (hJ : J ∈ maxOf (F.ideal \ S) Letter.E) :
    ∃ F' : FlagPair N (r + k - 1),
      F'.target = stateOfIdeal N (F.ideal \ (S ∪ {J})) ∧ F'.area + 1 = F.area := by
  rw [mem_powersetCard] at hS
  obtain ⟨r', F', htarget, hideal⟩ := exists_flagPair_of_frameIdeal (F.frameIdeal_residual hS.1 hJ)
  have hJm := mem_maxOf.1 hJ
  have hJeven : J.2 % 2 = 0 := (Ivl.color_eq_E_iff J).1 hJm.2.1
  have hJS : J ∈ F.ideal ∧ J ∉ S := mem_sdiff.1 hJm.1
  have hSsub : S ⊆ F.ideal.filter fun a ↦ a.2 % 2 = 1 := by
    intro a ha
    have := mem_maxOf.1 (hS.1 ha)
    exact mem_filter.2 ⟨this.1, (Ivl.color_eq_O_iff a).1 this.2.1⟩
  have hoc : oCount (F.ideal \ (S ∪ {J})) = oCount F.ideal - k := by
    unfold oCount
    have : (F.ideal \ (S ∪ {J})).filter (fun a ↦ a.2 % 2 = 1) =
        (F.ideal.filter fun a ↦ a.2 % 2 = 1) \ S := by
      ext a
      simp only [mem_filter, mem_sdiff, mem_union, mem_singleton]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h1, h3⟩, fun h ↦ h2 (Or.inl h)⟩
      · rintro ⟨⟨h1, h3⟩, h2⟩
        refine ⟨⟨h1, ?_⟩, h3⟩
        rintro (h | rfl)
        · exact h2 h
        · omega
    rw [this, card_sdiff_of_subset hSsub, hS.2]
  have hec : eCount (F.ideal \ (S ∪ {J})) = eCount F.ideal - 1 := by
    unfold eCount
    have hJmem : J ∈ F.ideal.filter fun a ↦ a.2 % 2 = 0 := mem_filter.2 ⟨hJS.1, hJeven⟩
    have : (F.ideal \ (S ∪ {J})).filter (fun a ↦ a.2 % 2 = 0) =
        (F.ideal.filter fun a ↦ a.2 % 2 = 0).erase J := by
      ext a
      simp only [mem_filter, mem_sdiff, mem_union, mem_singleton, mem_erase]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨fun h ↦ h2 (Or.inr h), h1, h3⟩
      · rintro ⟨h2, h1, h3⟩
        refine ⟨⟨h1, ?_⟩, h3⟩
        rintro (h | rfl)
        · have := (Ivl.color_eq_O_iff a).1 (mem_maxOf.1 (hS.1 h)).2.1
          omega
        · exact h2 rfl
    rw [this, card_erase_of_mem hJmem]
  have hone : 1 ≤ eCount F.ideal := card_pos.2 ⟨J, mem_filter.2 ⟨hJS.1, hJeven⟩⟩
  have hk : k ≤ oCount F.ideal := by
    have := card_le_card hSsub
    rw [hS.2] at this
    exact this
  have e1 := F'.eCount_ideal
  have e2 := F'.oCount_ideal
  have e3 := F.eCount_ideal
  have e4 := F.oCount_ideal
  rw [hideal] at e1 e2
  have hr' := F'.le_succ
  have hr := F.le_succ
  have hrr : r' = r + k - 1 := by omega
  subst hrr
  exact ⟨F', by rw [htarget], by omega⟩

end SkewParityWord
