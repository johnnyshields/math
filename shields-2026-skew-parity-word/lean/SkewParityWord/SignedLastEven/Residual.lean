/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib
import SkewParityWord.SignedLastEven.Vacancy

/-!
# Maximal even intervals and reverse even hops

Formalizes `shields-2026-skew-parity-word.tex`, «Cutting at the last even letter»
(`sec:reduction`): after the intervals of a set `S ⊆ 𝒱` of vacancies are removed, the even
maximal intervals of `𝓘_B ∖ S` are the intervals of the particles at the slots `2 j + 2` of the
filled target with `2 j + 1` free and `H(j) > 0`, that is, of the indices `j` of the reverse even
hop (`FlagPair.maxEven_fill`), and removing such an interval leaves the state of the residual
flags (`FlagPair.stateOfIdeal_residual`).

Sorry-free.
-/

namespace SkewParityWord

open Finset

variable {N r : ℕ}

/-- The even maximal interval of the reverse even hop `j` after filling `S`: the interval of the
particle at slot `2 j + 2` of the filled target. -/
noncomputable def FlagPair.revIvl (F : FlagPair N r) (S : Finset ℕ) (hS : S ⊆ F.vac) (j : ℕ) :
    Ivl :=
  (F.fill S hS).slotIvl (2 * j + 2)

/-- The position of the slot `2 j + 2` is `j + 1 - H(j)`. -/
theorem FlagPair.idx_two_mul_add_two (G : FlagPair N r) {j : ℕ} (hj : j ≤ N) :
    (G.idx (2 * j + 2) : ℤ) = j + 1 - G.height j := by
  have := G.card_target_lt_even hj
  rw [show 2 * (j + 1) = 2 * j + 2 by ring] at this
  exact this

theorem FlagPair.revIvl_spec (F : FlagPair N r) (S : Finset ℕ) (hS : S ⊆ F.vac) {j : ℕ}
    (hj : F.RevEven S j) :
    2 * j + 2 ∈ (F.fill S hS).target ∧ 2 * j + 1 ∉ (F.fill S hS).target ∧
      2 * (F.fill S hS).idx (2 * j + 2) < 2 * j + 2 := by
  obtain ⟨h1, h2⟩ := (F.revEven_slots_iff S hS j).2 ⟨hj.mem_X, hj.mem_Y⟩
  refine ⟨h1, h2, ?_⟩
  have := (F.fill S hS).idx_two_mul_add_two (j := j) (by have := hj.lt; omega)
  have hh := F.height_fill S hS j
  have hp := hj.pos
  omega

theorem FlagPair.revIvl_injOn (F : FlagPair N r) (S : Finset ℕ) (hS : S ⊆ F.vac) :
    Set.InjOn (F.revIvl S hS) {j | F.RevEven S j} := by
  intro j hj j' hj' h
  have h1 := (F.fill S hS).idx_spec (F.revIvl_spec S hS hj).1
  have h2 := (F.fill S hS).idx_spec (F.revIvl_spec S hS hj').1
  have e1 := congrArg Prod.fst h
  have e2 := congrArg Prod.snd h
  simp only [FlagPair.revIvl, FlagPair.slotIvl] at e1 e2
  omega

open Classical in
/-- The even maximal intervals of `𝓘_B ∖ S` (the ideal of the filled flags) are those of the
reverse even hops. -/
theorem FlagPair.maxEven_fill (F : FlagPair N r) (S : Finset ℕ) (hS : S ⊆ F.vac) :
    maxOf (F.fill S hS).ideal Letter.E =
      ((range N).filter (F.RevEven S)).image (F.revIvl S hS) := by
  set G := F.fill S hS with hG
  ext a
  rw [mem_image]
  have hmem : a ∈ maxOf G.ideal Letter.E ↔
      (a ∈ G.ideal ∧ ∀ b ∈ G.ideal, ¬ Ivl.ssub a b) ∧ a.2 % 2 = 0 := by
    rw [mem_maxOf, Ivl.color_eq_E_iff]
    tauto
  rw [hmem, G.maximal_iff]
  constructor
  · rintro ⟨⟨s, hs, hs1, hlt, rfl⟩, heven⟩
    have hsnd := G.slotIvl_snd hs
    have hspec := (G.idx_spec hs).2
    have hse : s % 2 = 0 := by omega
    have hs2 : 2 ≤ s := by omega
    set j := s / 2 - 1 with hj
    have hsj : s = 2 * j + 2 := by omega
    have hjN : j < N := by
      have := G.target_subset hs
      rw [mem_range] at this
      omega
    have hs' : 2 * j + 2 ∈ G.target := hsj ▸ hs
    have hs1' : 2 * j + 1 ∉ G.target := by
      have : s - 1 = 2 * j + 1 := by omega
      rw [this] at hs1; exact hs1
    obtain ⟨hX, hY⟩ := (F.revEven_slots_iff S hS j).1 ⟨hs', hs1'⟩
    have hq := G.idx_two_mul_add_two (j := j) (by omega)
    have hh : G.height j = F.height j := F.height_fill S hS j
    have hidx : G.idx s = G.idx (2 * j + 2) := by rw [← hsj]
    have hpos : 0 < F.height j := by omega
    refine ⟨j, mem_filter.2 ⟨mem_range.2 hjN, ⟨hjN, hY, hX, hpos⟩⟩, ?_⟩
    change G.slotIvl (2 * j + 2) = G.slotIvl s
    rw [← hsj]
  · rintro ⟨j, hj, rfl⟩
    rw [mem_filter, mem_range] at hj
    obtain ⟨hs, hs1, hlt⟩ := F.revIvl_spec S hS hj.2
    have hspec := (G.idx_spec hs).2
    refine ⟨⟨2 * j + 2, hs, ?_, hlt, rfl⟩, ?_⟩
    · simpa using hs1
    · have := G.slotIvl_snd hs
      change (G.slotIvl (2 * j + 2)).2 % 2 = 0
      omega

/-- Removing the interval of the particle at slot `s` from `𝓘_B` moves it to slot `s - 1`. -/
theorem FlagPair.stateOfIdeal_erase_slotIvl (G : FlagPair N r) {s : ℕ} (hs : s ∈ G.target)
    (hlt : 2 * G.idx s < s) :
    stateOfIdeal N (G.ideal.erase (G.slotIvl s)) = insert (s - 1) (G.target.erase s) := by
  obtain ⟨hi, hspec⟩ := G.idx_spec hs
  set i := G.idx s with hi_def
  have hcard : ∀ i' ≤ N, ((G.ideal.erase (G.slotIvl s)).filter fun a ↦ a.1 = i').card =
      if i' = i then G.disp i' - 1 else G.disp i' := by
    intro i' hi'
    rw [Finset.filter_erase]
    have hm : (G.ideal.filter fun a ↦ a.1 = i').card = G.disp i' := G.mJ_ideal hi'
    by_cases h : i' = i
    · rw [ite_eq_left h, card_erase_of_mem, hm]
      rw [mem_filter, G.mem_ideal]
      refine ⟨⟨hi, ?_, le_rfl⟩, h.symm⟩
      change 1 ≤ G.disp i
      omega
    · rw [ite_eq_right h, erase_eq_of_notMem, hm]
      rw [mem_filter]
      rintro ⟨_, h2⟩
      exact h h2.symm
  ext x
  simp only [stateOfIdeal, mem_image, mem_range, mem_insert, mem_erase]
  constructor
  · rintro ⟨i', hi', rfl⟩
    have hi'N : i' ≤ N := by omega
    rw [hcard i' hi'N]
    by_cases h : i' = i
    · rw [ite_eq_left h]
      subst h
      left
      omega
    · right
      rw [ite_eq_right h]
      refine ⟨fun hx ↦ h (G.cfg_disp.inj hi'N hi
        (show 2 * i' + G.disp i' = 2 * i + G.disp i by omega)), ?_⟩
      exact G.mem_target_iff.2 ⟨i', hi'N, rfl⟩
  · rintro (rfl | ⟨hne, hx⟩)
    · refine ⟨i, by omega, ?_⟩
      rw [hcard i hi, ite_eq_left rfl]
      omega
    · obtain ⟨i', hi', hx'⟩ := G.mem_target_iff.1 hx
      have hne' : i' ≠ i := by
        rintro rfl
        exact hne (by omega)
      refine ⟨i', by omega, ?_⟩
      rw [hcard i' hi', ite_eq_right hne']
      exact hx'

/-- The state left by removing the vacancy intervals and the reverse even interval `j` is the
target of the residual flags `D_{j,S}`. -/
theorem FlagPair.stateOfIdeal_residual (F : FlagPair N r) (S : Finset ℕ) (hS : S ⊆ F.vac)
    (j : ℕ) (h : F.RevEven S j) :
    stateOfIdeal N ((F.fill S hS).ideal.erase (F.revIvl S hS j)) =
      (F.residual S hS j h).target := by
  obtain ⟨hs, hs1, hlt⟩ := F.revIvl_spec S hS h
  rw [F.residual_target S hS j h]
  have := (F.fill S hS).stateOfIdeal_erase_slotIvl hs hlt
  have e : 2 * j + 2 - 1 = 2 * j + 1 := by omega
  rw [e] at this
  exact this

end SkewParityWord
