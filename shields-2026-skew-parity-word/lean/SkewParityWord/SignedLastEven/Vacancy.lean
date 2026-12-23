/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib
import SkewParityWord.SignedLastEven.Slots

/-!
# Maximal odd intervals and vacancies

Formalizes `shields-2026-skew-parity-word.tex`, «Cutting at the last even letter»
(`sec:reduction`): the maximal odd intervals `T` of `𝓘_B` are the intervals `(i, d_i)` of the
particles at the odd slots `2 t + 1` of `B` with `2 t` free, that is, of the vacancies
`t ∈ 𝒱` (`FlagPair.maxOdd_ideal`); removing the intervals of a set `S ⊆ 𝒱` from `𝓘_B` leaves the
interval ideal of the flags filled at `S` (`FlagPair.ideal_sdiff_vacIvl`).

Sorry-free.
-/

namespace SkewParityWord

open Finset

variable {N r : ℕ}

/-- The maximal odd interval of the vacancy `t`: the interval of the particle at slot `2 t + 1`. -/
noncomputable def FlagPair.vacIvl (F : FlagPair N r) (t : ℕ) : Ivl := F.slotIvl (2 * t + 1)

theorem FlagPair.mem_vac_iff_slots (F : FlagPair N r) {t : ℕ} :
    t ∈ F.vac ↔ 2 * t + 1 ∈ F.target ∧ 2 * t ∉ F.target := by
  rw [FlagPair.mem_vac, FlagPair.mem_target, FlagPair.mem_target]
  have e1 : (2 * t + 1) / 2 = t := by omega
  have e2 : 2 * t / 2 = t := by omega
  rw [e1, e2]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨Or.inr ⟨by omega, h1, h3⟩, by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> [exact h2 h; omega]⟩
  · rintro ⟨h1, h2⟩
    rcases h1 with ⟨h, _⟩ | ⟨_, h1, h3⟩
    · omega
    · exact ⟨h1, fun hx ↦ h2 (Or.inl ⟨by omega, hx⟩), h3⟩

/-- `vacIvl t` is the pair `(i_t, d_{i_t})` with `2 i_t + d_{i_t} = 2 t + 1`. -/
theorem FlagPair.vacIvl_spec (F : FlagPair N r) {t : ℕ} (ht : t ∈ F.vac) :
    (F.vacIvl t).1 ≤ N ∧ 2 * (F.vacIvl t).1 + F.disp (F.vacIvl t).1 = 2 * t + 1 :=
  F.idx_spec (F.mem_vac_iff_slots.1 ht).1

theorem FlagPair.vacIvl_injOn (F : FlagPair N r) : Set.InjOn F.vacIvl (F.vac : Set ℕ) := by
  intro t ht t' ht' h
  have h1 := F.vacIvl_spec (Finset.mem_coe.1 ht)
  have h2 := F.vacIvl_spec (Finset.mem_coe.1 ht')
  have e1 := congrArg Prod.fst h
  have e2 := congrArg Prod.snd h
  simp only [FlagPair.vacIvl, FlagPair.slotIvl] at e1 e2 h1 h2
  omega

/-- The maximal odd intervals of `𝓘_B` are the intervals of the vacancies. -/
theorem FlagPair.maxOdd_ideal (F : FlagPair N r) :
    maxOf F.ideal Letter.O = F.vac.image F.vacIvl := by
  ext a
  rw [mem_image]
  have hmem : a ∈ maxOf F.ideal Letter.O ↔
      (a ∈ F.ideal ∧ ∀ b ∈ F.ideal, ¬ Ivl.ssub a b) ∧ a.2 % 2 = 1 := by
    rw [mem_maxOf, Ivl.color_eq_O_iff]
    tauto
  rw [hmem, F.maximal_iff]
  constructor
  · rintro ⟨⟨s, hs, hs1, hlt, rfl⟩, hodd⟩
    have hsnd := F.slotIvl_snd hs
    have hspec := (F.idx_spec hs).2
    have hsodd : s % 2 = 1 := by omega
    refine ⟨s / 2, F.mem_vac_iff_slots.2 ⟨?_, ?_⟩, ?_⟩
    · have : 2 * (s / 2) + 1 = s := by omega
      rw [this]; exact hs
    · have : 2 * (s / 2) = s - 1 := by omega
      rw [this]; exact hs1
    · have : 2 * (s / 2) + 1 = s := by omega
      simp only [FlagPair.vacIvl, this]
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨hs, hs1⟩ := F.mem_vac_iff_slots.1 ht
    have hspec := (F.idx_spec hs).2
    refine ⟨⟨2 * t + 1, hs, ?_, ?_, rfl⟩, ?_⟩
    · simpa using hs1
    · have : (F.slotIvl (2 * t + 1)).2 = F.disp (F.idx (2 * t + 1)) := rfl
      omega
    · have : (F.vacIvl t).2 = F.disp (F.idx (2 * t + 1)) := rfl
      omega

/-! ### Removing the intervals of a set of vacancies -/

/-- The starts of the intervals of the vacancies in `S`. -/
def FlagPair.vacStart (F : FlagPair N r) (S : Finset ℕ) (i : ℕ) : Prop :=
  ∃ t ∈ S, (F.vacIvl t).1 = i

open Classical in
/-- Removing the vacancy intervals lowers the displacement of the filled flags by one at each
start. -/
theorem FlagPair.disp_fill (F : FlagPair N r) (S : Finset ℕ) (hS : S ⊆ F.vac) {i : ℕ}
    (hi : i ≤ N) :
    (F.fill S hS).disp i = F.disp i - if F.vacStart S i then 1 else 0 := by
  set c : ℕ → ℕ := fun i ↦ 2 * i + F.disp i with hc
  set c' : ℕ → ℕ := fun i ↦ c i - if F.vacStart S i then 1 else 0 with hc'
  have hcfg : Cfg N c := F.cfg_disp
  -- starts are vacancy slots
  have hstart : ∀ {i}, F.vacStart S i → i ≤ N ∧ ∃ t ∈ S, c i = 2 * t + 1 ∧ 2 * t ∉ F.target := by
    rintro i ⟨t, ht, rfl⟩
    have h1 := F.vacIvl_spec (hS ht)
    exact ⟨h1.1, t, ht, h1.2, (F.mem_vac_iff_slots.1 (hS ht)).2⟩
  have hodd : ∀ {i}, F.vacStart S i → c i % 2 = 1 := by
    intro i hi
    obtain ⟨_, t, _, h, _⟩ := hstart hi
    omega
  have hc'def : ∀ i, c' i = c i - if F.vacStart S i then 1 else 0 := fun i ↦ rfl
  have hc'cfg : Cfg N c' := by
    intro i hi
    have h0 : c i < c (i + 1) := hcfg i hi
    rw [hc'def, hc'def]
    by_cases h1 : F.vacStart S i <;> by_cases h2 : F.vacStart S (i + 1)
    · rw [ite_eq_left h1, ite_eq_left h2]
      have := hodd h1
      omega
    · rw [ite_eq_left h1, ite_eq_right h2]; omega
    · rw [ite_eq_right h1, ite_eq_left h2]
      obtain ⟨_, t, _, hct, ht0⟩ := hstart h2
      have hmem : c i ∈ F.target := F.mem_target_iff.2 ⟨i, by omega, rfl⟩
      have : c i ≠ 2 * t := fun h ↦ ht0 (h ▸ hmem)
      omega
    · rw [ite_eq_right h1, ite_eq_right h2]; omega
  have hst : st N c' = (F.fill S hS).target := by
    rw [F.fill_target S hS]
    ext x
    rw [mem_st, mem_union, mem_sdiff, mem_image, mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases h : F.vacStart S i
      · obtain ⟨_, t, ht, hct, _⟩ := hstart h
        right
        refine ⟨t, ht, ?_⟩
        rw [hc'def, ite_eq_left h]; omega
      · left
        have hmem : c i ∈ F.target := F.mem_target_iff.2 ⟨i, hi, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [hc'def, ite_eq_right h]; exact hmem
        · rintro ⟨t, ht, hteq⟩
          apply h
          refine ⟨t, ht, ?_⟩
          rw [hc'def, ite_eq_right h] at hteq
          exact F.idx_eq hi (by simp only [hc] at hteq; omega)
    · rintro (⟨hx, hn⟩ | ⟨t, ht, rfl⟩)
      · obtain ⟨i, hi, hix⟩ := F.mem_target_iff.1 hx
        refine ⟨i, hi, ?_⟩
        have : ¬ F.vacStart S i := by
          rintro ⟨t, ht, hit⟩
          apply hn
          refine ⟨t, ht, ?_⟩
          have h1 := F.vacIvl_spec (hS ht)
          rw [hit] at h1
          omega
        rw [hc'def, ite_eq_right this]; exact hix
      · have h1 := F.vacIvl_spec (hS ht)
        refine ⟨(F.vacIvl t).1, h1.1, ?_⟩
        have : F.vacStart S (F.vacIvl t).1 := ⟨t, ht, rfl⟩
        rw [hc'def, ite_eq_left this]
        have := h1.2
        simp only [hc]; omega
  have hst' : st N c' = st N (fun i ↦ 2 * i + (F.fill S hS).disp i) :=
    hst.trans (F.fill S hS).target_eq_image_disp
  have key := (st_eq_iff hc'cfg (F.fill S hS).cfg_disp).1 hst' i hi
  rw [hc'def] at key
  by_cases h : F.vacStart S i
  · have := hodd h
    rw [ite_eq_left h] at key ⊢
    simp only [hc] at key this
    omega
  · rw [ite_eq_right h] at key ⊢
    simp only [hc] at key
    omega

end SkewParityWord
