/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib
import SkewParityWord.LastEven

/-!
# Maximal intervals by positions

Formalizes `shields-2026-skew-parity-word.tex`, «Cutting at the last even letter»
(`sec:reduction`), the dictionary between maximal intervals of `𝓘_B` and the occupied slots of
the target `B` whose predecessor slot is free: the interval of the particle at slot `s` is
`(i, d_i)` with `i` the number of target slots below `s`, and it is maximal exactly when `s - 1`
is not in `B` (`FlagPair.maximal_iff`).  Odd lengths correspond to odd slots.

Sorry-free.
-/

namespace SkewParityWord

open Finset

variable {N r : ℕ}

/-- The position of the slot `s` among the target slots: the number of target slots below it. -/
def FlagPair.idx (G : FlagPair N r) (s : ℕ) : ℕ := (G.target.filter (· < s)).card

/-- The interval of the particle at slot `s`: `(i, d_i)`, `i` the position of `s`. -/
noncomputable def FlagPair.slotIvl (G : FlagPair N r) (s : ℕ) : Ivl := (G.idx s, G.disp (G.idx s))

theorem FlagPair.mem_target_iff (G : FlagPair N r) {s : ℕ} :
    s ∈ G.target ↔ ∃ i, i ≤ N ∧ 2 * i + G.disp i = s := by
  rw [G.target_eq_image_disp]
  simp only [mem_image, mem_range]
  constructor
  · rintro ⟨i, hi, h⟩; exact ⟨i, by omega, h⟩
  · rintro ⟨i, hi, h⟩; exact ⟨i, by omega, h⟩

theorem FlagPair.idx_spec (G : FlagPair N r) {s : ℕ} (hs : s ∈ G.target) :
    G.idx s ≤ N ∧ 2 * G.idx s + G.disp (G.idx s) = s := by
  have : s ∈ Set.range (G.target.orderEmbOfFin G.card_target) := by
    rw [Finset.range_orderEmbOfFin]; exact hs
  obtain ⟨i, rfl⟩ := this
  have h1 : G.idx (G.target.orderEmbOfFin G.card_target i) = i :=
    card_filter_lt_orderEmbOfFin G.card_target i
  have h2 := G.two_mul_add_disp i.2
  refine ⟨?_, ?_⟩
  · rw [h1]; exact Nat.lt_succ_iff.1 i.2
  · rw [h1]; exact h2

theorem FlagPair.idx_eq (G : FlagPair N r) {i s : ℕ} (hi : i ≤ N) (h : 2 * i + G.disp i = s) :
    G.idx s = i := by
  have hs : s ∈ G.target := G.mem_target_iff.2 ⟨i, hi, h⟩
  obtain ⟨h1, h2⟩ := G.idx_spec hs
  exact G.cfg_disp.inj h1 hi (show 2 * G.idx s + G.disp (G.idx s) = 2 * i + G.disp i by omega)

theorem FlagPair.slotIvl_snd (G : FlagPair N r) {s : ℕ} (hs : s ∈ G.target) :
    (G.slotIvl s).2 = s - 2 * G.idx s := by
  have := (G.idx_spec hs).2
  simp only [FlagPair.slotIvl]
  omega

/-- A maximal interval of `𝓘_B` is the interval of the particle at a target slot `s` with
`s - 1` free and `s ≠ 2 i`. -/
theorem FlagPair.maximal_iff (G : FlagPair N r) (a : Ivl) :
    (a ∈ G.ideal ∧ ∀ b ∈ G.ideal, ¬ Ivl.ssub a b) ↔
      ∃ s, s ∈ G.target ∧ s - 1 ∉ G.target ∧ 2 * G.idx s < s ∧ a = G.slotIvl s := by
  have hc := G.cfg_disp
  constructor
  · intro ha
    obtain ⟨hmem, hmax⟩ := ha
    obtain ⟨i, m⟩ := a
    obtain ⟨h1, h2, h3⟩ := G.mem_ideal.1 hmem
    simp only at h1 h2 h3
    have hm : m = G.disp i := by
      by_contra hne
      refine hmax (i, m + 1) (G.mem_ideal.2 ⟨h1, by simp, by simp; omega⟩) ?_
      refine ⟨⟨le_rfl, by simp⟩, ?_⟩
      intro h; simp at h
    subst hm
    have hs : 2 * i + G.disp i ∈ G.target := G.mem_target_iff.2 ⟨i, h1, rfl⟩
    have hidx := G.idx_eq h1 (rfl : 2 * i + G.disp i = _)
    refine ⟨2 * i + G.disp i, hs, ?_, by omega, ?_⟩
    · intro hs1
      obtain ⟨i', hi', hc'⟩ := G.mem_target_iff.1 hs1
      have hlt : i' < i := by
        by_contra hge
        have := hc.le (show i ≤ i' by omega) hi'
        have this' := this
        omega
      have hi1 : 1 ≤ i := by omega
      have hle := hc.le (show i' ≤ i - 1 by omega) (by omega)
      have hlt2 := hc (i - 1) (by omega)
      simp only at hle hlt2
      have hi2 : i - 1 + 1 = i := by omega
      rw [hi2] at hlt2
      have hd : G.disp (i - 1) = G.disp i + 1 := by omega
      refine hmax (i - 1, G.disp i + 1) (G.mem_ideal.2 ⟨by omega, by simp, by simp; omega⟩) ?_
      refine ⟨⟨by simp, by simp; omega⟩, ?_⟩
      intro h
      have := congrArg Prod.fst h
      simp at this
      omega
    · simp only [FlagPair.slotIvl, hidx]
  · rintro ⟨s, hs, hs1, hlt, rfl⟩
    obtain ⟨hi, hspec⟩ := G.idx_spec hs
    set i := G.idx s with hi_def
    refine ⟨G.mem_ideal.2 ⟨hi, show 1 ≤ G.disp i by omega, le_rfl⟩, ?_⟩
    intro b hb hab
    obtain ⟨i', l⟩ := b
    obtain ⟨hb1, hb2, hb3⟩ := G.mem_ideal.1 hb
    simp only at hb1 hb2 hb3
    obtain ⟨⟨hsub1, hsub2⟩, hne⟩ := hab
    simp only [FlagPair.slotIvl] at hsub1 hsub2 hne
    rw [← hi_def] at hsub1 hsub2 hne
    rcases Nat.eq_or_lt_of_le hsub1 with heq | hlt'
    · subst heq
      apply hne
      ext
      · rfl
      · simp only; omega
    · have hi1 : 1 ≤ i := by omega
      have hlow : (i - 1, G.disp i + 1) ∈ G.ideal :=
        G.ideal_isLowerIdeal _ hb (i - 1, G.disp i + 1) (by simp)
          ⟨by simp; omega, by simp; omega⟩
      obtain ⟨_, _, hd⟩ := G.mem_ideal.1 hlow
      simp only at hd
      have hlt2 := hc (i - 1) (by omega)
      simp only at hlt2
      have hi2 : i - 1 + 1 = i := by omega
      rw [hi2] at hlt2
      apply hs1
      refine G.mem_target_iff.2 ⟨i - 1, by omega, ?_⟩
      omega
end SkewParityWord
