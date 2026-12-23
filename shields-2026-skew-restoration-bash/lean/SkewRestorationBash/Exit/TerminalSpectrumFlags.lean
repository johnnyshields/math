/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# Flag analysis of the terminal spectrum (`a12terminal:spectrum`)

Let `P_T`, `P_L` be square matrices on the coordinates `0, …, w` whose nonzero columns are the
input flags and nonzero rows the output flags of their boards, with `P_L = P_T + a r`, where `r`
is supported on the inputs of `P_T` and the terminal coordinate and `r_w = 1`.  If the boards are
square, then `L` is `T`, a row replacement `D_i(T)`, or an addition `A_c(T)`.
-/

namespace SkewRestorationBash

open Finset
open scoped Classical

variable {K : Type*} [Field K] {w : ℕ}

/-- The nonzero columns of a matrix: its input flags. -/
noncomputable def inFlags (P : Matrix (Fin (w + 1)) (Fin (w + 1)) K) : Finset (Fin (w + 1)) :=
  Finset.univ.filter fun y => ∃ x, P x y ≠ 0

/-- The nonzero rows of a matrix: its output flags. -/
noncomputable def outFlags (P : Matrix (Fin (w + 1)) (Fin (w + 1)) K) : Finset (Fin (w + 1)) :=
  Finset.univ.filter fun x => ∃ y, P x y ≠ 0

theorem mem_inFlags {P : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {y : Fin (w + 1)} :
    y ∈ inFlags P ↔ ∃ x, P x y ≠ 0 := by simp [inFlags]

theorem mem_outFlags {P : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {x : Fin (w + 1)} :
    x ∈ outFlags P ↔ ∃ y, P x y ≠ 0 := by simp [outFlags]

/-- **Flag analysis.**  A square board whose inverse differs from that of `T` by a rank-one term
with row supported on `I_T ∪ {w}` is `T`, `D_i(T)` or `A_c(T)`. -/
theorem terminal_spectrum_flags (T L : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (a r : Fin (w + 1) → K) (hL : ∀ x y, L x y = T x y + a x * r y)
    (hr : r (Fin.last w) = 1) (hrs : ∀ y, r y ≠ 0 → y = Fin.last w ∨ y ∈ inFlags T)
    (hTlast : Fin.last w ∉ inFlags T)
    (hTsq : (inFlags T).card = (outFlags T).card)
    (hLsq : (inFlags L).card = (outFlags L).card) :
    (inFlags L = inFlags T ∧ outFlags L = outFlags T) ∨
    (∃ i ∈ inFlags T, inFlags L = insert (Fin.last w) ((inFlags T).erase i) ∧
      outFlags L = outFlags T) ∨
    (∃ c ∉ outFlags T, inFlags L = insert (Fin.last w) (inFlags T) ∧
      outFlags L = insert c (outFlags T)) := by
  classical
  have hTl : ∀ x, T x (Fin.last w) = 0 := by
    intro x; by_contra h
    exact hTlast (mem_inFlags.mpr ⟨x, h⟩)
  have hLl : ∀ x, L x (Fin.last w) = a x := by
    intro x; rw [hL, hTl, hr]; ring
  by_cases ha : ∀ x, a x = 0
  · left
    have hLT : L = T := by
      ext x y; rw [hL, ha, zero_mul, add_zero]
    subst hLT
    exact ⟨rfl, rfl⟩
  push Not at ha
  obtain ⟨x0, hx0⟩ := ha
  have hlastL : Fin.last w ∈ inFlags L := mem_inFlags.mpr ⟨x0, by rw [hLl]; exact hx0⟩
  have hIsub : inFlags L ⊆ insert (Fin.last w) (inFlags T) := by
    intro y hy
    obtain ⟨x, hx⟩ := mem_inFlags.mp hy
    by_contra hn
    rw [Finset.mem_insert, not_or] at hn
    apply hx
    have h1 : T x y = 0 := by
      by_contra h
      exact hn.2 (mem_inFlags.mpr ⟨x, h⟩)
    have h2 : r y = 0 := by
      by_contra h
      rcases hrs y h with h3 | h3
      · exact hn.1 h3
      · exact hn.2 h3
    rw [hL, h1, h2]; ring
  have hCsub : outFlags T ⊆ outFlags L := by
    intro c hc
    obtain ⟨y, hy⟩ := mem_outFlags.mp hc
    by_contra hn
    have hz : ∀ y', L c y' = 0 := by
      intro y'; by_contra h; exact hn (mem_outFlags.mpr ⟨y', h⟩)
    have hac : a c = 0 := by rw [← hLl]; exact hz _
    apply hy
    have := hz y
    rw [hL, hac, zero_mul, add_zero] at this
    exact this
  by_cases hD : ∃ i ∈ inFlags T, i ∉ inFlags L
  · right; left
    obtain ⟨i, hiT, hiL⟩ := hD
    have hLi : ∀ x, L x i = 0 := by
      intro x; by_contra h; exact hiL (mem_inFlags.mpr ⟨x, h⟩)
    obtain ⟨x1, hx1⟩ := mem_inFlags.mp hiT
    have hTi : ∀ x, T x i = -(a x * r i) := by
      intro x; have := hLi x; rw [hL] at this; linear_combination this
    have hri : r i ≠ 0 := by
      intro h; apply hx1; rw [hTi, h]; ring
    have hasup : ∀ x, a x ≠ 0 → x ∈ outFlags T := by
      intro x hx
      refine mem_outFlags.mpr ⟨i, ?_⟩
      rw [hTi]; exact neg_ne_zero.mpr (mul_ne_zero hx hri)
    have hCL : outFlags L ⊆ outFlags T := by
      intro x hx
      obtain ⟨y, hy⟩ := mem_outFlags.mp hx
      by_contra hn
      have h1 : ∀ y', T x y' = 0 := by
        intro y'; by_contra h; exact hn (mem_outFlags.mpr ⟨y', h⟩)
      have h2 : a x = 0 := by by_contra h; exact hn (hasup x h)
      apply hy; rw [hL, h1, h2]; ring
    have hCeq : outFlags L = outFlags T := Finset.Subset.antisymm hCL hCsub
    refine ⟨i, hiT, ?_, hCeq⟩
    -- sizes: I_L ⊆ insert last I, last ∈ I_L, i ∉ I_L, |I_L| = |I|
    have hcardL : (inFlags L).card = (inFlags T).card := by rw [hLsq, hCeq, hTsq]
    have hsub : inFlags L ⊆ insert (Fin.last w) ((inFlags T).erase i) := by
      intro y hy
      have := hIsub hy
      rcases Finset.mem_insert.mp this with h | h
      · exact Finset.mem_insert.mpr (Or.inl h)
      · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨?_, h⟩))
        rintro rfl; exact hiL hy
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_insert_of_notMem (fun h => hTlast (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hiT, hcardL]
    have := Finset.card_pos.mpr ⟨i, hiT⟩
    omega
  · right; right
    push Not at hD
    have hIeq : inFlags L = insert (Fin.last w) (inFlags T) := by
      apply Finset.Subset.antisymm hIsub
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | h
      · exact hlastL
      · exact hD y h
    have hcardC : (outFlags L).card = (outFlags T).card + 1 := by
      rw [← hLsq, hIeq, Finset.card_insert_of_notMem hTlast, hTsq]
    have hnew : ((outFlags L) \ (outFlags T)).card = 1 := by
      rw [Finset.card_sdiff_of_subset hCsub, hcardC]; omega
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hnew
    have hcmem : c ∈ outFlags L \ outFlags T := by rw [hc]; simp
    refine ⟨c, (Finset.mem_sdiff.mp hcmem).2, hIeq, ?_⟩
    apply Finset.Subset.antisymm
    · intro x hx
      by_cases hxT : x ∈ outFlags T
      · exact Finset.mem_insert_of_mem hxT
      · have : x ∈ outFlags L \ outFlags T := Finset.mem_sdiff.mpr ⟨hx, hxT⟩
        rw [hc] at this
        exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp this))
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact (Finset.mem_sdiff.mp hcmem).1
      · exact hCsub h

end SkewRestorationBash
