/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersCuts.lean (border matching and window readout)
import SkewRestorationClock.Windows.BordersMinor

/-!
# Cuts of a board

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`eq:borders`): "This localization follows from triangularity on the intervening cuts."

`below S t`, `above S t` and `window S lo hi` are the parts of a position set `S` below `t`, at
least `t`, and in `[lo, hi)`.  `Bal S T t` says that rows `S` and columns `T` have equally many
positions below `t`.  `bd_cut3` factors the minor of a lower triangular array at two balanced cuts
into the parts below, inside and above.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open Finset

/-- The positions of `S` below `t`. -/
def below (S : Finset ℕ) (t : ℕ) : Finset ℕ := S.filter (· < t)

/-- The positions of `S` at least `t`. -/
def above (S : Finset ℕ) (t : ℕ) : Finset ℕ := S.filter (t ≤ ·)

/-- The positions of `S` in `[lo, hi)`. -/
def window (S : Finset ℕ) (lo hi : ℕ) : Finset ℕ := (above S lo).filter (· < hi)

/-- Rows `S` and columns `T` have equally many positions below `t`. -/
def Bal (S T : Finset ℕ) (t : ℕ) : Prop := (below S t).card = (below T t).card

theorem card_below_add_above (S : Finset ℕ) (t : ℕ) :
    (below S t).card + (above S t).card = S.card := by
  unfold below above
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [mem_union, mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hx
      rcases lt_or_ge x t with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  · rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [mem_filter] at h1 h2
    omega

theorem card_below_add_window (S : Finset ℕ) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    (below S t₁).card + (window S t₁ t₂).card = (below S t₂).card := by
  unfold below window above
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [mem_union, mem_filter]
    constructor
    · rintro (⟨hx, h1⟩ | ⟨⟨hx, h1⟩, h2⟩)
      · exact ⟨hx, by omega⟩
      · exact ⟨hx, h2⟩
    · rintro ⟨hx, h2⟩
      rcases lt_or_ge x t₁ with h1 | h1
      · exact Or.inl ⟨hx, h1⟩
      · exact Or.inr ⟨⟨hx, h1⟩, h2⟩
  · rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [mem_filter] at h1 h2
    omega

theorem above_above (S : Finset ℕ) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    above (above S t₁) t₂ = above S t₂ := by
  ext x
  simp only [above, mem_filter]
  constructor
  · rintro ⟨⟨hx, _⟩, h2⟩
    exact ⟨hx, h2⟩
  · rintro ⟨hx, h2⟩
    exact ⟨⟨hx, le_trans h h2⟩, h2⟩

section Cut

variable {R : Type*} [CommRing R]

theorem bd_cut_ba (m : ℕ → ℕ → R) (hm : ∀ ρ c, ρ < c → m ρ c = 0) (S T : Finset ℕ) (t : ℕ)
    (hST : S.card = T.card) (hb : Bal S T t) :
    bd m S T = bd m (below S t) (below T t) * bd m (above S t) (above T t) :=
  bd_cut m S T t (fun ρ c h1 h2 => hm ρ c (lt_of_lt_of_le h1 h2)) hST hb

/-- **Two balanced cuts factor a minor into three.** -/
theorem bd_cut3 (m : ℕ → ℕ → R) (hm : ∀ ρ c, ρ < c → m ρ c = 0) (S T : Finset ℕ) {t₁ t₂ : ℕ}
    (h12 : t₁ ≤ t₂) (hST : S.card = T.card) (b₁ : Bal S T t₁) (b₂ : Bal S T t₂) :
    bd m S T = bd m (below S t₁) (below T t₁) *
      (bd m (window S t₁ t₂) (window T t₁ t₂) * bd m (above S t₂) (above T t₂)) := by
  have hST' : (above S t₁).card = (above T t₁).card := by
    have h1 := card_below_add_above S t₁
    have h2 := card_below_add_above T t₁
    unfold Bal at b₁
    omega
  have b₂' : Bal (above S t₁) (above T t₁) t₂ := by
    have h1 := card_below_add_window S h12
    have h2 := card_below_add_window T h12
    unfold Bal at b₁ b₂
    change (window S t₁ t₂).card = (window T t₁ t₂).card
    omega
  rw [bd_cut_ba m hm S T t₁ hST b₁, bd_cut_ba m hm (above S t₁) (above T t₁) t₂ hST' b₂',
    above_above S h12, above_above T h12]
  rfl

end Cut

end SkewRestorationClock.Windows
