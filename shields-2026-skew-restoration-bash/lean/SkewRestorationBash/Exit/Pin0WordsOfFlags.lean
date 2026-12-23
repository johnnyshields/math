/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.LiveWindowCreationOfWords

/-!
# The words of the initial window from its flags

If the proper flags of the initial window of `D` are those of a mark `Wm` with the row slot `a`
deleted and column `0` absent, and a later window carries the words of `Wm`, then the initial window's
words are those of the later window with the row slot `a` deleted.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod

theorem pin0_words_of_flags {D Wm : Diagram} (hD : IsConnectedSkew D)
    {n w t₁ a : ℕ} (hN : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hspanD : span D = n + 1) (h1 : 1 ≤ t₁) (ht₁ : t₁ + (w + 1) ≤ n + 1)
    (hw0 : 0 + (w + 1) ≤ n + 1)
    (hwords : ∀ k : ℕ, k ≤ w → Xw D ((t₁ + k : ℕ) : ℤ) = Xw Wm (k : ℤ) ∧
      Yw D ((t₁ + k : ℕ) : ℤ) = Yw Wm (k : ℤ))
    (ha0 : 1 ≤ a) (haw : a ≤ w) (haX : Xw Wm (a : ℤ) = 1)
    (hbX : ∀ x : ℕ, 1 ≤ x → x ≤ w → Xw Wm (x : ℤ) = 0 ∨ Xw Wm (x : ℤ) = 1)
    (hR0 : ∀ x : Fin (w + 1), 1 ≤ x.val →
      (strideWindow hw0 x ∈ Set.range (wholeProperRows (cellProfile D).2 hN) ↔
        (x.val ≠ a ∧ Xw Wm (x.val : ℤ) = 1)))
    (hC0 : ∀ x : Fin (w + 1), 1 ≤ x.val →
      (strideWindow hw0 x ∈ Set.range (wholeProperCols (cellProfile D).2 hN) ↔
        Yw Wm (x.val : ℤ) = 1)) :
    (∀ x : ℕ, x < w + 1 → Xw D (x : ℤ) =
      Xw D ((t₁ + x : ℕ) : ℤ) - (if x = a then 1 else 0)) ∧
    (∀ x : ℕ, x < w + 1 → Yw D (x : ℤ) = Yw D ((t₁ + x : ℕ) : ℤ)) := by
  have hbits : ∀ x : ℕ, 1 ≤ x → x ≤ w →
      (Xw D (x : ℤ) = 0 ∨ Xw D (x : ℤ) = 1) ∧ (Yw D (x : ℤ) = 0 ∨ Yw D (x : ℤ) = 1) := by
    intro x hx hxw
    have h1' : (1 : ℤ) ≤ x := by exact_mod_cast hx
    have h2' : (x : ℤ) < span D := by rw [hspanD]; exact_mod_cast (by omega : x < n + 1)
    have hb := words_bits hD h1' h2'
    rw [Xw_of_mem h1' h2', Yw_of_mem h1' h2']
    exact ⟨hb.2, hb.1⟩
  have hbitsT : ∀ x : ℕ, 1 ≤ x → x ≤ w →
      (Xw D ((t₁ + x : ℕ) : ℤ) = 0 ∨ Xw D ((t₁ + x : ℕ) : ℤ) = 1) ∧
      (Yw D ((t₁ + x : ℕ) : ℤ) = 0 ∨ Yw D ((t₁ + x : ℕ) : ℤ) = 1) := by
    intro x hx hxw
    have h1' : (1 : ℤ) ≤ ((t₁ + x : ℕ) : ℤ) := by exact_mod_cast (by omega : 1 ≤ t₁ + x)
    have h2' : ((t₁ + x : ℕ) : ℤ) < span D := by
      rw [hspanD]; exact_mod_cast (by omega : t₁ + x < n + 1)
    have hb := words_bits hD h1' h2'
    rw [Xw_of_mem h1' h2', Yw_of_mem h1' h2']
    exact ⟨hb.2, hb.1⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · by_cases hx0 : x = 0
    · subst hx0
      have h0 := (hwords 0 (by omega)).1
      simp only [Nat.add_zero, Nat.cast_zero] at h0 ⊢
      rw [Xw_zero] at h0
      have : (0 : ℕ) ≠ a := by omega
      simp [Xw_zero, h0, this]
    · have hx1 : 1 ≤ x := by omega
      have hxw : x ≤ w := by omega
      have hrow := hR0 ⟨x, hx⟩ hx1
      have hrow' := proper_row_mem_iff_Xw D hD hN (p := x) hx1 (by omega) (by omega)
      have hW := (hwords x hxw).1
      obtain ⟨hb1, -⟩ := hbits x hx1 hxw
      obtain ⟨hb2, -⟩ := hbitsT x hx1 hxw
      have hbW := hbX x hx1 hxw
      have e : strideWindow hw0 ⟨x, hx⟩ = ⟨x, by omega⟩ := Fin.ext (Nat.zero_add x)
      rw [e] at hrow
      by_cases hxa : x = a
      · subst hxa
        have : ¬ (Xw D (x : ℤ) = 1) := fun h => by
          have := (hrow.mp (hrow'.mpr h)).1
          exact this rfl
        rw [if_pos rfl]
        rw [hW, haX]
        omega
      · rw [if_neg hxa]
        have hiff : Xw D (x : ℤ) = 1 ↔ Xw Wm (x : ℤ) = 1 :=
          ⟨fun h => (hrow.mp (hrow'.mpr h)).2,
            fun h => hrow'.mp (hrow.mpr ⟨hxa, h⟩)⟩
        rw [hW]
        omega
  · by_cases hx0 : x = 0
    · subst hx0
      have h0 := (hwords 0 (by omega)).2
      simp only [Nat.add_zero, Nat.cast_zero] at h0 ⊢
      rw [Yw_zero] at h0
      simp [Yw_zero, h0]
    · have hx1 : 1 ≤ x := by omega
      have hxw : x ≤ w := by omega
      have hcol := hC0 ⟨x, hx⟩ hx1
      have hcol' := proper_col_mem_iff_Yw D hD hN (p := x) hx1 (by omega) (by omega)
      have hW := (hwords x hxw).2
      obtain ⟨-, hb1⟩ := hbits x hx1 hxw
      obtain ⟨-, hb2⟩ := hbitsT x hx1 hxw
      have e : strideWindow hw0 ⟨x, hx⟩ = ⟨x, by omega⟩ := Fin.ext (Nat.zero_add x)
      rw [e] at hcol
      have hiff : Yw D (x : ℤ) = 1 ↔ Yw Wm (x : ℤ) = 1 :=
        ⟨fun h => hcol.mp (hcol'.mpr h), fun h => hcol'.mp (hcol.mpr h)⟩
      rw [hW]
      have hbW : Yw Wm (x : ℤ) = Yw D ((t₁ + x : ℕ) : ℤ) := hW.symm
      omega

end SkewRestorationBash
