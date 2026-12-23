/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsNativeBoard
import SkewRestorationBash.Exit.CellsCorner

/-!
# Boards of prescribed bit words

Two bit words on `[0, w]` whose column-minus-row partial sums are nonnegative and total zero are
the row and column flags of a board of the physical raw matrix.
-/

open scoped Matrix

namespace SkewRestorationBash

private theorem sum_bits_card (f : ℤ → ℤ) (c : ℤ)
    (hf : ∀ x, 0 ≤ x → x ≤ c → f x = 0 ∨ f x = 1) :
    ∑ x ∈ Finset.Icc (0 : ℤ) c, f x = (((Finset.Icc (0 : ℤ) c).filter fun x => f x = 1).card : ℤ) := by
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Finset.mem_Icc.mp hx
  rcases hf x hx'.1 hx'.2 with h | h <;> simp [h]

theorem exists_board_of_bit_words {w : ℕ} (f g : ℤ → ℤ)
    (hf : ∀ x : ℤ, 0 ≤ x → x ≤ (w : ℤ) → f x = 0 ∨ f x = 1)
    (hg : ∀ x : ℤ, 0 ≤ x → x ≤ (w : ℤ) → g x = 0 ∨ g x = 1)
    (hpart : ∀ c : ℤ, 0 ≤ c → c ≤ w → 0 ≤ ∑ x ∈ Finset.Icc (0 : ℤ) c, (g x - f x))
    (htot : ∑ x ∈ Finset.Icc (0 : ℤ) (w : ℤ), (g x - f x) = 0) :
    ∃ B : OrdinaryGapBoard (physicalRawMatrix (w + 1)), ∀ i : Fin (w + 1),
      (i ∈ B.rows ↔ f (i.val : ℤ) = 1) ∧ (i ∈ B.cols ↔ g (i.val : ℤ) = 1) := by
  let X : Finset ℤ := (Finset.Icc (0 : ℤ) w).filter fun x => f x = 1
  let Y : Finset ℤ := (Finset.Icc (0 : ℤ) w).filter fun x => g x = 1
  have hXc := sum_bits_card f w hf
  have hYc := sum_bits_card g w hg
  have hsq : X.card = Y.card := by
    have : ∑ x ∈ Finset.Icc (0 : ℤ) (w : ℤ), g x - ∑ x ∈ Finset.Icc (0 : ℤ) (w : ℤ), f x = 0 := by
      rw [← Finset.sum_sub_distrib]; exact htot
    have h2 : (Y.card : ℤ) = X.card := by
      have := this; rw [hXc, hYc] at this; simpa [X, Y] using sub_eq_zero.mp this
    exact_mod_cast h2.symm
  have hXs : ∀ i ∈ X, 0 ≤ i ∧ i ≤ w := fun i hi => Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1
  have hYs : ∀ i ∈ Y, 0 ≤ i ∧ i ≤ w := fun i hi => Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1
  have hheight : ∀ c, 0 ≤ SkewRibbonPeriod.height X Y c := by
    intro c
    unfold SkewRibbonPeriod.height
    by_cases hc0 : c < 0
    · have h1 : Y.filter (· ≤ c) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro x hx
        have := hYs x (Finset.mem_filter.mp hx).1
        have := (Finset.mem_filter.mp hx).2
        omega
      have h2 : X.filter (· ≤ c) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro x hx
        have := hXs x (Finset.mem_filter.mp hx).1
        have := (Finset.mem_filter.mp hx).2
        omega
      simp [h1, h2]
    by_cases hcw : (w : ℤ) < c
    · have h1 : Y.filter (· ≤ c) = Y := by
        apply Finset.filter_true_of_mem; intro x hx; have := hYs x hx; omega
      have h2 : X.filter (· ≤ c) = X := by
        apply Finset.filter_true_of_mem; intro x hx; have := hXs x hx; omega
      rw [h1, h2, hsq]; simp
    · have hcw' : c ≤ w := not_lt.mp hcw
      have hc0' : 0 ≤ c := not_lt.mp hc0
      have h1 : Y.filter (· ≤ c) = (Finset.Icc (0 : ℤ) c).filter fun x => g x = 1 := by
        ext x
        simp only [Y, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨⟨a, b⟩, d⟩, e⟩; exact ⟨⟨a, e⟩, d⟩
        · rintro ⟨⟨a, b⟩, d⟩; exact ⟨⟨⟨a, by omega⟩, d⟩, b⟩
      have h2 : X.filter (· ≤ c) = (Finset.Icc (0 : ℤ) c).filter fun x => f x = 1 := by
        ext x
        simp only [X, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨⟨a, b⟩, d⟩, e⟩; exact ⟨⟨a, e⟩, d⟩
        · rintro ⟨⟨a, b⟩, d⟩; exact ⟨⟨⟨a, by omega⟩, d⟩, b⟩
      rw [h1, h2, ← sum_bits_card g c (fun x h0 h1 => hg x h0 (by omega)),
        ← sum_bits_card f c (fun x h0 h1 => hf x h0 (by omega)), ← Finset.sum_sub_distrib]
      exact hpart c hc0' hcw'
  obtain ⟨B, hB⟩ := exists_native_board_of_prefix X Y hsq hXs hYs hheight
  refine ⟨B, fun i => ?_⟩
  have hi := Finset.mem_Icc.mpr (⟨Int.natCast_nonneg _, by
    have := i.isLt; omega⟩ : 0 ≤ (i.val : ℤ) ∧ (i.val : ℤ) ≤ w)
  constructor
  · rw [(hB i).1]; simp [X, hi]
  · rw [(hB i).2]; simp [Y, hi]

end SkewRestorationBash
