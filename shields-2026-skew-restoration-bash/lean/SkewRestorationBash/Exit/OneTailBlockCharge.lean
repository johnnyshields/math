/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib
import SkewRibbonPeriod.BetaHeights

/-!
# Prefix charge of the corner minor of a square component

For a square block with rows \(R\) and columns \(C\) in \([c,w]\), top row \(w\), first column
\(c\), and strictly more rows than columns at or above every seat \(k\) with \(c<k\le w\), the
minor that deletes row \(w\) and column \(c\) has nonnegative prefix charge at every seat.
-/

namespace SkewRestorationBash

open SkewRibbonPeriod

theorem block_minor_height_nonneg {R C : Finset ℤ} {c w : ℤ} (hcw : c < w)
    (hR : ∀ r ∈ R, c ≤ r ∧ r ≤ w) (hC : ∀ x ∈ C, c ≤ x ∧ x ≤ w)
    (hwR : w ∈ R) (hcC : c ∈ C) (hcard : R.card = C.card)
    (hpos : ∀ k, c < k → k ≤ w →
      ((C.filter (fun x => k ≤ x)).card : ℤ) < (R.filter (fun x => k ≤ x)).card)
    (k : ℤ) : 0 ≤ height (R.erase w) (C.erase c) k := by
  classical
  unfold height
  have fil : ∀ (S : Finset ℤ) (a : ℤ), a ∈ S → (S.erase a).filter (· ≤ k) =
      if a ≤ k then (S.filter (· ≤ k)).erase a else S.filter (· ≤ k) := by
    intro S a ha
    rw [Finset.filter_erase]
    split_ifs with h
    · rfl
    · ext x
      simp only [Finset.mem_erase, Finset.mem_filter]
      constructor
      · rintro ⟨-, hx, hk⟩; exact ⟨hx, hk⟩
      · rintro ⟨hx, hk⟩
        exact ⟨fun e => h (e ▸ hk), hx, hk⟩
  have eR := Finset.card_filter_add_card_filter_not (s := R) (fun x : ℤ => x ≤ k)
  have eC := Finset.card_filter_add_card_filter_not (s := C) (fun x : ℤ => x ≤ k)
  have nR : (R.filter (fun x => ¬ x ≤ k)) = R.filter (fun x => k + 1 ≤ x) := by
    ext x; simp only [Finset.mem_filter]; exact and_congr_right fun _ => by omega
  have nC : (C.filter (fun x => ¬ x ≤ k)) = C.filter (fun x => k + 1 ≤ x) := by
    ext x; simp only [Finset.mem_filter]; exact and_congr_right fun _ => by omega
  rw [nR] at eR
  rw [nC] at eC
  rw [fil R w hwR, fil C c hcC]
  by_cases hkc : k < c
  · have h1 : R.filter (· ≤ k) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hx hk; have := (hR x hx).1; omega
    have h2 : C.filter (· ≤ k) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hx hk; have := (hC x hx).1; omega
    simp only [show ¬ w ≤ k by omega, show ¬ c ≤ k by omega, ↓reduceIte]
    rw [h1, h2]; simp
  · by_cases hkw : k < w
    · have hp := hpos (k + 1) (by omega) (by omega)
      have hcm : c ∈ C.filter (· ≤ k) := Finset.mem_filter.mpr ⟨hcC, by omega⟩
      simp only [show ¬ w ≤ k by omega, show c ≤ k by omega, ↓reduceIte]
      rw [Finset.card_erase_of_mem hcm]
      have : 1 ≤ (C.filter (· ≤ k)).card := Finset.card_pos.mpr ⟨c, hcm⟩
      push_cast [Nat.cast_sub this]
      omega
    · have h1 : R.filter (fun x => k + 1 ≤ x) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hx hk; have := (hR x hx).2; omega
      have h2 : C.filter (fun x => k + 1 ≤ x) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hx hk; have := (hC x hx).2; omega
      have hwm : w ∈ R.filter (· ≤ k) := Finset.mem_filter.mpr ⟨hwR, by omega⟩
      have hcm : c ∈ C.filter (· ≤ k) := Finset.mem_filter.mpr ⟨hcC, by omega⟩
      simp only [show w ≤ k by omega, show c ≤ k by omega, ↓reduceIte]
      rw [Finset.card_erase_of_mem hwm, Finset.card_erase_of_mem hcm]
      rw [h1] at eR; rw [h2] at eC
      have a1 : 1 ≤ (R.filter (· ≤ k)).card := Finset.card_pos.mpr ⟨w, hwm⟩
      have a2 : 1 ≤ (C.filter (· ≤ k)).card := Finset.card_pos.mpr ⟨c, hcm⟩
      push_cast [Nat.cast_sub a1, Nat.cast_sub a2]
      simp at eR eC
      omega

end SkewRestorationBash
