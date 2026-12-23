/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleFlagProfile

/-!
# The proper rows and columns of a flag profile are the flags

The proper row values `ξ_{i+1}` of the flag profile of `(R, C)` are exactly the elements of `R`, and
the proper column values `ζ_i` are exactly the elements of `C`.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing

variable (R C : Finset ℕ) (n : ℕ) (hR : R.card = n) (hC : C.card = n) (N : ℕ)
  (hN : ∀ x ∈ R, x < N) (hNpos : 0 < N) (hRpos : ∀ x ∈ R, 0 < x) (hCpos : ∀ y ∈ C, 0 < y)
  (hh : ∀ x, (R.filter (· ≤ x)).card ≤ (C.filter (· ≤ x)).card)

theorem flagProfile_row_mem (x : ℕ) :
    (∃ i : Fin n, (flagProfile R C n hR hC N hN hNpos hRpos hCpos hh).xi i.succ = (x : ℤ)) ↔
      x ∈ R := by
  rw [(flagProfile_lists R C n hR hC N hN hNpos hRpos hCpos hh).1]
  constructor
  · rintro ⟨i, hi⟩
    simp only [flagBetaPair, Fin.val_succ, Nat.succ_ne_zero, dite_false] at hi
    have := R.orderEmbOfFin_mem hR ⟨n - (i.val + 1), by omega⟩
    have h2 : ((R.orderEmbOfFin hR ⟨n - (i.val + 1), by omega⟩ : ℕ) : ℤ) = (x : ℤ) := hi
    have h3 : (R.orderEmbOfFin hR ⟨n - (i.val + 1), by omega⟩ : ℕ) = x := by exact_mod_cast h2
    rw [← h3]; exact this
  · intro hx
    have hmem : x ∈ Set.range (R.orderEmbOfFin hR) := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨t, ht⟩ := hmem
    refine ⟨⟨n - 1 - t.val, by have := t.isLt; omega⟩, ?_⟩
    simp only [flagBetaPair, Fin.val_succ, Nat.succ_ne_zero, dite_false]
    have e : (⟨n - (n - 1 - t.val + 1), by have := t.isLt; omega⟩ : Fin n) = t :=
      Fin.ext (by have := t.isLt; simp only; omega)
    rw [e, ht]

theorem flagProfile_col_mem (x : ℕ) (hx0 : 0 < x) :
    (∃ i : Fin n, (flagProfile R C n hR hC N hN hNpos hRpos hCpos hh).zeta i.castSucc = (x : ℤ)) ↔
      x ∈ C := by
  rw [(flagProfile_lists R C n hR hC N hN hNpos hRpos hCpos hh).2]
  constructor
  · rintro ⟨i, hi⟩
    have hne : (i.castSucc : Fin (n + 1)).val ≠ n := by simp only [Fin.val_castSucc]; have := i.isLt; omega
    have hne' : ¬ (i.val = n) := by have := i.isLt; omega
    simp only [flagBetaPair, Fin.val_castSucc, hne', dite_false] at hi
    have := C.orderEmbOfFin_mem hC ⟨n - 1 - i.val, by have := i.isLt; omega⟩
    have h3 : (C.orderEmbOfFin hC ⟨n - 1 - i.val, by have := i.isLt; omega⟩ : ℕ) = x := by
      exact_mod_cast hi
    rw [← h3]; exact this
  · intro hx
    have hmem : x ∈ Set.range (C.orderEmbOfFin hC) := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨t, ht⟩ := hmem
    refine ⟨⟨n - 1 - t.val, by have := t.isLt; omega⟩, ?_⟩
    have hne : (n - 1 - t.val) ≠ n := by have := t.isLt; omega
    simp only [flagBetaPair, Fin.val_castSucc, hne, dite_false]
    have e : (⟨n - 1 - (n - 1 - t.val), by have := t.isLt; omega⟩ : Fin n) = t :=
      Fin.ext (by have := t.isLt; simp only; omega)
    rw [e, ht]

end SkewRestorationBash
