/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/ConjBeta.lean (prime occurrences)
import SkewRestorationClock.Operators.ConjCount
import SkewGluing.Profile

/-!
# The beta lists of the conjugate diagram

For the beta sets `A` (columns) and `B` (rows) of a connected diagram of span `m`, the sorted
complements `[0, m] \ B` (as `ζ'`) and `[0, m] \ A` (as `ξ'`) are the beta lists of the conjugate
diagram: `conjBetaPair` is the `BetaPair` of these lists.  The hypotheses are the counting forms of
`ζ_i ≤ ξ_{i+1}` (`h2`; `ζ_i < ξ_i` follows) with `0 ∈ A`, `0 ∉ B`, `m ∈ B`, `m ∉ A`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Finset SkewGluing

theorem cntGe_le {m : ℕ} {S : Finset ℕ} (hS : S ⊆ range (m + 1)) (t : ℕ) :
    cntGe S t ≤ m + 1 - t := by
  unfold cntGe
  have : (S.filter fun x => t ≤ x) ⊆ Finset.Ico t (m + 1) := fun x hx => by
    simp only [mem_filter, mem_Ico] at hx ⊢
    have := mem_range.mp (hS hx.1); omega
  have := Finset.card_le_card this
  rwa [Nat.card_Ico] at this

/-- **The conjugate beta pair.** -/
noncomputable def conjBetaPair {m n' : ℕ} {A B : Finset ℕ} (hA : A ⊆ range (m + 1))
    (hB : B ⊆ range (m + 1)) (h0A : 0 ∈ A) (h0B : 0 ∉ B) (hmB : m ∈ B) (hmA : m ∉ A)
    (h2 : ∀ t, 1 ≤ t → t ≤ m → cntGe A t + 1 ≤ cntGe B t)
    (hcA : (range (m + 1) \ A).card = n' + 1) (hcB : (range (m + 1) \ B).card = n' + 1) :
    Profile.BetaPair n' where
  xi j := (decEnum (range (m + 1) \ A) hcA j : ℤ)
  zeta j := (decEnum (range (m + 1) \ B) hcB j : ℤ)
  xi_strictAnti i j hij := by
    have := decEnum_strictAnti _ hcA hij
    show ((decEnum _ hcA j : ℕ) : ℤ) < (decEnum _ hcA i : ℕ)
    exact_mod_cast this
  zeta_strictAnti i j hij := by
    have := decEnum_strictAnti _ hcB hij
    show ((decEnum _ hcB j : ℕ) : ℤ) < (decEnum _ hcB i : ℕ)
    exact_mod_cast this
  zeta_last := by
    have h0 : (0 : ℕ) ∈ range (m + 1) \ B := by simp [h0B]
    obtain ⟨j, hj⟩ := exists_decEnum _ hcB h0
    have := (decEnum_strictAnti _ hcB).antitone (Fin.le_last j)
    have : decEnum (range (m + 1) \ B) hcB (Fin.last n') = 0 := by omega
    simp [this]
  zeta_le_xi_succ j := by
    set Ac := range (m + 1) \ A
    set Bc := range (m + 1) \ B
    have hzm : decEnum Bc hcB j.castSucc ∈ range (m + 1) :=
      (mem_sdiff.mp (decEnum_mem _ hcB _)).1
    have hlast : decEnum Bc hcB (Fin.last n') = 0 := by
      have h0 : (0 : ℕ) ∈ Bc := by simp [Bc, h0B]
      obtain ⟨i, hi⟩ := exists_decEnum _ hcB h0
      have := (decEnum_strictAnti _ hcB).antitone (Fin.le_last i)
      omega
    have hpos : 1 ≤ decEnum Bc hcB j.castSucc := by
      have := decEnum_strictAnti _ hcB (Fin.castSucc_lt_last j)
      omega
    set t := decEnum Bc hcB j.castSucc with ht
    have htm : t ≤ m := by have := mem_range.mp hzm; omega
    have hj : (j.castSucc : Fin (n' + 1)).val < cntGe Bc t :=
      (le_decEnum_iff Bc hcB t _).mp le_rfl
    simp only [Fin.val_castSucc] at hj
    have e1 : cntGe Bc t = (m + 1 - t) - cntGe B t := cntGe_compl hB (by omega)
    have e2 : cntGe Ac t = (m + 1 - t) - cntGe A t := cntGe_compl hA (by omega)
    have hbA := cntGe_le hA t
    have hbB := cntGe_le hB t
    have := h2 t hpos htm
    have : j.succ.val < cntGe Ac t := by simp only [Fin.val_succ]; omega
    have := (le_decEnum_iff Ac hcA t j.succ).mpr this
    exact_mod_cast this
  xi_last_pos := by
    have hmem := decEnum_mem (range (m + 1) \ A) hcA (Fin.last n')
    have : decEnum (range (m + 1) \ A) hcA (Fin.last n') ≠ 0 := by
      intro h0; rw [h0] at hmem; simp [h0A] at hmem
    have : 0 < decEnum (range (m + 1) \ A) hcA (Fin.last n') := Nat.pos_of_ne_zero this
    exact_mod_cast this

end SkewRestorationClock.Operators
