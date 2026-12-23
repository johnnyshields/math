/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# The head flags of the mate are the same at every live pin

At a live pin the two caps of the mate have the shape `(YU.erase 0, XU.erase a)` for the reading `τ`
with the smaller cap and `(insert u (YU.erase 0), XU)` for the other (`mixed_live_caps_at_pin`), where
`(XU, YU)` are the closed flags of the head components.  The caps do not depend on the pin, so two pins
give heads with the same columns in reading `τ` and the same rows in the other reading, and the same
area of every head fixes the remaining omitted row `a` and inserted column `u`
(`mixed_head_flags_unique`).  The area of a closed flag pair is `Σ X - Σ Y`.

Sorry-free.
-/

namespace SkewRestorationBash

/-- **The head flags of the mate agree at two live pins.**  `Cc σ`, `rc σ` are the columns and rows of
the cap of the reading `σ`; `Xh σ, Yh σ` and `Xh' σ, Yh' σ` the closed flags of the heads at the two
pins, each with `r + 1` rows and `r + 1` columns, the column `0` in `Yh`, and the same area `Σ X - Σ Y`
for every head. -/
theorem mixed_head_flags_unique {r : ℕ} (Cc rc Xh Yh Xh' Yh' : Bool → Finset ℕ)
    (hX : ∀ σ, (Xh σ).card = r + 1) (hY : ∀ σ, (Yh σ).card = r + 1)
    (hX' : ∀ σ, (Xh' σ).card = r + 1) (hY' : ∀ σ, (Yh' σ).card = r + 1)
    (h0 : ∀ σ, 0 ∈ Yh σ) (h0' : ∀ σ, 0 ∈ Yh' σ)
    (harea : ∀ σ, (∑ x ∈ Xh σ, (x : ℤ)) - ∑ y ∈ Yh σ, (y : ℤ) =
      (∑ x ∈ Xh' σ, (x : ℤ)) - ∑ y ∈ Yh' σ, (y : ℤ))
    (hcaps : ∃ τ : Bool,
      (Cc τ = (Yh τ).erase 0 ∧ ∃ a ∈ Xh τ, a ∉ rc τ ∧ rc τ = (Xh τ).erase a) ∧
      (∃ u, u ∉ Yh (!τ) ∧ Cc (!τ) = insert u ((Yh (!τ)).erase 0) ∧ rc (!τ) = Xh (!τ)))
    (hcaps' : ∃ τ : Bool,
      (Cc τ = (Yh' τ).erase 0 ∧ ∃ a ∈ Xh' τ, a ∉ rc τ ∧ rc τ = (Xh' τ).erase a) ∧
      (∃ u, u ∉ Yh' (!τ) ∧ Cc (!τ) = insert u ((Yh' (!τ)).erase 0) ∧ rc (!τ) = Xh' (!τ))) :
    ∀ σ, Xh σ = Xh' σ ∧ Yh σ = Yh' σ := by
  obtain ⟨τ, ⟨hc1, a, haX, hanr, hr1⟩, ⟨u, huY, hc2, hr2⟩⟩ := hcaps
  obtain ⟨τ', ⟨hc1', a', haX', hanr', hr1'⟩, ⟨u', huY', hc2', hr2'⟩⟩ := hcaps'
  -- the cardinalities of the caps decide the reading
  have hcard1 : (Cc τ).card = r := by
    rw [hc1, Finset.card_erase_of_mem (h0 τ), hY τ]; simp
  have hcard2 : (Cc (!τ)).card = r + 1 := by
    rw [hc2, Finset.card_insert_of_notMem (fun h => huY (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem (h0 (!τ)), hY (!τ)]; simp
  have hcard1' : (Cc τ').card = r := by
    rw [hc1', Finset.card_erase_of_mem (h0' τ'), hY' τ']; simp
  have hcard2' : (Cc (!τ')).card = r + 1 := by
    rw [hc2', Finset.card_insert_of_notMem (fun h => huY' (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem (h0' (!τ')), hY' (!τ')]; simp
  have hττ : τ' = τ := by
    by_contra hne
    have hn : τ' = !τ := by cases τ <;> cases τ' <;> simp_all
    rw [hn] at hcard1'
    omega
  subst hττ
  -- reading τ: same columns, the omitted row is fixed by the area
  have hY1 : Yh τ' = Yh' τ' := by
    have e1 : Yh τ' = insert 0 (Cc τ') := by
      rw [hc1, Finset.insert_erase (h0 τ')]
    have e2 : Yh' τ' = insert 0 (Cc τ') := by
      rw [hc1', Finset.insert_erase (h0' τ')]
    rw [e1, e2]
  have hX1 : Xh τ' = Xh' τ' := by
    have e1 : Xh τ' = insert a (rc τ') := by rw [hr1, Finset.insert_erase haX]
    have e2 : Xh' τ' = insert a' (rc τ') := by rw [hr1', Finset.insert_erase haX']
    have s1 : (∑ x ∈ Xh τ', (x : ℤ)) = a + ∑ x ∈ rc τ', (x : ℤ) := by
      rw [e1, Finset.sum_insert hanr]
    have s2 : (∑ x ∈ Xh' τ', (x : ℤ)) = a' + ∑ x ∈ rc τ', (x : ℤ) := by
      rw [e2, Finset.sum_insert hanr']
    have hA := harea τ'
    rw [s1, s2, hY1] at hA
    have : (a : ℤ) = a' := by linarith
    have : a = a' := by exact_mod_cast this
    rw [e1, e2, this]
  -- reading !τ: same rows, the inserted column is fixed by the area
  have hX2 : Xh (!τ') = Xh' (!τ') := hr2.symm.trans hr2'
  have hY2 : Yh (!τ') = Yh' (!τ') := by
    have huC : u ∈ Cc (!τ') := by rw [hc2]; exact Finset.mem_insert_self _ _
    have huC' : u' ∈ Cc (!τ') := by rw [hc2']; exact Finset.mem_insert_self _ _
    have e1 : Yh (!τ') = insert 0 ((Cc (!τ')).erase u) := by
      rw [hc2, Finset.erase_insert (fun h => huY (Finset.mem_of_mem_erase h)),
        Finset.insert_erase (h0 (!τ'))]
    have e2 : Yh' (!τ') = insert 0 ((Cc (!τ')).erase u') := by
      rw [hc2', Finset.erase_insert (fun h => huY' (Finset.mem_of_mem_erase h)),
        Finset.insert_erase (h0' (!τ'))]
    have n1 : 0 ∉ (Cc (!τ')).erase u := by
      rw [hc2, Finset.erase_insert (fun h => huY (Finset.mem_of_mem_erase h))]
      simp
    have n2 : 0 ∉ (Cc (!τ')).erase u' := by
      rw [hc2', Finset.erase_insert (fun h => huY' (Finset.mem_of_mem_erase h))]
      simp
    have s1 : (∑ y ∈ Yh (!τ'), (y : ℤ)) = ∑ y ∈ Cc (!τ'), (y : ℤ) - u := by
      rw [e1, Finset.sum_insert n1]
      have := Finset.sum_erase_add (Cc (!τ')) (fun y : ℕ => (y : ℤ)) huC
      simp only [Nat.cast_zero, zero_add]
      linarith
    have s2 : (∑ y ∈ Yh' (!τ'), (y : ℤ)) = ∑ y ∈ Cc (!τ'), (y : ℤ) - u' := by
      rw [e2, Finset.sum_insert n2]
      have := Finset.sum_erase_add (Cc (!τ')) (fun y : ℕ => (y : ℤ)) huC'
      simp only [Nat.cast_zero, zero_add]
      linarith
    have hA := harea (!τ')
    rw [hX2, s1, s2] at hA
    have : (u : ℤ) = u' := by linarith
    have : u = u' := by exact_mod_cast this
    rw [e1, e2, this]
  intro σ
  cases σ <;> cases τ' <;> simp_all
end SkewRestorationBash
