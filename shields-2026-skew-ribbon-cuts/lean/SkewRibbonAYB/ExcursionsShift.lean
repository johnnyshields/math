/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-ayb/lean/SkewRibbonAYB/ExcursionsShift.lean (reused unchanged; supplies the common inner factor, the canonical lists and the classification)
import SkewRibbonAYB.ExcursionsPrim

/-!
# Indicators of orders, prefixes off the grid, and shifts by a period

Formalizes `shields-2026-skew-ribbon-ayb.tex`, section `sec:excursions`
(the bookkeeping of `lem:excursion-coefficient` and `lem:complementary-lengths`: counts of orders
as sums of indicators, proper prefixes of a primitive multiset avoid the grid `Tℤ`, and a shift of
the start by a multiple of the period does not change a count).

`indZ S w l` is the indicator that `OkAt S w l` holds, `bit S n` the indicator that `n ∈ S`, and
`PrefOff T l` says that no proper nonempty prefix of `l` has total divisible by `T`.  Sorry-free.
-/

namespace SkewRibbonAYB

open SkewRibbonCoarsenings Finset

open scoped Classical in
/-- The indicator that every proper partial sum of `l`, shifted by `w`, lies in `S`. -/
noncomputable def indZ (S : Finset ℕ) (w : ℕ) (l : List ℕ) : ℤ := if OkAt S w l then 1 else 0

open scoped Classical in
/-- The cut indicator of `n` in `S`. -/
noncomputable def bit (S : Finset ℕ) (n : ℕ) : ℤ := if n ∈ S then 1 else 0

lemma orderCount_eq_sum (S : Finset ℕ) (Q : Multiset ℕ) :
    (orderCount S Q : ℤ) = ∑ l ∈ orders Q, indZ S 0 l := by
  classical
  unfold orderCount indZ orders
  rw [partialSumsIn_eq_okAt, Finset.card_filter]
  push_cast
  rfl

lemma shiftCount_eq_sum (S : Finset ℕ) (w : ℕ) (M : Multiset ℕ) :
    (shiftCount S w M : ℤ) = ∑ l ∈ orders M, indZ S w l := by
  classical
  unfold shiftCount indZ
  rw [Finset.card_filter]
  push_cast
  rfl

lemma indZ_cons {S : Finset ℕ} {w a : ℕ} {l : List ℕ} (hl : l ≠ []) :
    indZ S w (a :: l) = bit S (w + a) * indZ S (w + a) l := by
  classical
  unfold indZ bit
  rw [okAt_cons]
  simp only [hl, false_or]
  by_cases h1 : w + a ∈ S <;> by_cases h2 : OkAt S (w + a) l <;> simp [h1, h2]

lemma indZ_append_singleton {S : Finset ℕ} {w a : ℕ} {l : List ℕ} (hl : l ≠ []) :
    indZ S w (l ++ [a]) = indZ S w l * bit S (w + l.sum) := by
  classical
  unfold indZ bit
  rw [okAt_append_singleton]
  simp only [hl, false_or]
  by_cases h1 : w + l.sum ∈ S <;> by_cases h2 : OkAt S w l <;> simp [h1, h2]

/-- Every part of a primitive multiset is off the grid. -/
lemma PrimitiveMod.not_dvd_of_mem {T : ℕ} {M : Multiset ℕ} (hM : PrimitiveMod T M) {a : ℕ}
    (ha : a ∈ M) : ¬ T ∣ a := by
  have h1 : ({a} : Multiset ℕ) ≤ M := Multiset.singleton_le.mpr ha
  have h2 : ({a} : Multiset ℕ) ≠ 0 := by simp
  have h3 : ({a} : Multiset ℕ) ≠ M := by
    intro h
    have := hM.2.1
    rw [← h] at this
    simp at this
  simpa using hM.2.2.2 _ h1 h2 h3

/-- A list is *off the grid* when none of its proper nonempty prefixes has total divisible by
`T`. -/
def PrefOff (T : ℕ) (l : List ℕ) : Prop :=
  ∀ j, 0 < j → j < l.length → ¬ T ∣ (l.take j).sum

/-- The proper prefixes of an order of a primitive multiset avoid the grid. -/
lemma prefOff_of_mem_orders {T : ℕ} {M : Multiset ℕ} (hM : PrimitiveMod T M) {m : List ℕ}
    (hm : m ∈ orders M) : PrefOff T m := by
  rw [mem_orders] at hm
  have hlen : m.length = Multiset.card M := by rw [← hm]; simp
  intro j hj hjl hT
  have hle : ((m.take j : List ℕ) : Multiset ℕ) ≤ M := by
    rw [← hm]; exact Multiset.coe_le.mpr (List.take_sublist j m).subperm
  have hne0 : ((m.take j : List ℕ) : Multiset ℕ) ≠ 0 := by
    intro h
    rw [Multiset.coe_eq_zero] at h
    have := congrArg List.length h
    rw [List.length_take, List.length_nil] at this
    omega
  have hneM : ((m.take j : List ℕ) : Multiset ℕ) ≠ M := by
    intro h
    have := congrArg Multiset.card h
    rw [Multiset.coe_card, List.length_take] at this
    omega
  rw [← Multiset.sum_coe] at hT
  exact hM.2.2.2 _ hle hne0 hneM hT

lemma length_of_mem_orders {M : Multiset ℕ} {m : List ℕ} (hm : m ∈ orders M) :
    m.length = Multiset.card M := by
  rw [mem_orders] at hm
  rw [← hm]; simp

lemma sum_of_mem_orders {M : Multiset ℕ} {m : List ℕ} (hm : m ∈ orders M) : m.sum = M.sum := by
  rw [mem_orders] at hm
  rw [← hm, Multiset.sum_coe]

lemma mem_of_mem_orders {M : Multiset ℕ} {m : List ℕ} (hm : m ∈ orders M) {a : ℕ} (ha : a ∈ m) :
    a ∈ M := by
  rw [mem_orders] at hm
  rw [← hm]; exact ha

/-- A proper prefix of a list of positive parts has total strictly below the total. -/
lemma prefix_sum_lt {l : List ℕ} (hpos : ∀ a ∈ l, 0 < a) {j : ℕ} (hj : j < l.length) :
    (l.take j).sum < l.sum := by
  have h1 : l.sum = (l.take j).sum + (l.drop j).sum := by
    rw [← List.sum_append, List.take_append_drop]
  have h2 : 0 < (l.drop j).sum := by
    obtain ⟨a, t, ht⟩ := List.exists_cons_of_length_pos (l := l.drop j) (by simp; omega)
    have ha : a ∈ l := List.mem_of_mem_drop (by rw [ht]; simp)
    rw [ht, List.sum_cons]
    have := hpos a ha
    omega
  omega

end SkewRibbonAYB
