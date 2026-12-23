/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-ayb/lean/SkewRibbonAYB/ExcursionsCubic.lean (reused unchanged; supplies the common inner factor, the canonical lists and the classification)
import SkewRibbonAYB.ExcursionsCore

/-!
# Labeled orders of a triple and the cubic identity

Formalizes `shields-2026-skew-ribbon-ayb.tex`, section `sec:excursions`
(`lem:complementary-lengths`, the six labeled orders of a primitive triple behind `eq:cubic`).

For a triple `a : Fin 3 → ℕ` of positive parts with total `y`, the labeled count of its orderings
with all proper partial sums in `S` is a sum over `Equiv.Perm (Fin 3)` of a product of two cut
indicators, at the first part and at the complement of the last part.  Equality of the shifted
and unshifted counts of the multiset `{a₀, a₁, a₂}` therefore gives an identity between the six
ordered choices of a first and a last part.  Sorry-free.
-/

namespace SkewRibbonAYB

open SkewRibbonCoarsenings Finset

/-- The cut set of a window `[w, w + y]`: the proper offsets `s` with `w + s ∈ F`. -/
def shiftSet (F : Finset ℕ) (w y : ℕ) : Finset ℕ := (Finset.Ioo 0 y).filter (fun s => w + s ∈ F)

lemma isCutSet_shiftSet (F : Finset ℕ) (w y : ℕ) : IsCutSet y (shiftSet F w y) :=
  fun _ h => (Finset.mem_filter.mp h).1

lemma sum_take_pos {l : List ℕ} (hpos : ∀ a ∈ l, 0 < a) {j : ℕ} (hj : 0 < j) (hjl : j < l.length) :
    0 < (l.take j).sum := by
  obtain ⟨a, t, ht⟩ := List.exists_cons_of_length_pos (l := l.take j) (by simp; omega)
  have ha : a ∈ l := List.mem_of_mem_take (by rw [ht]; simp)
  rw [ht, List.sum_cons]
  have := hpos a ha
  omega

/-- The shifted count `D_M(w)` is the order count of the window cut set `shiftSet F w y`. -/
lemma shiftCount_eq_orderCount (F : Finset ℕ) (w y : ℕ) {M : Multiset ℕ}
    (hpos : ∀ a ∈ M, 0 < a) (hsum : M.sum = y) :
    shiftCount F w M = orderCount (shiftSet F w y) M := by
  classical
  unfold shiftCount orderCount
  change ((orders M).filter (OkAt F w)).card = ((orders M).filter (PartialSumsIn _)).card
  congr 1
  apply Finset.filter_congr
  intro l hl
  have hl' := hl
  rw [mem_orders] at hl'
  have hlpos : ∀ a ∈ l, 0 < a := fun a ha => hpos a (by rw [← hl']; exact ha)
  have hlsum : l.sum = y := by rw [← hsum, ← hl', Multiset.sum_coe]
  unfold OkAt PartialSumsIn shiftSet
  refine forall_congr' fun j => forall_congr' fun hj => forall_congr' fun hjl => ?_
  simp only [Finset.mem_filter, Finset.mem_Ioo]
  have h1 := sum_take_pos hlpos hj hjl
  have h2 := prefix_sum_lt hlpos hjl
  rw [hlsum] at h2
  constructor
  · intro h; exact ⟨⟨h1, h2⟩, h⟩
  · intro h; exact h.2

/-- The sum over the six orderings of a triple, as a function of the first and last position. -/
lemma perm3_sum (f : Fin 3 → Fin 3 → ℤ) :
    ∑ π : Equiv.Perm (Fin 3), f (π 0) (π 2) =
      f 0 1 + f 0 2 + f 1 0 + f 1 2 + f 2 0 + f 2 1 := by
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2,
        Equiv.swap 1 2 * Equiv.swap 0 1} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp [Equiv.swap_apply_def]
  ring

/-- The labeled count of a triple as a sum over its six orderings. -/
lemma K_three (S : Finset ℕ) (a : Fin 3 → ℕ) :
    (K S a : ℤ) = ∑ π : Equiv.Perm (Fin 3),
      (if a (π 0) ∈ S ∧ a (π 0) + a (π 1) ∈ S then (1 : ℤ) else 0) := by
  unfold K
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro π _
  have h1 : partialSum a π 1 = a (π 0) := by
    simp [partialSum, Finset.sum_filter]
  have h2 : partialSum a π 2 = a (π 0) + a (π 1) := by
    simp [partialSum, Finset.sum_filter, Fin.sum_univ_three]
  refine if_congr ?_ rfl rfl
  constructor
  · intro h
    exact ⟨h1 ▸ h 1 (by norm_num) (by norm_num), h2 ▸ h 2 (by norm_num) (by norm_num)⟩
  · rintro ⟨h3, h4⟩ j hj hj0
    interval_cases j
    · rw [h1]; exact h3
    · rw [h2]; exact h4

/-- The cut indicator at `n`, as a product, is the indicator of the conjunction. -/
lemma bit_mul_bit (F : Finset ℕ) (u v : ℕ) :
    bit F u * bit F v = if u ∈ F ∧ v ∈ F then (1 : ℤ) else 0 := by
  unfold bit
  by_cases h1 : u ∈ F <;> by_cases h2 : v ∈ F <;> simp [h1, h2]

/-- The window cut set contains the first part and the complement of the last part exactly when
the shifted cuts are present. -/
lemma shiftSet_pair (F : Finset ℕ) (w y : ℕ) (a : Fin 3 → ℕ) (ha : ∀ i, 0 < a i)
    (hsum : ∑ i, a i = y) (π : Equiv.Perm (Fin 3)) :
    (a (π 0) ∈ shiftSet F w y ∧ a (π 0) + a (π 1) ∈ shiftSet F w y) ↔
      (w + a (π 0) ∈ F ∧ w + (y - a (π 2)) ∈ F) := by
  have h3 : a (π 0) + a (π 1) + a (π 2) = y := by
    have := Equiv.sum_comp π a
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at this
    rw [← hsum, Fin.sum_univ_three]
    omega
  have p0 := ha (π 0)
  have p1 := ha (π 1)
  have p2 := ha (π 2)
  have e : a (π 0) + a (π 1) = y - a (π 2) := by omega
  unfold shiftSet
  simp only [Finset.mem_filter, Finset.mem_Ioo]
  rw [e]
  constructor
  · rintro ⟨⟨_, h⟩, ⟨_, h'⟩⟩; exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩; exact ⟨⟨⟨p0, by omega⟩, h⟩, ⟨⟨by omega, by omega⟩, h'⟩⟩

/-- Equality of the shifted and unshifted counts of a triple gives an identity over its six
orderings. -/
lemma shift_labeled_diff (F : Finset ℕ) (x y : ℕ) (hy : 0 < y) (a : Fin 3 → ℕ)
    (ha : ∀ i, 0 < a i) (hsum : ∑ i, a i = y)
    (hD : shiftCount F x (sortParts a) = shiftCount F 0 (sortParts a)) :
    ∑ π : Equiv.Perm (Fin 3),
      (bit F (x + a (π 0)) * bit F (x + (y - a (π 2))) -
        bit F (0 + a (π 0)) * bit F (0 + (y - a (π 2)))) = 0 := by
  have hpos : ∀ i ∈ sortParts a, 0 < i := by
    intro i hi
    unfold sortParts at hi
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hi
    exact ha j
  have hsM : (sortParts a).sum = y := by
    unfold sortParts
    rw [← hsum, Finset.sum_eq_multiset_sum]
  have hmult : ∀ w, K (shiftSet F w y) a = kappa (sortParts a) * shiftCount F w (sortParts a) := by
    intro w
    rw [labeled_count_eq hy (isCutSet_shiftSet F w y) a ha hsum,
      shiftCount_eq_orderCount F w y hpos hsM]
    congr 1
    exact mult_eq_orderCount hy (isCutSet_shiftSet F w y)
      ⟨sortParts a, fun {i} hi => hpos i hi, hsM⟩
  have hK : K (shiftSet F x y) a = K (shiftSet F 0 y) a := by
    rw [hmult, hmult, hD]
  have h := congrArg (fun n : ℕ => (n : ℤ)) hK
  simp only [K_three] at h
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro π _
  rw [bit_mul_bit, bit_mul_bit]
  simp only [if_congr (shiftSet_pair F _ y a ha hsum π) rfl rfl]

end SkewRibbonAYB
