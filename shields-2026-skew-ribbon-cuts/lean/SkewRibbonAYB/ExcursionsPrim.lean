/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-ayb/lean/SkewRibbonAYB/ExcursionsPrim.lean (reused unchanged; supplies the common inner factor, the canonical lists and the classification)
import SkewRibbonAYB.ExcursionsLists

/-!
# Primitive multisets and the segments of an order

Formalizes `shields-2026-skew-ribbon-ayb.tex`, section `sec:excursions`
(the bookkeeping of `lem:excursion-coefficient`: in an order of `M ⊎ Z` with `M` primitive modulo
`T`, a proper prefix with total divisible by `T` contains no part of `M` or all of them).
Sorry-free.
-/

namespace SkewRibbonAYB

open SkewRibbonCoarsenings Finset

/-- A sub-multiset of `Z ⊎ M` whose total is divisible by `T`, where `M` is primitive modulo `T`
and every element of `Z` is a multiple of `T` outside `M`, lies in `Z` or contains `M`. -/
theorem prim_split {T : ℕ} {M Z : Multiset ℕ} (hM : PrimitiveMod T M) (hZ : ∀ z ∈ Z, T ∣ z)
    (hZM : ∀ z ∈ Z, z ∉ M) {R : Multiset ℕ} (hR : R ≤ Z + M) (hT : T ∣ R.sum) :
    R ≤ Z ∨ M ≤ R := by
  have hsplit : R.filter (· ∈ M) + R.filter (· ∉ M) = R := Multiset.filter_add_not _ _
  have hZf : Z.filter (· ∈ M) = 0 := by
    rw [Multiset.filter_eq_nil]; exact fun z hz hm => hZM z hz hm
  have hMf : M.filter (· ∉ M) = 0 := by
    rw [Multiset.filter_eq_nil]; exact fun z hz hm => hm hz
  have h1 : R.filter (· ∈ M) ≤ M := by
    have := Multiset.filter_le_filter (· ∈ M) hR
    rw [Multiset.filter_add, hZf, zero_add, Multiset.filter_eq_self.mpr (fun a ha => ha)] at this
    exact this
  have h2 : R.filter (· ∉ M) ≤ Z := by
    have := Multiset.filter_le_filter (· ∉ M) hR
    rw [Multiset.filter_add, hMf, add_zero, Multiset.filter_eq_self.mpr (fun a ha => hZM a ha)]
      at this
    exact this
  have h3 : T ∣ (R.filter (· ∉ M)).sum :=
    Multiset.dvd_sum fun a ha => hZ a (Multiset.mem_of_le h2 ha)
  have h4 : T ∣ (R.filter (· ∈ M)).sum := by
    have := hT
    rw [← hsplit, Multiset.sum_add] at this
    exact (Nat.dvd_add_left h3).mp this
  by_cases h0 : R.filter (· ∈ M) = 0
  · left
    rw [h0, zero_add] at hsplit
    rw [← hsplit]; exact h2
  · right
    by_cases hfull : R.filter (· ∈ M) = M
    · rw [← hfull]; exact Multiset.filter_le _ _
    · exact absurd h4 (hM.2.2.2 _ h1 h0 hfull)

end SkewRibbonAYB
