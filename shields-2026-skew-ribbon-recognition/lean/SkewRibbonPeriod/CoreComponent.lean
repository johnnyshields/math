-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CoreComponent.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.OrdinaryDegree

/-!
# Terms of least ordinary degree fix the common betas

Supports `lem:core-class` in `shields-2026-skew-ribbon-period.tex` (`sec:charts`).

For beta lists `a`, `b` the permutation terms of the Jacobi-Trudi determinant of nonzero
value and of ordinary degree the number of rows minus the number of index-zero entries are exactly
those that send every row with a common beta to its own column.  Only the permutation
characterization is formalized; the identification of the resulting sum with the core determinant
and the positivity step are not.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative

open scoped Classical in
/-- A nonzero term of ordinary degree rows minus zero entries sends every zero entry's row to its
column. -/
theorem least_degree_term_fixes_common {ι : Type*} [Fintype ι] (a b : ι → ℤ)
    (σ : Equiv.Perm ι)
    (hne : ∏ j, complete (a j - b (σ j)) ≠ 0)
    (hdeg : (∑ i, if 0 < a i - b (σ i) then 1 else 0) + zeroEntries a b = Fintype.card ι) :
    ∀ i j, a i = b j → σ i = j := by
  classical
  have hnn : ∀ i, 0 ≤ a i - b (σ i) := fun i => by
    by_contra h
    exact hne (term_eq_zero a b σ (not_le.mp h))
  have hsplit : ∀ i, ((if 0 < a i - b (σ i) then 1 else 0) +
      if a i = b (σ i) then 1 else 0) = 1 := by
    intro i
    have := hnn i
    by_cases h : a i = b (σ i)
    · have h0 : ¬ 0 < a i - b (σ i) := by omega
      have h0' : ¬ b (σ i) < a i := by omega
      simp [h0', h]
    · have h0 : 0 < a i - b (σ i) := by omega
      have h0' : b (σ i) < a i := by omega
      have h0' : b (σ i) < a i := by omega
      simp [h0', h]
  have hsum : (∑ i, if 0 < a i - b (σ i) then 1 else 0) +
      (∑ i, if a i = b (σ i) then 1 else 0) = Fintype.card ι := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun i _ => hsplit i)]
    simp
  have hused : (∑ i : ι, if a i = b (σ i) then 1 else 0) = zeroEntries a b := by omega
  have hcard : (Finset.univ.filter fun i => a i = b (σ i)).card = zeroEntries a b := by
    rw [← hused, Finset.card_filter]
  unfold zeroEntries at hcard
  have hinj : Set.InjOn (fun i : ι => (i, σ i)) (Finset.univ.filter fun i => a i = b (σ i)) :=
    fun i _ j _ h => (Prod.mk.inj h).1
  have himg : (Finset.univ.filter fun i => a i = b (σ i)).image (fun i => (i, σ i)) =
      Finset.univ.filter fun p : ι × ι => a p.1 = b p.2 := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
      simpa using hi
    · rw [Finset.card_image_of_injOn hinj, hcard]
  intro i j hij
  have hmem : (i, j) ∈ Finset.univ.filter fun p : ι × ι => a p.1 = b p.2 := by simpa using hij
  rw [← himg] at hmem
  obtain ⟨i', hi', hp⟩ := Finset.mem_image.1 hmem
  have h1 : i' = i := (Prod.mk.inj hp).1
  have h2 : σ i' = j := (Prod.mk.inj hp).2
  rw [← h1]; exact h2

end SkewRibbonPeriod
