-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/Ribbon.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/Ribbon.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/Ribbon.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Saturation.Coarsening

/-!
# The ribbon coarsening polynomial

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), the ribbon coarsening expansion used in
`eq:vertex-mask`.

For a set `C` of cut positions and an area `N`, `ribQ C N` is the signed sum over the subsets
`K` of the cuts of `C` lying in `(0, N)` of `(-1)^|K|` times the product of the complete
generators `H_len` over the blocks of the composition of `N` cut at `K`.  It satisfies the
last-cut recursion `Q(N) = H_N - ∑_{j ∈ C, 0 < j < N} H_{N-j} Q(j)`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative Finset

/-- The product of `H_len` over the blocks of `N` cut at `K`. -/
noncomputable def ribMon (N : ℕ) (K : Finset ℕ) : CompleteRing :=
  (((cutList K N).zip (cutList K N).tail).map fun p => complete ((p.1 : ℤ) - p.2)).prod

/-- The ribbon coarsening polynomial of area `N` with cut set `C`. -/
noncomputable def ribQ (C : Finset ℕ) (N : ℕ) : CompleteRing :=
  ∑ K ∈ ((Ioo 0 N).filter (· ∈ C)).powerset, (-1 : CompleteRing) ^ K.card * ribMon N K

theorem ribMon_insert (N i : ℕ) (K : Finset ℕ) (hK : ∀ k ∈ K, k < i) :
    ribMon N (insert i K) = complete ((N : ℤ) - i) * ribMon i K := by
  have hi : i ∉ K := fun h => lt_irrefl _ (hK i h)
  unfold ribMon cutList
  rw [Finset.sort_insert (r := (· ≥ ·)) (fun b hb => (hK b hb).le) hi]
  simp only [List.cons_append, List.tail_cons, List.zip_cons_cons, List.map_cons, List.prod_cons]

theorem ribMon_empty (N : ℕ) : ribMon N ∅ = complete N := by
  simp [ribMon, cutList]

theorem sum_powerset_max {M : Type*} [AddCommMonoid M] (f : Finset ℕ → M) (S : Finset ℕ) :
    ∑ K ∈ S.powerset, f K =
      f ∅ + ∑ j ∈ S, ∑ K ∈ (S.filter (· < j)).powerset, f (insert j K) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl _ (hlt a h)
    rw [Finset.sum_powerset_insert ha, ih, Finset.sum_insert ha, add_assoc]
    congr 1
    rw [add_comm]
    congr 1
    · have : (insert a s).filter (· < a) = s := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨h | h, h2⟩
          · omega
          · exact h
        · intro h; exact ⟨Or.inr h, hlt x h⟩
      rw [this]
    · apply Finset.sum_congr rfl
      intro j hj
      have : (insert a s).filter (· < j) = s.filter (· < j) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨h | h, h2⟩
          · have := hlt j hj; omega
          · exact ⟨h, h2⟩
        · rintro ⟨h, h2⟩; exact ⟨Or.inr h, h2⟩
      rw [this]

theorem ribQ_zero (C : Finset ℕ) : ribQ C 0 = 1 := by
  simp [ribQ, ribMon, cutList]

/-- **Last-cut recursion.** -/
theorem ribQ_succ (C : Finset ℕ) {N : ℕ} (hN : 1 ≤ N) :
    ribQ C N = complete N -
      ∑ j ∈ (Ioo 0 N).filter (· ∈ C), complete ((N : ℤ) - j) * ribQ C j := by
  unfold ribQ
  rw [sum_powerset_max, ribMon_empty]
  simp only [Finset.card_empty, pow_zero, one_mul]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_filter, Finset.mem_Ioo] at hj
  have hf : ((Ioo 0 N).filter (· ∈ C)).filter (· < j) = (Ioo 0 j).filter (· ∈ C) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Ioo]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨⟨h1, h4⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨h1, by omega⟩, h3⟩, h2⟩
  rw [hf, Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro K hK
  rw [Finset.mem_powerset] at hK
  have hlt : ∀ k ∈ K, k < j := fun k hk => (Finset.mem_Ioo.mp (Finset.mem_filter.mp (hK hk)).1).2
  have hnot : j ∉ K := fun h => lt_irrefl _ (hlt j h)
  rw [Finset.card_insert_of_notMem hnot, ribMon_insert N j K hlt, pow_succ]
  ring

end SkewRibbonPeriod
