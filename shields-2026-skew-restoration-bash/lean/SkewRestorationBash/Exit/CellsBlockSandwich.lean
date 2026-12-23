/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsThreeBand

/-!
# Block extraction of a sandwich

With the positions labelled by blocks `b`, a block lower triangular `P` (`P x z = 0` when
`b x < b z`) and a pattern `H` that sends the blocks from `s` up into block `0`, the block `(s, 0)`
of `P H P` is the product of the diagonal block of `P` at `s`, the restricted pattern, and the
diagonal block of `P` at `0`.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

/-- Entry of a sandwich at a block row `s`: only the diagonal block of the left factor and the
pattern's image in block `0` contribute.  The pattern need only send blocks from `s` up, and send
block `s` itself into block `0`: its entries from later blocks are killed by `P`. -/
theorem block_sandwich_single {K : Type*} [CommRing K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → ℕ) (P H : Matrix ι ι K) (s : ℕ)
    (hP : ∀ x z, b x < b z → P x z = 0)
    (hH : ∀ z w, H z w ≠ 0 → s ≤ b z ∧ (b z = s → b w = 0)) (x y : ι) (hx : b x = s) :
    (P * H * P) x y =
      ∑ z ∈ Finset.univ.filter (fun z => b z = s), ∑ w ∈ Finset.univ.filter (fun w => b w = 0),
        P x z * H z w * P w y := by
  classical
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.sum_filter_of_ne]
  · refine Finset.sum_congr rfl fun z hz => ?_
    rw [Finset.sum_filter_of_ne]
    intro w _ hne
    have hHzw : H z w ≠ 0 := by
      intro h; apply hne; simp [h]
    have hPxz : P x z ≠ 0 := by
      intro h; apply hne; simp [h]
    have h1 := (hH z w hHzw).1
    have h2 : ¬ b x < b z := fun hlt => hPxz (hP x z hlt)
    exact (hH z w hHzw).2 (by omega)
  · intro z _ hne
    have : ∃ w, P x z * H z w * P w y ≠ 0 := by
      by_contra hno
      push Not at hno
      apply hne
      exact Finset.sum_eq_zero fun w _ => hno w
    obtain ⟨w, hw⟩ := this
    have hHzw : H z w ≠ 0 := by
      intro h; apply hw; simp [h]
    have hPxz : P x z ≠ 0 := by
      intro h; apply hw; simp [h]
    have h1 := (hH z w hHzw).1
    have h2 : ¬ b x < b z := fun hlt => hPxz (hP x z hlt)
    omega

/-- Entry of the mixed sandwich `P H_a P H_b P` at block row `α + β`: the surviving paths run
from block `α + β` through block `β` (twice) to block `0`.  The patterns raise the block label
by at least `α` and `β` respectively. -/
theorem block_sandwich_mixed {K : Type*} [CommRing K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → ℕ) (P Ha Hb : Matrix ι ι K) (α β : ℕ)
    (hP : ∀ x z, b x < b z → P x z = 0)
    (hHa : ∀ z w, Ha z w ≠ 0 → b w + α ≤ b z)
    (hHb : ∀ z w, Hb z w ≠ 0 → b w + β ≤ b z) (x y : ι) (hx : b x = α + β) :
    (P * Ha * P * Hb * P) x y =
      ∑ z1 ∈ Finset.univ.filter (fun z => b z = α + β),
        ∑ z2 ∈ Finset.univ.filter (fun z => b z = β),
          ∑ z3 ∈ Finset.univ.filter (fun z => b z = β),
            ∑ z4 ∈ Finset.univ.filter (fun z => b z = 0),
              P x z1 * Ha z1 z2 * P z2 z3 * Hb z3 z4 * P z4 y := by
  classical
  have hterm : ∀ z1 z2 z3 z4 : ι, P x z1 * Ha z1 z2 * P z2 z3 * Hb z3 z4 * P z4 y ≠ 0 →
      b z1 = α + β ∧ b z2 = β ∧ b z3 = β ∧ b z4 = 0 := by
    intro z1 z2 z3 z4 hne
    have hPxz1 : P x z1 ≠ 0 := fun h => hne (by simp [h])
    have hHa' : Ha z1 z2 ≠ 0 := fun h => hne (by simp [h])
    have hP23 : P z2 z3 ≠ 0 := fun h => hne (by simp [h])
    have hHb' : Hb z3 z4 ≠ 0 := fun h => hne (by simp [h])
    have h1 : ¬ b x < b z1 := fun hlt => hPxz1 (hP x z1 hlt)
    have h2 : ¬ b z2 < b z3 := fun hlt => hP23 (hP z2 z3 hlt)
    have h3 := hHa z1 z2 hHa'
    have h4 := hHb z3 z4 hHb'
    omega
  simp only [Matrix.mul_apply, Finset.sum_mul]
  set F : ι → ι → ι → ι → K := fun z1 z2 z3 z4 =>
    P x z1 * Ha z1 z2 * P z2 z3 * Hb z3 z4 * P z4 y with hF
  have e1 : ∑ z4, ∑ z3, ∑ z2, ∑ z1, F z1 z2 z3 z4 = ∑ z1, ∑ z2, ∑ z3, ∑ z4, F z1 z2 z3 z4 := by
    calc ∑ z4, ∑ z3, ∑ z2, ∑ z1, F z1 z2 z3 z4
        = ∑ z4, ∑ z3, ∑ z1, ∑ z2, F z1 z2 z3 z4 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ z4, ∑ z1, ∑ z3, ∑ z2, F z1 z2 z3 z4 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ z1, ∑ z4, ∑ z3, ∑ z2, F z1 z2 z3 z4 := Finset.sum_comm
      _ = ∑ z1, ∑ z4, ∑ z2, ∑ z3, F z1 z2 z3 z4 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ z1, ∑ z2, ∑ z4, ∑ z3, F z1 z2 z3 z4 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ z1, ∑ z2, ∑ z3, ∑ z4, F z1 z2 z3 z4 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  show _ = ∑ z1 ∈ Finset.univ.filter (fun z => b z = α + β),
      ∑ z2 ∈ Finset.univ.filter (fun z => b z = β),
        ∑ z3 ∈ Finset.univ.filter (fun z => b z = β),
          ∑ z4 ∈ Finset.univ.filter (fun z => b z = 0), F z1 z2 z3 z4
  rw [e1]
  symm
  rw [Finset.sum_filter_of_ne]
  · refine Finset.sum_congr rfl fun z1 _ => ?_
    rw [Finset.sum_filter_of_ne]
    · refine Finset.sum_congr rfl fun z2 _ => ?_
      rw [Finset.sum_filter_of_ne]
      · refine Finset.sum_congr rfl fun z3 _ => ?_
        rw [Finset.sum_filter_of_ne]
        intro z4 _ hne
        exact (hterm z1 z2 z3 z4 hne).2.2.2
      · intro z3 _ hne
        obtain ⟨z4, _, hz4⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        exact (hterm z1 z2 z3 z4 hz4).2.2.1
    · intro z2 _ hne
      obtain ⟨z3, _, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      obtain ⟨z4, _, hz4⟩ := Finset.exists_ne_zero_of_sum_ne_zero h3
      exact (hterm z1 z2 z3 z4 hz4).2.1
  · intro z1 _ hne
    obtain ⟨z2, _, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨z3, _, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
    obtain ⟨z4, _, hz4⟩ := Finset.exists_ne_zero_of_sum_ne_zero h3
    exact (hterm z1 z2 z3 z4 hz4).1

/-- The mixed symbol at block row `α + β` is the sum of the two ordered block paths. -/
theorem block_mixed_symbol {K : Type*} [CommRing K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → ℕ) (P Hu Ht : Matrix ι ι K) (α β : ℕ)
    (hP : ∀ x z, b x < b z → P x z = 0)
    (hHu : ∀ z w, Hu z w ≠ 0 → b w + α ≤ b z)
    (hHt : ∀ z w, Ht z w ≠ 0 → b w + β ≤ b z) (x y : ι) (hx : b x = α + β) :
    (P * Hu * P * Ht * P + P * Ht * P * Hu * P) x y =
      (∑ z1 ∈ Finset.univ.filter (fun z => b z = α + β),
        ∑ z2 ∈ Finset.univ.filter (fun z => b z = β),
          ∑ z3 ∈ Finset.univ.filter (fun z => b z = β),
            ∑ z4 ∈ Finset.univ.filter (fun z => b z = 0),
              P x z1 * Hu z1 z2 * P z2 z3 * Ht z3 z4 * P z4 y) +
      ∑ z1 ∈ Finset.univ.filter (fun z => b z = β + α),
        ∑ z2 ∈ Finset.univ.filter (fun z => b z = α),
          ∑ z3 ∈ Finset.univ.filter (fun z => b z = α),
            ∑ z4 ∈ Finset.univ.filter (fun z => b z = 0),
              P x z1 * Ht z1 z2 * P z2 z3 * Hu z3 z4 * P z4 y := by
  rw [Matrix.add_apply, block_sandwich_mixed b P Hu Ht α β hP hHu hHt x y hx,
    block_sandwich_mixed b P Ht Hu β α hP hHt hHu x y (by omega)]

end SkewRestorationBash
