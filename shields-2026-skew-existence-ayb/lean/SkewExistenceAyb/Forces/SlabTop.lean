/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.HeadSolves

/-!
# The top functional on a word

When the word carries the same labels on the head window and on the initial window past offset
`T`, the slab mask there meets the containments of `slab_of_window`, so the top functional of
`lem:whole-force` vanishes for the column differences of the word.

* `slab_containments`: the two containments for the following slab.
* `columnDifference`: `c_y = [C]_{G+y,G+c} - [C]_{y,c}` on the window.
* `top_of_word`: the top functional for these differences.

That the labels of the two windows agree past `T` (`eq:force-turn` and the common slab), the rows
of the levels, and that the unit continues along the gaps are hypotheses.
-/

namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
open PowerSeries (coeff)

variable {A : Diagram} {N G n m T : ℕ} (hA : IsConnectedSkew A) (hN : span A = N)

/-- **The following slab is contained as required.**  If the word has the same labels at `G + T +
x` and at `T + x`, the inputs of the two windows at `T + x` are inputs of the slab at `G + T`, and
its tests are tests of both windows. -/
theorem slab_containments (fits : T + m ≤ n)
    (sameY : ∀ x ≤ m, (G + T + x ∈ boundaryY A ↔ T + x ∈ boundaryY A))
    (sameX : ∀ x ≤ m, (G + T + x ∈ boundaryX A ↔ T + x ∈ boundaryX A)) :
    (∀ x : Fin (m + 1), ∀ s ∈ gapS A G n ∪ initialS A n, s.val = T + x.val →
        x ∈ gapS A (G + T) m) ∧
      ∀ p ∈ gapP A (G + T) m, ∃ q ∈ gapP A G n ∩ gapP A 0 n, q.val = T + p.val := by
  refine ⟨fun x s hs e => ?_, fun p hp => ?_⟩
  · have xm := x.isLt
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rcases mem_union.1 hs with h | h
    · have := (mem_filter.1 h).2
      rwa [e, ← Nat.add_assoc] at this
    · have := (mem_filter.1 h).2.1
      rw [e] at this
      exact (sameY x.val (by omega)).2 this
  · have pm := p.isLt
    have h := (mem_filter.1 hp).2
    refine ⟨⟨T + p.val, by omega⟩, mem_inter.2 ⟨?_, ?_⟩, rfl⟩
    · refine mem_filter.2 ⟨mem_univ _, ?_⟩
      change G + (T + p.val) ∈ boundaryX A
      rwa [← Nat.add_assoc]
    · refine mem_filter.2 ⟨mem_univ _, ?_⟩
      change 0 + (T + p.val) ∈ boundaryX A
      rw [zero_add]
      exact (sameX p.val (by omega)).1 h

/-- The column difference `c_y` of the head window against the initial one, zero past the
window. -/
noncomputable def columnDifference (G n : ℕ) (col : Fin (n + 1)) (y : ℕ) : HField :=
  if y ≤ n then kernelEntry hA hN (G + y) (G + col.val) - kernelEntry hA hN y col.val else 0

/-- **The top functional on a word.**  The level `h` sits at the row `row h`, with date
`T - row h`; `k` is the top level with the least row, and `c_y` vanishes below it. -/
theorem top_of_word (G0 : 0 < G) (cut₀ : IsCut A (G - 1)) (cut₁ : IsCut A (G + n))
    (h : G + n < N) (cut : IsCut A n) (col : Fin (n + 1)) (fits : T + m ≤ n)
    (slab₀ : IsCut A (G + T - 1)) (slab₁ : IsCut A (G + T + m)) (T0 : 0 < T)
    (sameY : ∀ x ≤ m, (G + T + x ∈ boundaryY A ↔ T + x ∈ boundaryY A))
    (sameX : ∀ x ≤ m, (G + T + x ∈ boundaryX A ↔ T + x ∈ boundaryX A))
    (s : Finset ℕ) (row : ℕ → ℕ) (k : ℕ) (ks : k ∈ s)
    (rows : ∀ i ∈ s, row k ≤ row i ∧ row i < T) (inj : Set.InjOn row s)
    (cT : columnDifference hA hN G n col T ≠ 0)
    (ck : columnDifference hA hN G n col (row k) ≠ 0)
    (least : ∀ y < row k, columnDifference hA hN G n col y = 0)
    (chain : ∀ y, row k ≤ y → y < T → (∀ i ∈ s, row i ≠ y) →
      columnDifference hA hN G n col y = 0)
    (gap : ℕ → WeakMask m)
    (suppg : ∀ i ∈ s, ∀ x : Fin (m + 1), x ∉ (gap i).S → coeff (T - row i + x.val) (uS hA) = 0)
    (testg : ∀ i ∈ s, ∀ p ∈ (gap i).P, coeff (T - row i + p.val) (hS * uS hA) = 0)
    (w : Fin (m + 1)) :
    ∑ i ∈ s, columnDifference hA hN G n col (row i) / columnDifference hA hN G n col (row k)
      * ∑ l : Fin (m + 1),
        ((gap i).stopPostRow (uS hA) w
            (columnDifference hA hN G n col (T + w.val) / columnDifference hA hN G n col T) l
          - (gapMask hA (s := G + T) (by omega) slab₀ slab₁).stopPostRow (uS hA) w
            (columnDifference hA hN G n col (T + w.val) / columnDifference hA hN G n col T) l)
          * postForce (uS hA) (T - row i) l.val = 0 := by
  set c : ℕ → HField := columnDifference hA hN G n col with hc
  set a₀ := row k with ha₀
  set Θ : PowerSeries HField := PowerSeries.mk fun t => c (a₀ + t) / c a₀ with hΘ
  set C : PowerSeries HField := PowerSeries.mk c with hCd
  have split : C = PowerSeries.C (c a₀) * PowerSeries.X ^ a₀ * Θ := by
    ext t
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', hCd,
      PowerSeries.coeff_mk]
    split_ifs with ht
    · rw [hΘ, PowerSeries.coeff_mk, Nat.add_sub_cancel' ht, mul_div_cancel₀ _ ck]
    · rw [least t (by omega), mul_zero]
  have agree : ∀ y : Fin (n + 1), coeff y.val C
      = kernelEntry hA hN (G + y.val) (G + col.val) - kernelEntry hA hN y.val col.val := by
    intro y
    have := y.isLt
    rw [hCd, PowerSeries.coeff_mk, hc, columnDifference, ite_eq_left (by omega)]
  obtain ⟨d, hd, huC⟩ := column_differences hA hN G0 cut₀ cut₁ h cut col C agree
  obtain ⟨inputs, tests⟩ := slab_containments (A := A) (G := G) fits sameY sameX
  have a₀T : a₀ ≤ T := (rows k ks).2.le
  obtain ⟨supp, test⟩ := slab_of_window hd (uS hA) Θ C (c a₀) ck split huC a₀T fits
    (gapMask hA (s := G + T) (by omega) slab₀ slab₁) inputs tests
  have u0 : coeff 0 (uS hA) = 1 := by
    rw [uS, PowerSeries.coeff_mk, uA_zero]
  exact top_of_columns s c row T k ks rows inj cT ck chain (uS hA) u0 _ gap supp test
    suppg testg w

end SkewExistenceAyb.Forces
