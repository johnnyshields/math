/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.DescLoad.PriorForceTurnTransport

/-! # A two-level true-date force sum

The two genuine measured rows are `col` and `col-R`; their force dates are
`n` and `R+n` respectively. No one-level `col-R` chain is substituted. -/

namespace SkewExistenceAyb.DescLoad

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.ForceInputs SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.Forces
open PowerSeries (coeff)

variable {A : Diagram} {N G C n M R : ℕ}

/-- The smallest two-level force-functional, from one actual fitted physical column.
The date `n` term carries the measured nonzero ratio `c_col / c_(col-R)`. -/
theorem two_level_fitted_force (hA : IsConnectedSkew A) (hN : span A = N)
    (head : CutGap A G C) (initial : IsCut A C) (col : Fin (C + 1))
    (n0 : 0 < n) (R0 : 0 < R) (Rc : R ≤ col.val)
    (gap₀ : CutGap A n M) (gap₁ : CutGap A (R + n) M)
    (slab : CutGap A (G + (col.val + n)) M) (fits : col.val + n + M ≤ C)
    (sameY : ∀ x ≤ M, (G + (col.val + n) + x ∈ boundaryY A ↔
      col.val + n + x ∈ boundaryY A))
    (sameX : ∀ x ≤ M, (G + (col.val + n) + x ∈ boundaryX A ↔
      col.val + n + x ∈ boundaryX A))
    (post : columnDifference hA hN G C col (col.val + n) ≠ 0)
    (lead₁ : columnDifference hA hN G C col (col.val - R) ≠ 0)
    (least : ∀ y < col.val - R, columnDifference hA hN G C col y = 0)
    (chain : ∀ y, col.val - R ≤ y → y < col.val + n → y ≠ col.val → y ≠ col.val - R →
      columnDifference hA hN G C col y = 0)
    (w : Fin (M + 1))
    (measured : columnDifference hA hN G C col (col.val + n + w.val) = 0) :
    (columnDifference hA hN G C col col.val /
      columnDifference hA hN G C col (col.val - R)) *
      (∑ l, ((gap₀.mask hA).stopPostRow (uS hA) w 0 l -
        (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) n l.val) +
      (∑ l, ((gap₁.mask hA).stopPostRow (uS hA) w 0 l -
        (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) (R + n) l.val) = 0 := by
  let rem : ℕ → ℕ := fun i => if i = 0 then 0 else R
  have rem0 : rem 0 = 0 := by simp [rem]
  have rem1 : rem 1 = R := by simp [rem]
  have bounds : ∀ i ∈ Icc 0 1, rem i ≤ col.val := by
    intro i hi
    simp only [rem]
    split_ifs <;> omega
  have incr : ∀ i ∈ Icc 0 1, ∀ j ∈ Icc 0 1, i < j → rem i < rem j := by
    intro i hi j hj lt
    have : i = 0 ∧ j = 1 := by simp only [mem_Icc] at hi hj; omega
    rcases this with ⟨rfl, rfl⟩
    simpa only [rem0, rem1] using R0
  let gaps : ∀ i ∈ Icc 0 1, CutGap A (rem i + n) M := fun i hi => by
    have bound := mem_Icc.1 hi
    by_cases h : i = 0
    · subst i
      simpa only [rem0, zero_add] using gap₀
    · have : i = 1 := by omega
      subst i
      simpa only [rem1] using gap₁
  have key := top_of_placed_column hA hN head initial col (j := 0) (k := 1) (by omega) n0
    rem bounds incr gaps slab fits sameY sameX post (by simpa only [rem1] using lead₁)
    (by simpa only [rem1] using least)
    (by
      intro y hy hy' no
      apply chain y (by simpa only [rem1] using hy) hy'
      · have e := no 0 (mem_Icc.2 ⟨by omega, by omega⟩)
        simpa only [rem0, Nat.sub_zero] using Ne.symm e
      · have e := no 1 (mem_Icc.2 ⟨by omega, by omega⟩)
        simpa only [rem1] using Ne.symm e) w
  have ratio : columnRatio (columnDifference hA hN G C col) (col.val + n) w.val = 0 := by
    rw [columnRatio, measured, zero_div]
  have eqset : (Icc 0 1 : Finset ℕ).attach =
      {⟨0, mem_Icc.2 ⟨by omega, by omega⟩⟩, ⟨1, mem_Icc.2 ⟨by omega, by omega⟩⟩} := by
    ext x
    simp only [mem_attach, mem_insert, mem_singleton, true_iff, Subtype.ext_iff]
    have h := mem_Icc.1 x.property
    omega
  rw [eqset, sum_insert (by simp), sum_singleton] at key
  simpa only [rem0, rem1, Nat.sub_zero, zero_add, ratio, div_self lead₁, one_mul, gaps] using key

/-- Wide-spaced two-level cancellation. The first force ends below the second date,
so the upper force separates and the true-date scalar vanishes. All stops and the
initial unit are those of the three actual cut gaps. -/
theorem two_level_cancel_wide (hA : IsConnectedSkew A)
    {s : ℕ} (wide : M < R)
    (gap₀ : CutGap A n M) (gap₁ : CutGap A (R + n) M) (slab : CutGap A s M)
    (w : Fin (M + 1))
    (short₀ : ((gap₀.mask hA).stopFrom w).val < R + n)
    (short₁ : ((gap₁.mask hA).stopFrom w).val < R + n)
    (shortS : ((slab.mask hA).stopFrom w).val < R + n)
    (γ : HField) (γ0 : γ ≠ 0) (lowγ : γ ∈ lettersBefore (R + n))
    (sumEq : γ * (∑ l, ((gap₀.mask hA).stopPostRow (uS hA) w 0 l -
        (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) n l.val) +
      (∑ l, ((gap₁.mask hA).stopPostRow (uS hA) w 0 l -
        (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) (R + n) l.val) = 0) :
    (gap₁.mask hA).stopPostRow (uS hA) w 0 =
      (slab.mask hA).stopPostRow (uS hA) w 0 ∧
    (∑ l, ((gap₀.mask hA).stopPostRow (uS hA) w 0 l -
      (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) n l.val) = 0 := by
  have date0 : 0 < R + n := by omega
  have u0 : coeff 0 (uS hA) = 1 := by rw [uS, PowerSeries.coeff_mk, uA_zero]
  have lowu := unit_low_before hA date0 gap₁.before
  have inv := unit_inv_low (uS hA) u0 lowu
  have wlow : w.val < R + n := by have := ((gap₁.mask hA).stopFrom_spec w).1; omega
  have lowRow : ∀ (W : WeakMask M), (W.stopFrom w).val < R + n →
      ∀ l, W.stopPostRow (uS hA) w 0 l ∈ lettersBefore (R + n) := by
    intro W hW l
    exact stopPostRow_low W (uS hA) w 0 hW (fun k hk => inv k (by omega)) (zero_mem _) l
  have lowEarlier :
      (∑ l, ((gap₀.mask hA).stopPostRow (uS hA) w 0 l -
        (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) n l.val)
          ∈ lettersBefore (R + n) := by
    refine sum_mem fun l _ => mul_mem (sub_mem (lowRow _ short₀ l) (lowRow _ shortS l)) ?_
    apply postForce_mem (by have := l.isLt; omega)
    intro k hk
    exact lowu k (by omega)
  have lowUpper :
      (∑ l, ((gap₁.mask hA).stopPostRow (uS hA) w 0 l -
        (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) (R + n) l.val)
          ∈ lettersBefore (R + n) := by
    have eq : (∑ l, ((gap₁.mask hA).stopPostRow (uS hA) w 0 l -
        (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) (R + n) l.val) =
          -(γ * ∑ l, ((gap₀.mask hA).stopPostRow (uS hA) w 0 l -
            (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) n l.val) :=
      eq_neg_of_add_eq_zero_right sumEq
    rw [eq]
    exact neg_mem (mul_mem lowγ lowEarlier)
  have upper : (gap₁.mask hA).stopPostRow (uS hA) w 0 =
      (slab.mask hA).stopPostRow (uS hA) w 0 := by
    funext l
    have z := force_separation_from date0 le_rfl (uS hA) u0 lowu
      (fun l => (gap₁.mask hA).stopPostRow (uS hA) w 0 l -
        (slab.mask hA).stopPostRow (uS hA) w 0 l)
      (fun l => sub_mem (lowRow _ short₁ l) (lowRow _ shortS l)) lowUpper l (by omega)
    exact sub_eq_zero.1 z
  refine ⟨upper, ?_⟩
  have z : γ * (∑ l, ((gap₀.mask hA).stopPostRow (uS hA) w 0 l -
        (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) n l.val) = 0 := by
    simpa only [upper, sub_self, zero_mul, sum_const_zero, add_zero] using sumEq
  exact (mul_eq_zero.mp z).resolve_left γ0

/-- Overlapping two-level cancellation: if the actual earlier force contribution has
already been shown low at the second date, separate the later row and cancel the earlier
scalar. Unlike the wide lemma, this permits offsets at or beyond `R`. -/
theorem two_level_cancel_of_low_earlier (hA : IsConnectedSkew A)
    {s : ℕ} (gap₀ : CutGap A n M) (gap₁ : CutGap A (R + n) M) (slab : CutGap A s M)
    (w : Fin (M + 1)) (short₁ : ((gap₁.mask hA).stopFrom w).val < R + n)
    (shortS : ((slab.mask hA).stopFrom w).val < R + n)
    (γ : HField) (γ0 : γ ≠ 0) (lowγ : γ ∈ lettersBefore (R + n))
    (lowEarlier :
      (∑ l, ((gap₀.mask hA).stopPostRow (uS hA) w 0 l -
        (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) n l.val)
          ∈ lettersBefore (R + n))
    (sumEq : γ * (∑ l, ((gap₀.mask hA).stopPostRow (uS hA) w 0 l -
        (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) n l.val) +
      (∑ l, ((gap₁.mask hA).stopPostRow (uS hA) w 0 l -
        (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) (R + n) l.val) = 0) :
    (gap₁.mask hA).stopPostRow (uS hA) w 0 =
      (slab.mask hA).stopPostRow (uS hA) w 0 ∧
    (∑ l, ((gap₀.mask hA).stopPostRow (uS hA) w 0 l -
      (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) n l.val) = 0 := by
  have date0 : 0 < R + n := gap₁.pos
  have u0 : coeff 0 (uS hA) = 1 := by rw [uS, PowerSeries.coeff_mk, uA_zero]
  have lowu := unit_low_before hA date0 gap₁.before
  have inv := unit_inv_low (uS hA) u0 lowu
  have wlow : w.val < R + n := by have := ((gap₁.mask hA).stopFrom_spec w).1; omega
  have lowRow : ∀ (W : WeakMask M), (W.stopFrom w).val < R + n →
      ∀ l, W.stopPostRow (uS hA) w 0 l ∈ lettersBefore (R + n) := by
    intro W hW l
    exact stopPostRow_low W (uS hA) w 0 hW (fun k hk => inv k (by omega)) (zero_mem _) l
  have lowUpper :
      (∑ l, ((gap₁.mask hA).stopPostRow (uS hA) w 0 l -
        (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) (R + n) l.val)
          ∈ lettersBefore (R + n) := by
    have eq : (∑ l, ((gap₁.mask hA).stopPostRow (uS hA) w 0 l -
        (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) (R + n) l.val) =
          -(γ * ∑ l, ((gap₀.mask hA).stopPostRow (uS hA) w 0 l -
            (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) n l.val) :=
      eq_neg_of_add_eq_zero_right sumEq
    rw [eq]
    exact neg_mem (mul_mem lowγ lowEarlier)
  have upper : (gap₁.mask hA).stopPostRow (uS hA) w 0 =
      (slab.mask hA).stopPostRow (uS hA) w 0 := by
    funext l
    have z := force_separation_from date0 le_rfl (uS hA) u0 lowu
      (fun l => (gap₁.mask hA).stopPostRow (uS hA) w 0 l -
        (slab.mask hA).stopPostRow (uS hA) w 0 l)
      (fun l => sub_mem (lowRow _ short₁ l) (lowRow _ shortS l)) lowUpper l (by omega)
    exact sub_eq_zero.1 z
  refine ⟨upper, ?_⟩
  have z : γ * (∑ l, ((gap₀.mask hA).stopPostRow (uS hA) w 0 l -
        (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) n l.val) = 0 := by
    simpa only [upper, sub_self, zero_mul, sum_const_zero, add_zero] using sumEq
  exact (mul_eq_zero.mp z).resolve_left γ0

/-- The genuine two-level ending supplies the low ratio of the two measured leads. -/
theorem two_level_fitted_ratio_low (hA : IsConnectedSkew A) (hN : span A = N)
    (col : Fin (C + 1)) (R0 : 0 < R) (n0 : 0 < n) (cut : IsCut A R)
    (E : Ending (uS hA)
      (fun i => columnDifference hA hN G C col (col.val - (if i = 0 then 0 else R)))
      (fun i => if i = 0 then 0 else R) 0 1) :
    columnDifference hA hN G C col col.val /
      columnDifference hA hN G C col (col.val - R) ∈ lettersBefore (R + n) := by
  have e := ending_ratios_before_gap hA E cut n0
    (by
      intro h hh
      simp only [mem_Icc] at hh
      by_cases h0 : h = 0 <;> simp [h0])
    (by
      intro a ha b hb eq
      have ha' := mem_Icc.1 (show a ∈ Icc 0 1 from ha)
      have hb' := mem_Icc.1 (show b ∈ Icc 0 1 from hb)
      by_cases a0 : a = 0 <;> by_cases b0 : b = 0 <;>
        simp_all only [ite_true, ite_false] <;> omega)
    0 (mem_Icc.2 ⟨by omega, by omega⟩)
  simpa using e

/-- A real fitted two-level column, together with its actual line ratio and separated
stops, pays the true-date scalar. This does not use the incompatible one-level chain. -/
theorem two_level_true_scalar_wide (hA : IsConnectedSkew A) (hN : span A = N)
    (head : CutGap A G C) (initial : IsCut A C) (col : Fin (C + 1))
    (n0 : 0 < n) (R0 : 0 < R) (Rc : R ≤ col.val) (wide : M < R)
    (gap₀ : CutGap A n M) (gap₁ : CutGap A (R + n) M)
    (slab : CutGap A (G + (col.val + n)) M) (fits : col.val + n + M ≤ C)
    (sameY : ∀ x ≤ M, (G + (col.val + n) + x ∈ boundaryY A ↔
      col.val + n + x ∈ boundaryY A))
    (sameX : ∀ x ≤ M, (G + (col.val + n) + x ∈ boundaryX A ↔
      col.val + n + x ∈ boundaryX A))
    (post : columnDifference hA hN G C col (col.val + n) ≠ 0)
    (lead₀ : columnDifference hA hN G C col col.val ≠ 0)
    (lead₁ : columnDifference hA hN G C col (col.val - R) ≠ 0)
    (least : ∀ y < col.val - R, columnDifference hA hN G C col y = 0)
    (chain : ∀ y, col.val - R ≤ y → y < col.val + n → y ≠ col.val → y ≠ col.val - R →
      columnDifference hA hN G C col y = 0)
    (w : Fin (M + 1))
    (measured : columnDifference hA hN G C col (col.val + n + w.val) = 0)
    (short₀ : ((gap₀.mask hA).stopFrom w).val < R + n)
    (short₁ : ((gap₁.mask hA).stopFrom w).val < R + n)
    (shortS : ((slab.mask hA).stopFrom w).val < R + n)
    (cut : IsCut A R)
    (E : Ending (uS hA)
      (fun i => columnDifference hA hN G C col (col.val - (if i = 0 then 0 else R)))
      (fun i => if i = 0 then 0 else R) 0 1) :
    (gap₁.mask hA).stopPostRow (uS hA) w 0 =
      (slab.mask hA).stopPostRow (uS hA) w 0 ∧
    (∑ l, ((gap₀.mask hA).stopPostRow (uS hA) w 0 l -
      (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) n l.val) = 0 := by
  refine two_level_cancel_wide hA wide gap₀ gap₁ slab w short₀ short₁ shortS _ (div_ne_zero lead₀ lead₁)
    (two_level_fitted_ratio_low hA hN col R0 n0 cut E) ?_
  exact two_level_fitted_force hA hN head initial col n0 R0 Rc gap₀ gap₁ slab fits
    sameY sameX post lead₁ least chain w measured

/-- The measured two-level sum also pays the true-date scalar in an overlapping
window, provided the earlier force has been independently shown low at the second date. -/
theorem two_level_true_scalar_of_low_earlier (hA : IsConnectedSkew A) (hN : span A = N)
    (head : CutGap A G C) (initial : IsCut A C) (col : Fin (C + 1))
    (n0 : 0 < n) (R0 : 0 < R) (Rc : R ≤ col.val)
    (gap₀ : CutGap A n M) (gap₁ : CutGap A (R + n) M)
    (slab : CutGap A (G + (col.val + n)) M) (fits : col.val + n + M ≤ C)
    (sameY : ∀ x ≤ M, (G + (col.val + n) + x ∈ boundaryY A ↔
      col.val + n + x ∈ boundaryY A))
    (sameX : ∀ x ≤ M, (G + (col.val + n) + x ∈ boundaryX A ↔
      col.val + n + x ∈ boundaryX A))
    (post : columnDifference hA hN G C col (col.val + n) ≠ 0)
    (lead₀ : columnDifference hA hN G C col col.val ≠ 0)
    (lead₁ : columnDifference hA hN G C col (col.val - R) ≠ 0)
    (least : ∀ y < col.val - R, columnDifference hA hN G C col y = 0)
    (chain : ∀ y, col.val - R ≤ y → y < col.val + n → y ≠ col.val → y ≠ col.val - R →
      columnDifference hA hN G C col y = 0)
    (w : Fin (M + 1))
    (measured : columnDifference hA hN G C col (col.val + n + w.val) = 0)
    (short₁ : ((gap₁.mask hA).stopFrom w).val < R + n)
    (shortS : ((slab.mask hA).stopFrom w).val < R + n)
    (cut : IsCut A R)
    (E : Ending (uS hA)
      (fun i => columnDifference hA hN G C col (col.val - (if i = 0 then 0 else R)))
      (fun i => if i = 0 then 0 else R) 0 1)
    (lowEarlier :
      (∑ l, ((gap₀.mask hA).stopPostRow (uS hA) w 0 l -
        (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) n l.val)
          ∈ lettersBefore (R + n)) :
    (gap₁.mask hA).stopPostRow (uS hA) w 0 =
      (slab.mask hA).stopPostRow (uS hA) w 0 ∧
    (∑ l, ((gap₀.mask hA).stopPostRow (uS hA) w 0 l -
      (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) n l.val) = 0 := by
  refine two_level_cancel_of_low_earlier hA gap₀ gap₁ slab w short₁ shortS _
    (div_ne_zero lead₀ lead₁) (two_level_fitted_ratio_low hA hN col R0 n0 cut E) lowEarlier ?_
  exact two_level_fitted_force hA hN head initial col n0 R0 Rc gap₀ gap₁ slab fits
    sameY sameX post lead₁ least chain w measured

end SkewExistenceAyb.DescLoad
