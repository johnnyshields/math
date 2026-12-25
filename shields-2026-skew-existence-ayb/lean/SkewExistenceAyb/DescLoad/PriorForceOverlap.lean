/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.DescLoad.PriorForceChain
import SkewExistenceAyb.DescLoad.PriorForceTurnLowStrip

/-! # Overlapping adjacent physical forces

The earlier force need not be zero. A zero row at the genuine cut suffix shows
that its contribution uses only columns below the distance to the next date.
-/

namespace SkewExistenceAyb.DescLoad

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.ForceInputs SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.Forces
open PowerSeries (coeff)

variable {A : Diagram} {n M R : ℕ}

/-- For an actual overlapping pair of cut windows, the independently measured
zero row on their physical suffixes makes the entire earlier force scalar low
at the next date. It does not assert equality on columns in the `R` strip. -/
theorem earlier_scalar_low_of_shifted_row (hA : IsConnectedSkew A) {N s : ℕ} (hN : span A = N)
    (R0 : 0 < R) (fit : R ≤ M) (gap₀ : CutGap A n M)
    (gap₁ : CutGap A (R + n) M) (slab : CutGap A s M)
    (cut₀ : IsCut A (n + R - 1)) (cutS : IsCut A (s + R - 1))
    (w : Fin (M + 1)) (overlap : R ≤ w.val)
    (short₀ : ((gap₀.mask hA).stopFrom w).val < R + n)
    (shortS : ((slab.mask hA).stopFrom w).val < R + n)
    (shifted : postRow (uS hA) ((stripSuffix gap₀ cut₀ fit).mask hA).inverse
        ⟨w.val - R, by have := w.isLt; omega⟩ 0 =
      postRow (uS hA) ((stripSuffix slab cutS fit).mask hA).inverse
        ⟨w.val - R, by have := w.isLt; omega⟩ 0) :
    (∑ l, ((gap₀.mask hA).stopPostRow (uS hA) w 0 l -
      (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) n l.val)
        ∈ lettersBefore (R + n) := by
  have d0 : 0 < R + n := gap₁.pos
  have u0 : coeff 0 (uS hA) = 1 := by rw [uS, PowerSeries.coeff_mk, uA_zero]
  have unit := unit_low_before hA d0 gap₁.before
  have inv := unit_inv_low (uS hA) u0 unit
  have wl : w.val < R + n := by have := ((gap₀.mask hA).stopFrom_spec w).1; omega
  have lowRow (W : WeakMask M) (short : (W.stopFrom w).val < R + n) (l : Fin (M + 1)) :
      W.stopPostRow (uS hA) w 0 l ∈ lettersBefore (R + n) :=
    stopPostRow_low W _ _ _ short (fun x hx => inv x (by omega)) (zero_mem _) l
  have tail := (physical_strip_pair hA hN gap₀ slab cut₀ cutS R0 fit w overlap shifted).1
  refine sum_mem fun l _ => ?_
  by_cases lR : R ≤ l.val
  · have equal := tail l lR
    rw [stopPostRow_eq, stopPostRow_eq, equal, sub_self, zero_mul]
    exact zero_mem _
  · refine mul_mem (sub_mem (lowRow (gap₀.mask hA) short₀ l)
      (lowRow (slab.mask hA) shortS l)) ?_
    apply postForce_mem (by omega)
    intro k hk
    exact unit k (by omega)

/-- In the first overlapping pair, the measured shifted suffix row pays the earlier
scalar's high letters. The actual two-level fitted equation and ending line then
separate the later force and prove the earlier scalar zero. -/
theorem two_level_overlap_of_shifted_row {N G C : ℕ} (hA : IsConnectedSkew A) (hN : span A = N)
    (head : CutGap A G C) (initial : IsCut A C) (col : Fin (C + 1))
    (n0 : 0 < n) (R0 : 0 < R) (Rc : R ≤ col.val) (fit : R ≤ M)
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
    (w : Fin (M + 1)) (overlap : R ≤ w.val)
    (measured : columnDifference hA hN G C col (col.val + n + w.val) = 0)
    (short₀ : ((gap₀.mask hA).stopFrom w).val < R + n)
    (short₁ : ((gap₁.mask hA).stopFrom w).val < R + n)
    (shortS : ((slab.mask hA).stopFrom w).val < R + n)
    (cutR : IsCut A R)
    (cut₀ : IsCut A (n + R - 1))
    (cutS : IsCut A (G + (col.val + n) + R - 1))
    (E : Ending (uS hA)
      (fun i => columnDifference hA hN G C col (col.val - (if i = 0 then 0 else R)))
      (fun i => if i = 0 then 0 else R) 0 1)
    (shifted : postRow (uS hA) ((stripSuffix gap₀ cut₀ fit).mask hA).inverse
        ⟨w.val - R, by have := w.isLt; omega⟩ 0 =
      postRow (uS hA) ((stripSuffix slab cutS fit).mask hA).inverse
        ⟨w.val - R, by have := w.isLt; omega⟩ 0) :
    (gap₁.mask hA).stopPostRow (uS hA) w 0 =
      (slab.mask hA).stopPostRow (uS hA) w 0 ∧
    (∑ l, ((gap₀.mask hA).stopPostRow (uS hA) w 0 l -
      (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) n l.val) = 0 := by
  have low := earlier_scalar_low_of_shifted_row hA hN R0 fit gap₀ gap₁ slab cut₀ cutS w
    overlap short₀ shortS shifted
  exact two_level_true_scalar_of_low_earlier hA hN head initial col n0 R0 Rc gap₀ gap₁ slab fits
    sameY sameX post lead₀ lead₁ least chain w measured short₁ shortS cutR E low

/-- After the overlap pair has paid its scalar, the only remaining early-row
comparisons are the actual fitted columns `l < min(R,δ)`. -/
theorem overlap_true_row_of_paid_scalar (hA : IsConnectedSkew A) {N s δ : ℕ} (hN : span A = N)
    (n0 : 0 < n) (R0 : 0 < R) (fit : R ≤ M)
    (gap₀ : CutGap A n M) (slab : CutGap A s M)
    (cut₀ : IsCut A (n + R - 1)) (cutS : IsCut A (s + R - 1))
    (w : Fin (M + 1)) (overlap : R ≤ w.val)
    (wlow : w.val < n + δ)
    (short₀ : ((gap₀.mask hA).stopFrom w).val < n + δ)
    (shortS : ((slab.mask hA).stopFrom w).val < n + δ)
    (lowUnit : ∀ k < n + δ, coeff k (uS hA) ∈ lettersBefore (n + δ))
    (scalar : ∑ l, ((gap₀.mask hA).stopPostRow (uS hA) w 0 l -
      (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) n l.val = 0)
    (shifted : postRow (uS hA) ((stripSuffix gap₀ cut₀ fit).mask hA).inverse
        ⟨w.val - R, by have := w.isLt; omega⟩ 0 =
      postRow (uS hA) ((stripSuffix slab cutS fit).mask hA).inverse
        ⟨w.val - R, by have := w.isLt; omega⟩ 0)
    (remaining : ∀ l : Fin (M + 1), l.val < R → l.val < δ →
      postRow (uS hA) (gap₀.mask hA).inverse w 0 l =
        postRow (uS hA) (slab.mask hA).inverse w 0 l) :
    postRow (uS hA) (gap₀.mask hA).inverse w 0 =
      postRow (uS hA) (slab.mask hA).inverse w 0 := by
  have low : (∑ l, ((gap₀.mask hA).stopPostRow (uS hA) w 0 l -
      (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) n l.val)
        ∈ lettersBefore (n + δ) := by rw [scalar]; exact zero_mem _
  exact true_date_rows_of_strip_and_low_scalar hA hN n0 gap₀.before gap₀ slab cut₀ cutS R0 fit w
    overlap wlow short₀ shortS lowUnit low shifted remaining

end SkewExistenceAyb.DescLoad
