/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.DescLoad.PriorForceTurnTransport

/-! # Paying the low strip from the physical measured column

The gap at the true date is `n`. A scalar relation at `n` can be read from an
actual fitted head column only when its retained leading row is the physical
column itself. The usual leading row `col - R` instead has date `R + n`.
-/

namespace SkewExistenceAyb.DescLoad

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.ForceInputs SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.Forces
open PowerSeries (coeff)

variable {A : Diagram} {N G C n M : ℕ}

/-- Unit triangularity pays every column at or beyond `δ` when the measured force
scalar and both actual stopped rows use only letters below `n + δ`. The true initial
cut supplies the low incoming unit; no equality of the two rows is assumed. -/
theorem true_date_columns_of_low_scalar (hA : IsConnectedSkew A)
    {s₁ s₂ δ : ℕ} (n0 : 0 < n) (initial : IsCut A (n - 1))
    (gap : CutGap A s₁ M) (slab : CutGap A s₂ M) (w : Fin (M + 1))
    (wlow : w.val < n + δ) (shortGap : ((gap.mask hA).stopFrom w).val < n + δ)
    (shortSlab : ((slab.mask hA).stopFrom w).val < n + δ)
    (lowFull : ∀ k < n + δ, coeff k (uS hA) ∈ lettersBefore (n + δ))
    (scalar : (∑ l, ((gap.mask hA).stopPostRow (uS hA) w 0 l -
      (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) n l.val)
        ∈ lettersBefore (n + δ)) :
    ∀ l : Fin (M + 1), δ ≤ l.val →
      postRow (uS hA) (gap.mask hA).inverse w 0 l =
        postRow (uS hA) (slab.mask hA).inverse w 0 l := by
  have u0 : coeff 0 (uS hA) = 1 := by rw [uS, PowerSeries.coeff_mk, uA_zero]
  have lowUnit : ∀ k < n, coeff k (uS hA) ∈ lettersBefore (n + δ) :=
    fun k hk => lettersBefore_mono (by omega) (unit_low_before hA n0 initial k hk)
  have inv := unit_inv_low (uS hA) u0 lowFull
  have lowGap := stopPostRow_low (gap.mask hA) (uS hA) w 0 shortGap
    (fun k hk => inv k (by omega)) (zero_mem _)
  have lowSlab := stopPostRow_low (slab.mask hA) (uS hA) w 0 shortSlab
    (fun k hk => inv k (by omega)) (zero_mem _)
  intro l hl
  have e := force_separation_from n0 (show n ≤ n + δ by omega) (uS hA) u0 lowUnit
    (fun l => (gap.mask hA).stopPostRow (uS hA) w 0 l -
      (slab.mask hA).stopPostRow (uS hA) w 0 l)
    (fun l => sub_mem (lowGap l) (lowSlab l)) scalar l (by omega)
  simpa only [stopPostRow_eq, sub_eq_zero] using e

/-- Combining the physical strip shift with the low-letter force equation leaves only
the fitted columns `l < min R δ`. Supplying those columns produces the whole true-date row. -/
theorem true_date_rows_of_strip_and_low_scalar (hA : IsConnectedSkew A) (hN : span A = N)
    {s₁ s₂ R δ : ℕ} (n0 : 0 < n) (initial : IsCut A (n - 1))
    (gap : CutGap A s₁ M) (slab : CutGap A s₂ M)
    (cut₁ : IsCut A (s₁ + R - 1)) (cut₂ : IsCut A (s₂ + R - 1))
    (R0 : 0 < R) (fit : R ≤ M) (w : Fin (M + 1)) (hw : R ≤ w.val)
    (wlow : w.val < n + δ) (shortGap : ((gap.mask hA).stopFrom w).val < n + δ)
    (shortSlab : ((slab.mask hA).stopFrom w).val < n + δ)
    (lowFull : ∀ k < n + δ, coeff k (uS hA) ∈ lettersBefore (n + δ))
    (scalar : (∑ l, ((gap.mask hA).stopPostRow (uS hA) w 0 l -
      (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) n l.val)
        ∈ lettersBefore (n + δ))
    (later : postRow (uS hA) ((stripSuffix gap cut₁ fit).mask hA).inverse
        ⟨w.val - R, by have := w.isLt; omega⟩ 0 =
      postRow (uS hA) ((stripSuffix slab cut₂ fit).mask hA).inverse
        ⟨w.val - R, by have := w.isLt; omega⟩ 0)
    (remaining : ∀ l : Fin (M + 1), l.val < R → l.val < δ →
      postRow (uS hA) (gap.mask hA).inverse w 0 l =
        postRow (uS hA) (slab.mask hA).inverse w 0 l) :
    postRow (uS hA) (gap.mask hA).inverse w 0 =
      postRow (uS hA) (slab.mask hA).inverse w 0 := by
  classical
  by_contra ne
  obtain ⟨l, lR, unequal, earlier⟩ :=
    physical_strip_first_missing hA hN gap slab cut₁ cut₂ R0 fit w hw later ne
  have low := true_date_columns_of_low_scalar hA n0 initial gap slab w wlow
    shortGap shortSlab lowFull scalar
  by_cases hδ : δ ≤ l.val
  · exact unequal (low l hδ)
  · exact unequal (remaining l lR (by omega))

/-- For a positive strip, the original one-level chain forces the would-be true-date
lead of the same measured column to vanish. A different measured column or a multi-level
cancellation is therefore necessary. -/
theorem original_chain_kills_true_date_lead (hA : IsConnectedSkew A) (hN : span A = N)
    (col : Fin (C + 1)) {R : ℕ} (R0 : 0 < R) (Rc : R ≤ col.val) (n0 : 0 < n)
    (chain : ∀ y < col.val + n, y ≠ col.val - R →
      columnDifference hA hN G C col y = 0) :
    columnDifference hA hN G C col col.val = 0 := by
  exact chain col.val (by omega) (by omega)

/-- The physical fitted column gives the true-date force scalar when the retained
lead is at `col` itself. This is the precise one-level measured-column input at date `n`. -/
theorem true_date_scalar_of_fitted_column (hA : IsConnectedSkew A) (hN : span A = N)
    (head : CutGap A G C) (initial : IsCut A C) (col : Fin (C + 1)) (n0 : 0 < n)
    (gap : CutGap A n M) (slab : CutGap A (G + (col.val + n)) M)
    (fits : col.val + n + M ≤ C)
    (sameY : ∀ x ≤ M, (G + (col.val + n) + x ∈ boundaryY A ↔
      col.val + n + x ∈ boundaryY A))
    (sameX : ∀ x ≤ M, (G + (col.val + n) + x ∈ boundaryX A ↔
      col.val + n + x ∈ boundaryX A))
    (post : columnDifference hA hN G C col (col.val + n) ≠ 0)
    (lead : columnDifference hA hN G C col col.val ≠ 0)
    (chain : ∀ y < col.val + n, y ≠ col.val → columnDifference hA hN G C col y = 0)
    (w : Fin (M + 1))
    (measured : columnDifference hA hN G C col (col.val + n + w.val) = 0) :
    ∑ l, ((gap.mask hA).stopPostRow (uS hA) w 0 l -
      (slab.mask hA).stopPostRow (uS hA) w 0 l) * postForce (uS hA) n l.val = 0 := by
  have key := top_of_placed_column hA hN head initial col (j := 0) (k := 0) le_rfl n0
    (fun _ => 0) (fun _ _ => Nat.zero_le _)
    (fun i hi l hl lt => by simp only [mem_Icc] at hi hl; omega)
    (fun _ _ => by simpa using gap) slab fits sameY sameX post
    (by simpa using lead)
    (fun y hy => chain y (by omega) (by omega))
    (fun y _ hy no => chain y hy (by
      have e := no 0 (mem_Icc.2 ⟨le_rfl, le_rfl⟩)
      omega)) w
  have singleton : (Icc 0 0 : Finset ℕ).attach = {⟨0, mem_Icc.2 ⟨le_rfl, le_rfl⟩⟩} := by
    ext x
    have e : x.val = 0 := (Nat.le_zero.mp (mem_Icc.1 x.property).2)
    simp only [mem_attach, mem_singleton, true_iff]
    exact Subtype.ext e
  rw [singleton, sum_singleton] at key
  have ratio : columnRatio (columnDifference hA hN G C col) (col.val + n) w.val = 0 := by
    rw [columnRatio, measured, zero_div]
  simpa only [Nat.sub_zero, zero_add, div_self lead, one_mul, ratio] using key

/-- When both actual touched wholes end strictly before the true date, the fitted scalar
separates the entire row, hence pays every low-strip column without assuming its equality. -/
theorem true_date_rows_of_fitted_column (hA : IsConnectedSkew A) (hN : span A = N)
    (head : CutGap A G C) (initial : IsCut A C) (col : Fin (C + 1)) (n0 : 0 < n)
    (gap : CutGap A n M) (slab : CutGap A (G + (col.val + n)) M)
    (fits : col.val + n + M ≤ C)
    (sameY : ∀ x ≤ M, (G + (col.val + n) + x ∈ boundaryY A ↔
      col.val + n + x ∈ boundaryY A))
    (sameX : ∀ x ≤ M, (G + (col.val + n) + x ∈ boundaryX A ↔
      col.val + n + x ∈ boundaryX A))
    (post : columnDifference hA hN G C col (col.val + n) ≠ 0)
    (lead : columnDifference hA hN G C col col.val ≠ 0)
    (chain : ∀ y < col.val + n, y ≠ col.val → columnDifference hA hN G C col y = 0)
    (w : Fin (M + 1))
    (measured : columnDifference hA hN G C col (col.val + n + w.val) = 0)
    (shortGap : ((gap.mask hA).stopFrom w).val < n)
    (shortSlab : ((slab.mask hA).stopFrom w).val < n) :
    postRow (uS hA) (gap.mask hA).inverse w 0 =
      postRow (uS hA) (slab.mask hA).inverse w 0 := by
  have u0 : coeff 0 (uS hA) = 1 := by rw [uS, PowerSeries.coeff_mk, uA_zero]
  have hw : w.val < n := by have := ((gap.mask hA).stopFrom_spec w).1; omega
  have scalar := true_date_scalar_of_fitted_column hA hN head initial col n0 gap slab fits
    sameY sameX post lead chain w measured
  have rows := short_window_rows_eq_of_stops (gap.mask hA) (slab.mask hA) n0
    (uS hA) u0 (unit_low_before hA n0 gap.before) w hw shortGap shortSlab scalar
  simpa only [stopPostRow_eq] using rows

end SkewExistenceAyb.DescLoad
