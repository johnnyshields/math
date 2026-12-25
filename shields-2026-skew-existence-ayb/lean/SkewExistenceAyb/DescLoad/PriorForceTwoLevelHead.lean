/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.DescLoad.PriorForceMultiLevel

/-! # Two selected consecutive physical rows

The wide two-level argument needs the later selected visible row to be the physical
column itself. The case where both visible rows end strictly before the column does
not have that input. Truncate the physical head at the column before producing its
ending; the larger continuation remains the one used for the post. -/

namespace SkewExistenceAyb.DescLoad

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.ForceInputs SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.Forces
open PowerSeries (coeff)

variable {A : Diagram} {N G C n M : ℕ}

/-- The two actually selected rows force the requested column to be nonzero exactly
when the second row is at the column. No unselected row is promoted to a lead. -/
theorem consecutive_column_alternative (hA : IsConnectedSkew A) (hN : span A = N)
    (col : Fin (C + 1)) {a b : ℕ} (ab : a < b) (bc : b ≤ col.val) (n0 : 0 < n)
    (active : columnDifference hA hN G C col b ≠ 0)
    (support : ∀ y < col.val + n, y ≠ a → y ≠ b →
      columnDifference hA hN G C col y = 0) :
    (b = col.val ∧ columnDifference hA hN G C col col.val ≠ 0) ∨
      (b < col.val ∧ columnDifference hA hN G C col col.val = 0) := by
  rcases eq_or_lt_of_le bc with eq | lt
  · exact Or.inl ⟨eq, by simpa only [eq] using active⟩
  · exact Or.inr ⟨lt, support col.val (by omega) (by omega) (by omega)⟩

/-- Each selected coefficient is the actual fitted kernel difference, not a relabeled row. -/
theorem consecutive_fitted_address (hA : IsConnectedSkew A) (hN : span A = N)
    (col : Fin (C + 1)) {y : ℕ} (fit : y ≤ col.val) :
    columnDifference hA hN G C col y =
      kernelEntry hA hN (G + y) (G + col.val) - kernelEntry hA hN y col.val := by
  simp [columnDifference, show y ≤ C by have := col.isLt; omega]

/-- The post and its later measured zero are the actual physical kernel comparisons on
the larger fitted head, not readings from the shorter cap. -/
theorem selected_post_of_physical_comparisons (hA : IsConnectedSkew A) (hN : span A = N)
    (col : Fin (C + 1)) {v : ℕ} (fit : col.val + n + v ≤ C)
    (post : kernelEntry hA hN (G + (col.val + n)) (G + col.val) ≠
      kernelEntry hA hN (col.val + n) col.val)
    (zero : kernelEntry hA hN (G + (col.val + n + v)) (G + col.val) =
      kernelEntry hA hN (col.val + n + v) col.val) :
    columnDifference hA hN G C col (col.val + n) ≠ 0 ∧
      columnDifference hA hN G C col (col.val + n + v) = 0 := by
  constructor
  · rw [columnDifference, ite_eq_left (by omega)]
    exact sub_ne_zero.mpr post
  · rw [columnDifference, ite_eq_left fit, sub_eq_zero]
    exact zero

/-- The two-level ending is produced at the real cut at the selected column. Its
coefficients are the very same physical column differences on the longer head. -/
theorem two_level_ending_of_selected_rows (hA : IsConnectedSkew A) (hN : span A = N)
    (col : Fin (C + 1)) {a : ℕ} (ac : a < col.val) (room : col.val - a < a)
    (headCap : CutGap A G col.val) (initialCap : IsCut A col.val)
    (visible : ∀ i j : Fin (col.val + 1), i ≤ j → i ≠ 0 → j ≠ Fin.last col.val →
      kernelEntry hA hN (G + i.val) (G + j.val) = kernelEntry hA hN i.val j.val)
    (active₁ : columnDifference hA hN G C col a ≠ 0)
    (least : ∀ y < a, columnDifference hA hN G C col y = 0)
    (chain : ∀ y, a ≤ y → y ≤ col.val → y ≠ a → y ≠ col.val →
      columnDifference hA hN G C col y = 0) :
    Nonempty (Ending (uS hA)
      (fun i => columnDifference hA hN G C col
        (col.val - (if i = 0 then 0 else col.val - a)))
      (fun i => if i = 0 then 0 else col.val - a) 0 1) := by
  let R : ℕ → ℕ := fun i => if i = 0 then 0 else col.val - a
  have R0 : R 0 = 0 := by simp [R]
  have R1 : R 1 = col.val - a := by simp [R]
  have read (y : ℕ) (hy : y ≤ col.val) :
      columnDifference hA hN G col.val (Fin.last col.val) y = columnDifference hA hN G C col y := by
    rw [columnDifference, columnDifference, ite_eq_left hy,
      ite_eq_left (hy.trans (Nat.lt_succ_iff.1 col.isLt)), Fin.val_last]
  have mono : ∀ h, 0 ≤ h → h ≤ 1 → R h ≤ R 1 := by
    intro h _ _
    by_cases h0 : h = 0 <;> simp [R, h0]
  have inj : ∀ h i, 0 ≤ h → h ≤ 1 → 0 ≤ i → i ≤ 1 → R h = R i → h = i := by
    intro h i _ hi _ ii eq
    by_cases h0 : h = 0 <;> by_cases i0 : i = 0 <;>
      simp_all only [R, ite_true, ite_false] <;> omega
  have first : columnDifference hA hN G col.val (Fin.last col.val) (col.val - R 1) ≠ 0 := by
    rw [read _ (Nat.sub_le _ _), R1, Nat.sub_sub_self (by omega : a ≤ col.val)]
    exact active₁
  obtain ⟨E, -, -⟩ := ending_of_placed_column hA hN headCap initialCap (j := 0) (k := 1) R
    mono inj (by simpa only [R1, Nat.sub_sub_self (by omega : a ≤ col.val)] using room)
    visible first
    (fun y hy => (read y (by rw [R1] at hy; omega)).trans
      (least y (by rw [R1, Nat.sub_sub_self (by omega : a ≤ col.val)] at hy; exact hy)))
    (by
      intro y hy yc no
      have ya : a ≤ y := by rw [R1, Nat.sub_sub_self (by omega : a ≤ col.val)] at hy; exact hy
      apply (read y yc).trans
      apply chain y ya yc
      · have e := no 1 (by omega) (by omega)
        simpa only [R1, Nat.sub_sub_self (by omega : a ≤ col.val)] using Ne.symm e
      · have e := no 0 (by omega) (by omega)
        simpa only [R0, Nat.sub_zero] using Ne.symm e)
  have eq : (fun i => columnDifference hA hN G col.val (Fin.last col.val) (col.val - R i)) =
      (fun i => columnDifference hA hN G C col (col.val - R i)) :=
    funext fun i => read _ (Nat.sub_le _ _)
  exact ⟨eq ▸ E⟩

/-- A real cut after the touched offset and before date `n` proves the precise short-stop
hypothesis used by the direct wide turned loss. -/
theorem selected_stop_of_physical_cut (hA : IsConnectedSkew A) {s n M : ℕ}
    (gap : CutGap A s M) (w k : Fin (M + 1)) (wk : w ≤ k) (kn : k.val < n)
    (cut : IsCut A (s + k.val)) : ((gap.mask hA).stopFrom w).val < n :=
  gapMask_stopFrom_lt hA gap.pos gap.before gap.after w k wk kn cut

/-- In the valid selected-row alternative, physical kernel inequalities give both
measured nonzero factors; the actual capped head gives the ending; and the cuts on the
initial gap and slab give both short stops. All output uses the longer measured column. -/
theorem selected_rows_produce_head (hA : IsConnectedSkew A) (hN : span A = N)
    (col : Fin (C + 1)) {a n M b : ℕ} (ac : a < col.val) (n0 : 0 < n)
    (room : col.val - a < a)
    (headCap : CutGap A G col.val) (initialCap : IsCut A col.val)
    (visible : ∀ i j : Fin (col.val + 1), i ≤ j → i ≠ 0 → j ≠ Fin.last col.val →
      kernelEntry hA hN (G + i.val) (G + j.val) = kernelEntry hA hN i.val j.val)
    (activeA : kernelEntry hA hN (G + a) (G + col.val) ≠ kernelEntry hA hN a col.val)
    (activeC : kernelEntry hA hN (G + col.val) (G + col.val) ≠
      kernelEntry hA hN col.val col.val)
    (support : ∀ y < col.val + n, y ≠ a → y ≠ col.val →
      columnDifference hA hN G C col y = 0)
    (cutR : IsCut A (col.val - a))
    (gap : CutGap A n M) (slab : CutGap A b M) (w k₁ k₂ : Fin (M + 1))
    (wk₁ : w ≤ k₁) (wk₂ : w ≤ k₂) (kn₁ : k₁.val < n) (kn₂ : k₂.val < n)
    (stop₁ : IsCut A (n + k₁.val)) (stop₂ : IsCut A (b + k₂.val)) :
    ∃ R, 0 < R ∧ R ≤ col.val ∧ a = col.val - R ∧
      columnDifference hA hN G C col col.val ≠ 0 ∧
      columnDifference hA hN G C col (col.val - R) ≠ 0 ∧
      (∀ y < col.val - R, columnDifference hA hN G C col y = 0) ∧
      (∀ y, col.val - R ≤ y → y < col.val + n → y ≠ col.val → y ≠ col.val - R →
        columnDifference hA hN G C col y = 0) ∧
      Nonempty (Ending (uS hA)
        (fun i => columnDifference hA hN G C col (col.val - (if i = 0 then 0 else R)))
        (fun i => if i = 0 then 0 else R) 0 1) ∧
      columnDifference hA hN G C col col.val /
        columnDifference hA hN G C col (col.val - R) ∈ lettersBefore (R + n) ∧
      ((gap.mask hA).stopFrom w).val < n ∧ ((slab.mask hA).stopFrom w).val < n := by
  let R := col.val - a
  have aR : col.val - R = a := by dsimp [R]; omega
  have A : columnDifference hA hN G C col a ≠ 0 := by
    rw [consecutive_fitted_address hA hN col (by omega)]
    exact sub_ne_zero.mpr activeA
  have B : columnDifference hA hN G C col col.val ≠ 0 := by
    rw [consecutive_fitted_address hA hN col le_rfl]
    exact sub_ne_zero.mpr activeC
  obtain ⟨E⟩ := two_level_ending_of_selected_rows hA hN col ac room headCap initialCap visible A
    (fun y hy => support y (by omega) (by omega) (by omega))
    (fun y _ yc ya yc' => support y (by omega) ya yc')
  refine ⟨R, by dsimp [R]; omega, by dsimp [R]; omega, aR.symm, B, ?_, ?_, ?_, ⟨E⟩, ?_,
    selected_stop_of_physical_cut hA gap w k₁ wk₁ kn₁ stop₁,
    selected_stop_of_physical_cut hA slab w k₂ wk₂ kn₂ stop₂⟩
  · simpa only [aR] using A
  · intro y hy
    exact support y (by omega) (by omega) (by omega)
  · intro y _ hy yc ya
    exact support y hy (by omega) yc
  · exact two_level_fitted_ratio_low hA hN col (by dsimp [R]; omega) n0 cutR E

end SkewExistenceAyb.DescLoad
