/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.DescLoad.PriorForceSecondColumn
import SkewExistenceAyb.DescLoad.Turned

/-! # The low side of a positioned turned comparison

The actual after-cuts of the two placed slabs kill their low-to-high kernel
entries. A real cut at the same level in the initial reference kills the
corresponding initial entry too. -/

namespace SkewExistenceAyb.DescLoad

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.ForceInputs SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.Forces SkewExistenceAyb.ClosingColumn SkewExistenceAyb.ClosingInternal

variable {X : Diagram} {N : ℕ} {hX : IsConnectedSkew X} {hN : span X = N}

/-- The genuine two slab after-cuts pay the low-side residual even when the
initial reference is not cut: both measured weights are the same negative
initial kernel entry. This may be nonzero and is not discarded. -/
theorem positioned_low_common_initial_read {G G' C B c D : ℕ} (col : Fin (C + 1))
    (placed : PlacedSlabs (isConnectedSkew_rotate hX) (span_turn hN) G G' B c D)
    (colB : col.val < B) (ccol : c < col.val) {y : ℕ} (yc : y ≤ c) :
    columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col y =
        -kernelEntry (isConnectedSkew_rotate hX) (span_turn hN) y col.val ∧
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col y =
        -kernelEntry (isConnectedSkew_rotate hX) (span_turn hN) y col.val := by
  let hA := isConnectedSkew_rotate hX
  let hAN := span_turn hN
  have Gspan : G + B - 1 < N := by
    have e := placed.stop.1
    rw [span_turn hN] at e
    exact e
  have G'span : G' + B - 1 < N := by
    have e := placed.stop'.1
    rw [span_turn hN] at e
    exact e
  have gN : G + col.val ≤ N := by omega
  have g'N : G' + col.val ≤ N := by omega
  have yC : y ≤ C := by have := col.isLt; omega
  have zG : kernelEntry hA hAN (G + y) (G + col.val) = 0 :=
    kernelEntry_eq_zero_of_cut hA hAN placed.after (by omega) (by omega) gN
  have zG' : kernelEntry hA hAN (G' + y) (G' + col.val) = 0 :=
    kernelEntry_eq_zero_of_cut hA hAN placed.after' (by omega) (by omega) g'N
  constructor <;> simp only [columnDifference, ite_eq_left yC, zG, zG', zero_sub]

/-- All fitted low-direction summands agree as a weighted sum. They need not
vanish individually; both physical columns carry the same initial load. -/
theorem positioned_low_weighted_sum_equal {G G' C B c D K : ℕ} (col : Fin (C + 1))
    (placed : PlacedSlabs (isConnectedSkew_rotate hX) (span_turn hN) G G' B c D)
    (colB : col.val < B) (ccol : c < col.val) (Q : ℕ → ZMod B → HField) (h : ZMod B)
    (T : Finset ℕ) (low : ∀ y ∈ T, y ≤ c) :
    (∑ y ∈ T, columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col y *
      (Q (K - y) (h + y) - Q (K - y) h)) =
    (∑ y ∈ T, columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col y *
      (Q (K - y) (h + y) - Q (K - y) h)) := by
  refine sum_congr rfl fun y hy => ?_
  have read := positioned_low_common_initial_read (hX := hX) (hN := hN) col placed colB ccol (low y hy)
  rw [read.1, read.2]

/-- The only possible changed fitted pre-column weight is the single positioned
crossing; the low side agrees even without a cut on the initial reference. -/
theorem positioned_precolumn_difference_is_corner {G G' C B c D : ℕ} (col : Fin (C + 1))
    (placed : PlacedSlabs (isConnectedSkew_rotate hX) (span_turn hN) G G' B c D)
    (colB : col.val < B) (ccol : c < col.val) {y : ℕ} (ycol : y ≤ col.val)
    (different : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col y ≠
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col y) :
    c < y ∧ col.val = y + c ∧ D ∣ y := by
  have yc : c < y := by
    by_contra no
    have low := positioned_low_common_initial_read (hX := hX) (hN := hN) col placed colB ccol
      (y := y) (by omega)
    exact different (low.1.trans low.2.symm)
  have corner := positioned_second_column_corner (hX := hX) (hN := hN) col placed yc ycol colB different
  exact ⟨yc, corner.2.2.1, corner.2.2.2⟩

/-- At a true ordered direction whose entire sum lies before the input column,
the low terms cancel and the single possible crossing satisfies its exact
one-term equation. An active crossing forces its measured increment to vanish. -/
theorem positioned_ordered_single_corner {G G' C B c D e z x t : ℕ}
    (col : Fin (C + 1)) (Q : ℕ → ZMod B → HField)
    (placed : PlacedSlabs (isConnectedSkew_rotate hX) (span_turn hN) G G' B c D)
    (colB : col.val < B) (ccol : c < col.val)
    (fit : x + t ≤ col.val) (cornerPos : 0 < col.val - c)
    (cornerFit : col.val - c ≤ x + t)
    (first : ColumnDirections B c e z x Q
      (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col))
    (second : ColumnDirections B c e z x Q
      (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col))
    (tz : t < z) (h : ℤ)
    (h₁ : 1 ≤ (e : ℤ) + h) (h₂ : (e : ℤ) + h ≤ B)
    (h₃ : 0 < (x + t : ℤ) + h) (h₄ : (x + t : ℤ) + h < B + ((c : ℤ) - e))
    (h₅ : ¬(B : ℤ) ∣ (x + t : ℤ) + h) (h₆ : (e : ℤ) + h ≠ c) :
    let p := col.val - c
    ((columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col p -
       columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col p) *
      (Q (x + t - p) ((h : ZMod B) + p) - Q (x + t - p) (h : ZMod B)) = 0) ∧
    (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col p ≠
       columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col p →
      Q (x + t - p) ((h : ZMod B) + p) = Q (x + t - p) (h : ZMod B)) := by
  let W := columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col
  let V := columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col
  let p := col.val - c
  let F : ℕ → HField := fun y => (W y - V y) *
    (Q (x + t - y) ((h : ZMod B) + y) - Q (x + t - y) (h : ZMod B))
  have e₁ := first t tz h h₁ h₂ h₃ h₄ h₅ h₆
  have e₂ := second t tz h h₁ h₂ h₃ h₄ h₅ h₆
  have total : ∑ y ∈ Ioc 0 (x + t), F y = 0 := by
    dsimp [F]
    simp only [sub_mul, sum_sub_distrib]
    exact sub_eq_zero.mpr (e₁.trans e₂.symm)
  have pmem : p ∈ Ioc 0 (x + t) := mem_Ioc.2 ⟨cornerPos, cornerFit⟩
  have isolated : (∑ y ∈ Ioc 0 (x + t), F y) = F p := by
    refine sum_eq_single p (fun y hy neq => ?_) (fun np => (np pmem).elim)
    by_cases same : W y = V y
    · simp only [F, same, sub_self, zero_mul]
    · have hy' := mem_Ioc.1 hy
      have cross := positioned_precolumn_difference_is_corner (hX := hX) (hN := hN) col placed
        colB ccol (y := y) (by omega) same
      have : y = p := by dsimp [p]; omega
      exact (neq this).elim
  rw [isolated] at total
  have one : (W p - V p) *
      (Q (x + t - p) ((h : ZMod B) + p) - Q (x + t - p) (h : ZMod B)) = 0 := total
  refine ⟨one, ?_⟩
  intro active
  exact sub_eq_zero.mp ((mul_eq_zero.mp one).resolve_left (sub_ne_zero.mpr active))

/-- Beyond the input column, the full ordered comparison has exactly one
positioned corner plus the *entire* physical post-column residual. No post
or low term is discarded. -/
theorem positioned_ordered_corner_plus_post {G G' C B c D e z x t : ℕ}
    (col : Fin (C + 1)) (Q : ℕ → ZMod B → HField)
    (placed : PlacedSlabs (isConnectedSkew_rotate hX) (span_turn hN) G G' B c D)
    (colB : col.val < B) (ccol : c < col.val) (after : col.val ≤ x + t)
    (first : ColumnDirections B c e z x Q
      (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col))
    (second : ColumnDirections B c e z x Q
      (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col))
    (tz : t < z) (h : ℤ)
    (h₁ : 1 ≤ (e : ℤ) + h) (h₂ : (e : ℤ) + h ≤ B)
    (h₃ : 0 < (x + t : ℤ) + h) (h₄ : (x + t : ℤ) + h < B + ((c : ℤ) - e))
    (h₅ : ¬(B : ℤ) ∣ (x + t : ℤ) + h) (h₆ : (e : ℤ) + h ≠ c) :
    let p := col.val - c
    (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col p -
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col p) *
        (Q (x + t - p) ((h : ZMod B) + p) - Q (x + t - p) (h : ZMod B)) +
    (∑ y ∈ Ioc col.val (x + t),
      (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col y -
        columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col y) *
        (Q (x + t - y) ((h : ZMod B) + y) - Q (x + t - y) (h : ZMod B))) = 0 := by
  let W := columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col
  let V := columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col
  let p := col.val - c
  let F : ℕ → HField := fun y => (W y - V y) *
    (Q (x + t - y) ((h : ZMod B) + y) - Q (x + t - y) (h : ZMod B))
  have e₁ := first t tz h h₁ h₂ h₃ h₄ h₅ h₆
  have e₂ := second t tz h h₁ h₂ h₃ h₄ h₅ h₆
  have total : ∑ y ∈ Ioc 0 (x + t), F y = 0 := by
    dsimp [F]
    simp only [sub_mul, sum_sub_distrib]
    exact sub_eq_zero.mpr (e₁.trans e₂.symm)
  have split : Ioc 0 (x + t) = Ioc 0 col.val ∪ Ioc col.val (x + t) := by
    ext y
    simp only [mem_Ioc, mem_union]
    omega
  have disj : Disjoint (Ioc 0 col.val) (Ioc col.val (x + t)) := by
    apply disjoint_left.2
    intro y ha hb
    have a := mem_Ioc.1 ha
    have b := mem_Ioc.1 hb
    omega
  rw [split, sum_union disj] at total
  have pmem : p ∈ Ioc 0 col.val := mem_Ioc.2 ⟨by dsimp [p]; omega, Nat.sub_le _ _⟩
  have isolated : (∑ y ∈ Ioc 0 col.val, F y) = F p := by
    refine sum_eq_single p (fun y hy neq => ?_) (fun np => (np pmem).elim)
    by_cases same : W y = V y
    · simp only [F, same, sub_self, zero_mul]
    · have hy' := mem_Ioc.1 hy
      have cross := positioned_precolumn_difference_is_corner (hX := hX) (hN := hN) col placed
        colB ccol (y := y) hy'.2 same
      have : y = p := by dsimp [p]; omega
      exact (neq this).elim
  rw [isolated] at total
  exact total

/-- The common low weight is the negative of the actual reflected original-kernel
entry at `(N−col,N−y)`. It is not presumed to vanish. -/
theorem positioned_low_reflected_read {G G' C B c D : ℕ} (col : Fin (C + 1))
    (placed : PlacedSlabs (isConnectedSkew_rotate hX) (span_turn hN) G G' B c D)
    (colB : col.val < B) (ccol : c < col.val) {y : ℕ} (yc : y ≤ c) :
    columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col y =
        -kernelEntry hX hN (N - col.val) (N - y) ∧
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col y =
        -kernelEntry hX hN (N - col.val) (N - y) := by
  have low := positioned_low_common_initial_read (hX := hX) (hN := hN) col placed colB ccol yc
  have gN : G + col.val < N := by
    have e := placed.stop.1
    rw [span_turn hN] at e
    omega
  have colN : col.val ≤ N := by omega
  have yN : y ≤ N := by omega
  have read := kernelEntry_turn (hX := hX) (hN := hN) (span_turn hN)
    (i := N - col.val) (j := N - y) (by omega) (by omega)
  rw [show N - (N - y) = y by omega, show N - (N - col.val) = col.val by omega] at read
  simpa only [read] using low

/-- For the same-reference positioned pair, two distinct nonzero selected
weights below the input column cannot both be absent from the second head:
the low side is common and the upper slab has at most one crossing. -/
theorem positioned_two_distinct_zeroed_impossible {G G' C B c D : ℕ} (col : Fin (C + 1))
    (placed : PlacedSlabs (isConnectedSkew_rotate hX) (span_turn hN) G G' B c D)
    (colB : col.val < B) (ccol : c < col.val)
    {p q : ℕ} (pq : p ≠ q) (pcol : p ≤ col.val) (qcol : q ≤ col.val)
    (firstP : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col p ≠ 0)
    (firstQ : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col q ≠ 0)
    (secondP : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col p = 0)
    (secondQ : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col q = 0) : False := by
  rcases two_zeroed_turned_weights_require_low_side (hX := hX) (hN := hN) col placed pq pcol qcol
      colB firstP firstQ secondP secondQ with hp | hq
  · have e := positioned_low_common_initial_read (hX := hX) (hN := hN) col placed colB ccol hp
    exact firstP (e.1.trans (e.2.symm.trans secondP))
  · have e := positioned_low_common_initial_read (hX := hX) (hN := hN) col placed colB ccol hq
    exact firstQ (e.1.trans (e.2.symm.trans secondQ))

/-- If the reference has the same real cut as the two positioned heads, each
low-to-high entry vanishes separately. This pays the whole actual low residual. -/
theorem positioned_low_zero_of_reference_cut {G G' C B c D : ℕ} (col : Fin (C + 1))
    (placed : PlacedSlabs (isConnectedSkew_rotate hX) (span_turn hN) G G' B c D)
    (colB : col.val < B) (ccol : c < col.val) (initialCut : IsCut (rotate X) c)
    {y : ℕ} (yc : y ≤ c) :
    columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col y = 0 ∧
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col y = 0 := by
  let hA := isConnectedSkew_rotate hX
  let hAN := span_turn hN
  have Gspan : G + B - 1 < N := by
    have e := placed.stop.1
    rw [span_turn hN] at e
    exact e
  have G'span : G' + B - 1 < N := by
    have e := placed.stop'.1
    rw [span_turn hN] at e
    exact e
  have gN : G + col.val ≤ N := by omega
  have g'N : G' + col.val ≤ N := by omega
  have cN : col.val ≤ N := by omega
  have yC : y ≤ C := by have := col.isLt; omega
  have zG : kernelEntry hA hAN (G + y) (G + col.val) = 0 :=
    kernelEntry_eq_zero_of_cut hA hAN placed.after (by omega) (by omega) gN
  have zG' : kernelEntry hA hAN (G' + y) (G' + col.val) = 0 :=
    kernelEntry_eq_zero_of_cut hA hAN placed.after' (by omega) (by omega) g'N
  have zI : kernelEntry hA hAN y col.val = 0 :=
    kernelEntry_eq_zero_of_cut hA hAN initialCut (by omega) (by omega) cN
  constructor <;> simp only [columnDifference, ite_eq_left yC, zG, zG', zI, sub_self]

/-- Consequently this full low-cut shortcut is incompatible with the distinct
nonzero two-weight branch: the genuinely active low read must cross an uncut
reference, or be supplied by a different physical comparison. -/
theorem two_active_weights_forbid_reference_cut {G G' C B c D : ℕ} (col : Fin (C + 1))
    (placed : PlacedSlabs (isConnectedSkew_rotate hX) (span_turn hN) G G' B c D)
    (colB : col.val < B) (ccol : c < col.val)
    {p q : ℕ} (pq : p ≠ q) (pcol : p ≤ col.val) (qcol : q ≤ col.val)
    (firstP : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col p ≠ 0)
    (firstQ : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col q ≠ 0)
    (secondP : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col p = 0)
    (secondQ : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col q = 0) :
    ¬ IsCut (rotate X) c := by
  intro cut
  rcases two_zeroed_turned_weights_require_low_side (hX := hX) (hN := hN) col placed pq pcol qcol
      colB firstP firstQ secondP secondQ with hp | hq
  · exact firstP ((positioned_low_zero_of_reference_cut (hX := hX) (hN := hN) col placed colB ccol cut hp).1)
  · exact firstQ ((positioned_low_zero_of_reference_cut (hX := hX) (hN := hN) col placed colB ccol cut hq).1)

end SkewExistenceAyb.DescLoad
