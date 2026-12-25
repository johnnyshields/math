/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.DescLoad.PriorForceTurnedCompanion
import SkewExistenceAyb.Slab.WindowCopy
import SkewExistenceAyb.ClosingInternal.CrossingPlacement

/-! # A second physical turned column on a common cut slab

Both columns use the same actual initial reference. The translated heads are
compared only inside a genuine common cut block; rows outside that block remain
separate physical data. -/

namespace SkewExistenceAyb.DescLoad

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.ForceInputs SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.Forces SkewExistenceAyb.ClosingColumn SkewExistenceAyb.ClosingInternal

variable {X : Diagram} {N : ℕ} {hX : IsConnectedSkew X} {hN : span X = N}

/-- The rotated input and row at the true suffix date `n+R` are the genuine
transposed original kernel entry, with both subtractions fitted. -/
theorem turned_true_suffix_entry {s n R r : ℕ} (sN : s ≤ N) (date : n + R ≤ s) (rFit : r ≤ s) :
    kernelEntry (isConnectedSkew_rotate hX) (span_turn hN) (N - s + (n + R)) (N - s + r) =
      kernelEntry hX hN (s - r) (s - (n + R)) := by
  have e := kernelEntry_turn (hX := hX) (hN := hN) (span_turn hN)
    (i := s - r) (j := s - (n + R)) (by omega) (by omega)
  simpa only [show N - (s - (n + R)) = N - s + (n + R) by omega,
    show N - (s - r) = N - s + r by omega] using e

/-- The second actual turned head has the same measured residual coefficient
inside a real common slab containing both the row and the input column. -/
theorem turned_columns_equal_on_common_slab {G G' C u L : ℕ} (col : Fin (C + 1))
    (W : CutGap (rotate X) (G + u) L) (W' : CutGap (rotate X) (G' + u) L)
    (fit : u + L ≤ C) (colLo : u ≤ col.val) (colHi : col.val ≤ u + L)
    (words : ∀ x ≤ L, wordX (rotate X) (G + u + x) = wordX (rotate X) (G' + u + x) ∧
      wordY (rotate X) (G + u + x) = wordY (rotate X) (G' + u + x))
    {y : ℕ} (yLo : u ≤ y) (yHi : y ≤ u + L) :
    columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col y =
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col y := by
  let A := rotate X
  let hA : IsConnectedSkew A := isConnectedSkew_rotate hX
  let hAN : span A = N := span_turn hN
  have p0 : G + u - 1 = 0 ∨ IsCut A (G + u - 1) := Or.inr W.before
  have q0 : G' + u - 1 = 0 ∨ IsCut A (G' + u - 1) := Or.inr W'.before
  have wp : IsCut A ((G + u - 1) + (L + 1)) := by
    simpa only [show G + u - 1 + (L + 1) = G + u + L by have := W.pos; omega] using W.after
  have wq : IsCut A ((G' + u - 1) + (L + 1)) := by
    simpa only [show G' + u - 1 + (L + 1) = G' + u + L by have := W'.pos; omega] using W'.after
  have common : ∀ k, 0 < k → k ≤ L + 1 →
      wordX A ((G + u - 1) + k) = wordX A ((G' + u - 1) + k) ∧
      wordY A ((G + u - 1) + k) = wordY A ((G' + u - 1) + k) := by
    intro k k0 kL
    have eq := words (k - 1) (by omega)
    simpa only [show G + u - 1 + k = G + u + (k - 1) by have := W.pos; omega,
      show G' + u - 1 + k = G' + u + (k - 1) by have := W'.pos; omega] using eq
  have entry := Slab.ent_eq_of_cut_words (hF := hA) (hN := hAN) (n := L + 1)
    (p := G + u - 1) (q := G' + u - 1) (i := y - u) (j := col.val - u)
    p0 q0 wp wq common (by omega) (by omega)
  have eqHead : kernelEntry hA hAN (G + y) (G + col.val) =
      kernelEntry hA hAN (G' + y) (G' + col.val) := by
    unfold kernelEntry
    have Gp := W.pos
    have Gp' := W'.pos
    simpa only [show G + u - 1 + 1 + (y - u) = G + y by omega,
      show G' + u - 1 + 1 + (y - u) = G' + y by omega,
      show G + u - 1 + 1 + (col.val - u) = G + col.val by omega,
      show G' + u - 1 + 1 + (col.val - u) = G' + col.val by omega] using entry
  rw [columnDifference, columnDifference, ite_eq_left (by omega), ite_eq_left (by omega), eqHead]

/-- A real second-head slab copied from the initial reference makes its own
measured column zero on the fitted copied interval. -/
theorem turned_second_zero_on_initial_slab {G C u L : ℕ} (col : Fin (C + 1))
    (W : CutGap (rotate X) (G + u) L) (I : CutGap (rotate X) u L)
    (fit : u + L ≤ C) (colLo : u ≤ col.val) (colHi : col.val ≤ u + L)
    (words : ∀ x ≤ L, wordX (rotate X) (G + u + x) = wordX (rotate X) (u + x) ∧
      wordY (rotate X) (G + u + x) = wordY (rotate X) (u + x))
    {y : ℕ} (yLo : u ≤ y) (yHi : y ≤ u + L) :
    columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col y = 0 := by
  have same := turned_columns_equal_on_common_slab (hX := hX) (hN := hN) (G := G) (G' := 0)
    col W (by simpa using I) fit colLo colHi (by simpa using words) yLo yHi
  rw [same]
  simp [columnDifference]

/-- A genuinely changed or zeroed second-column weight must lie outside the
physically copied slab. This includes either low-strip side explicitly. -/
theorem differing_turned_weight_outside_common_slab {G G' C u L : ℕ} (col : Fin (C + 1))
    (W : CutGap (rotate X) (G + u) L) (W' : CutGap (rotate X) (G' + u) L)
    (fit : u + L ≤ C) (colLo : u ≤ col.val) (colHi : col.val ≤ u + L)
    (words : ∀ x ≤ L, wordX (rotate X) (G + u + x) = wordX (rotate X) (G' + u + x) ∧
      wordY (rotate X) (G + u + x) = wordY (rotate X) (G' + u + x))
    {y : ℕ} (different : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col y ≠
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col y) :
    y < u ∨ u + L < y := by
  by_contra no
  push Not at no
  exact different (turned_columns_equal_on_common_slab (hX := hX) (hN := hN) col W W' fit colLo colHi
    words no.1 no.2)

/-- The positioned crossing comparison constructs the second measured head with
the same actual initial reference. Within its fitted upper slab, a differing
weight is possible only at the genuine width-`c` corner whose start lies on `D`. -/
theorem positioned_second_column_corner {G G' C B c D : ℕ} (col : Fin (C + 1))
    (placed : PlacedSlabs (isConnectedSkew_rotate hX) (span_turn hN) G G' B c D)
    {y : ℕ} (yc : c < y) (ycol : y ≤ col.val) (colB : col.val < B)
    (different : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col y ≠
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col y) :
    G + col.val < N ∧ G' + col.val < N ∧ col.val = y + c ∧ D ∣ y := by
  have fit : y ≤ C := by have := col.isLt; omega
  have physical : kernelEntry (isConnectedSkew_rotate hX) (span_turn hN) (G + y) (G + col.val) ≠
      kernelEntry (isConnectedSkew_rotate hX) (span_turn hN) (G' + y) (G' + col.val) := by
    intro same
    apply different
    rw [columnDifference, columnDifference, ite_eq_left fit, ite_eq_left fit, same]
  have corner := placed.visible y col.val yc ycol colB physical
  have gN : G + B - 1 < N := by
    have e := placed.stop.1
    rw [span_turn hN] at e
    exact e
  have g'N : G' + B - 1 < N := by
    have e := placed.stop'.1
    rw [span_turn hN] at e
    exact e
  exact ⟨by omega, by omega, corner.1, corner.2⟩

/-- In one genuinely positioned width-`c` slab, two distinct upper weights
cannot both differ between the two measured heads. Thus any second exceptional
weight in the ordered sum must come from outside this fitted slab or from a
different physical comparison. -/
theorem positioned_slab_at_most_one_exception {G G' C B c D : ℕ} (col : Fin (C + 1))
    (placed : PlacedSlabs (isConnectedSkew_rotate hX) (span_turn hN) G G' B c D)
    {p q : ℕ} (pc : c < p) (qc : c < q) (pcol : p ≤ col.val) (qcol : q ≤ col.val)
    (colB : col.val < B)
    (diffP : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col p ≠
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col p)
    (diffQ : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col q ≠
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col q) :
    p = q := by
  have a := positioned_second_column_corner (hX := hX) (hN := hN) col placed pc pcol colB diffP
  have b := positioned_second_column_corner (hX := hX) (hN := hN) col placed qc qcol colB diffQ
  omega

/-- The positioned slab pays every intermediate residual except its one corner.
The only other inputs to a complete ordered-column comparison are the actual
low-side and post-column comparisons. -/
theorem positioned_second_column_residual {G G' C B c D K p q : ℕ} (col : Fin (C + 1))
    (placed : PlacedSlabs (isConnectedSkew_rotate hX) (span_turn hN) G G' B c D)
    (colB : col.val < B)
    (low : ∀ y, 0 < y → y ≤ c → y ≤ K → y ≠ p → y ≠ q →
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col y =
        columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col y)
    (post : ∀ y, col.val < y → y ≤ K → y ≠ p → y ≠ q →
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col y =
        columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col y)
    (corner : ∀ y, c < y → y ≤ col.val → col.val = y + c → D ∣ y → y = p ∨ y = q) :
    ∀ y ∈ Ioc 0 K, y ≠ p → y ≠ q →
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col y =
        columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col y := by
  intro y hy np nq
  have hy' := mem_Ioc.1 hy
  by_cases yl : y ≤ c
  · exact low y hy'.1 yl hy'.2 np nq
  by_cases yh : col.val < y
  · exact post y yh hy'.2 np nq
  by_contra different
  have placement := positioned_second_column_corner (hX := hX) (hN := hN) col placed
    (by omega) (by omega) colB different
  rcases corner y (by omega) (by omega) placement.2.2.1 placement.2.2.2 with eq | eq
  · exact np eq
  · exact nq eq

/-- In the fitted positioned branch, the actual second column is zero at the
two retained rows by its own cut-mask copy. The two ordered column sums then
cancel every other row, using the positioned corner and the explicit low/post
comparisons. -/
theorem positioned_two_retained_ordered_equation {G G' C B c D e z x t p q u L : ℕ}
    (col : Fin (C + 1)) (Q : ℕ → ZMod B → HField)
    (placed : PlacedSlabs (isConnectedSkew_rotate hX) (span_turn hN) G G' B c D)
    (colB : col.val < B) (KB : x + t < B) (fitK : x + t ≤ C)
    (first : ColumnDirections B c e z x Q
      (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col))
    (second : ColumnDirections B c e z x Q
      (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col))
    (tz : t < z) (h : ℤ)
    (h₁ : 1 ≤ (e : ℤ) + h) (h₂ : (e : ℤ) + h ≤ B)
    (h₃ : 0 < (x + t : ℤ) + h) (h₄ : (x + t : ℤ) + h < B + ((c : ℤ) - e))
    (h₅ : ¬(B : ℤ) ∣ (x + t : ℤ) + h) (h₆ : (e : ℤ) + h ≠ c)
    (p0 : 0 < p) (pK : p ≤ x + t) (q0 : 0 < q) (qK : q ≤ x + t) (pq : p ≠ q)
    (W : CutGap (rotate X) (G' + u) L) (I : CutGap (rotate X) u L)
    (fitBlock : u + L ≤ C) (colLo : u ≤ col.val) (colHi : col.val ≤ u + L)
    (pLo : u ≤ p) (pHi : p ≤ u + L) (qLo : u ≤ q) (qHi : q ≤ u + L)
    (words : ∀ r ≤ L, wordX (rotate X) (G' + u + r) = wordX (rotate X) (u + r) ∧
      wordY (rotate X) (G' + u + r) = wordY (rotate X) (u + r))
    (low : ∀ y, 0 < y → y ≤ c → y ≤ x + t → y ≠ p → y ≠ q →
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col y =
        columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col y)
    (post : ∀ y, col.val < y → y ≤ x + t → y ≠ p → y ≠ q →
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col y =
        columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col y)
    (corner : ∀ y, c < y → y ≤ col.val → col.val = y + c → D ∣ y → y = p ∨ y = q) :
    columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col p *
        (Q (x + t - p) ((h : ZMod B) + p) - Q (x + t - p) (h : ZMod B)) +
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col q *
        (Q (x + t - q) ((h : ZMod B) + q) - Q (x + t - q) (h : ZMod B)) = 0 := by
  have zeroP := turned_second_zero_on_initial_slab (hX := hX) (hN := hN) col W I fitBlock
    colLo colHi words pLo pHi
  have zeroQ := turned_second_zero_on_initial_slab (hX := hX) (hN := hN) col W I fitBlock
    colLo colHi words qLo qHi
  have rest := positioned_second_column_residual (hX := hX) (hN := hN) col placed colB low post corner
  have firstN : G + (x + t) ≤ N := by
    have e := placed.stop.1
    rw [span_turn hN] at e
    omega
  have secondN : G' + (x + t) ≤ N := by
    have e := placed.stop'.1
    rw [span_turn hN] at e
    omega
  have result := turned_ordered_columns_clear_residual (hX := hX) (hN := hN)
    col col Q fitK fitK firstN secondN first second tz h h₁ h₂ h₃ h₄ h₅ h₆
    p0 pK q0 qK pq zeroP zeroQ rest
  exact result.2.2.2.2

/-- In the fitted positioned slab, two distinct nonzero weights cannot both be
zeroed in the second head unless at least one lies in the unmeasured low side. -/
theorem two_zeroed_turned_weights_require_low_side {G G' C B c D : ℕ} (col : Fin (C + 1))
    (placed : PlacedSlabs (isConnectedSkew_rotate hX) (span_turn hN) G G' B c D)
    {p q : ℕ} (pq : p ≠ q) (pcol : p ≤ col.val) (qcol : q ≤ col.val) (colB : col.val < B)
    (firstP : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col p ≠ 0)
    (firstQ : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col q ≠ 0)
    (secondP : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col p = 0)
    (secondQ : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col q = 0) :
    p ≤ c ∨ q ≤ c := by
  by_contra notLow
  push Not at notLow
  have dp : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col p ≠
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col p := by
    intro e
    exact firstP (e.trans secondP)
  have dq : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col q ≠
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G' C col q := by
    intro e
    exact firstQ (e.trans secondQ)
  exact pq (positioned_slab_at_most_one_exception (hX := hX) (hN := hN) col placed
    (by omega) (by omega) pcol qcol colB dp dq)

end SkewExistenceAyb.DescLoad
