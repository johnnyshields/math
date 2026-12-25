/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.DescLoad.TurnItem
import SkewExistenceAyb.Boundary.ReachMatch

/-!
# Physical wider-window entrance

The physical item and its actual turn, and the first border comparison needed by
`subsec:cell-open`.  No fitted strip or stationary transition is assumed here.
-/

namespace SkewExistenceAyb.WiderPhysicalWindow

open SkewGluing SkewRestorationClock.Words
open PowerSeries (coeff)

/-- A real positive item with positive `h`-divisible margins supplies the opening
owner and the closing owner on its turn.  Both end cuts belong to these items. -/
theorem actual_owners {A : Diagram} {N a z h : ℕ} (hA : IsConnectedSkew A)
    (hN : span A = N) (item : IsPositiveItem (wordX A) (wordY A) a z)
    (end_lt : z < N) (leftGrid : h ∣ a) (rightGrid : h ∣ N - z)
    :
    ∃ D, ItemOf A a (z - a) D ∧
      ItemOf (rotate A) (N - z) (z - a) (rotate D) ∧
      h ≤ a ∧ h ≤ N - z ∧
      IsCut A (a - 1) ∧ IsCut A z ∧
      IsCut (rotate A) (N - z - 1) ∧ IsCut (rotate A) (N - a) := by
  obtain ⟨D, I⟩ := exists_itemOf hA item (by simpa [hN] using end_lt)
  have az : a + (z - a) = z := by have := item.lt; omega
  have J := DescLoad.itemOf_turn hA hN I
  rw [az] at J
  refine ⟨D, I, J, Nat.le_of_dvd (by have := item.one_le; omega) leftGrid,
    Nat.le_of_dvd (by omega) rightGrid, I.cut_left, ?_, J.cut_left, ?_⟩
  · simpa [az] using I.cut_right
  · have : N - z + (z - a) = N - a := by have := item.lt; omega
    simpa [this] using J.cut_right

/-- A supplied proper wide item is matched, with equal monics and both border
coefficients through the first period, under the actual earlier reach bound.
The two turned items are constructed from those same physical occurrences. -/
theorem separate_margin_matched {F G : Diagram} {N a z b ρ : ℕ}
    (H : Coequal F G N) (reach : H.ReachLE ρ)
    (item : IsPositiveItem (wordX F) (wordY F) a z) (end_lt : z < N)
    (bpos : 0 < b) (wide : 3 * b + ρ ≤ z - a) :
    ∃ D E, ∃ M : Matched (D := D) (D' := E) H a (z - a),
      ItemOf (rotate F) (N - z) (z - a) (rotate D) ∧
      ItemOf (rotate G) (N - z) (z - a) (rotate E) ∧
      (∀ k, k < b → coeff k (M.left.mu H.left) = coeff k (M.right.mu H.right)) ∧
      (∀ k, k < b → coeff k (M.left.nu H.left) = coeff k (M.right.nu H.right)) := by
  have az : a + (z - a) = z := by have := item.lt; omega
  obtain ⟨D, I⟩ := exists_itemOf H.left item (by simpa [H.span_left] using end_lt)
  have item' : IsPositiveItem (wordX F) (wordY F) a (a + (z - a)) := by simpa [az] using item
  obtain ⟨E, M, -⟩ := H.reach_match_item reach I item' (by omega)
  have J := DescLoad.itemOf_turn H.left H.span_left M.left
  have K := DescLoad.itemOf_turn H.right H.span_right M.right
  rw [az] at J K
  exact ⟨D, E, M, J, K, fun k hk => M.reach_mu reach k (by omega),
    fun k hk => M.reach_nu reach k (by omega)⟩

/-- At a real opening, a measured zero on the opening row is exactly the
corresponding vanishing coefficient of the actual far-border gauge. -/
theorem opening_zero_iff_gauge {A D : Diagram} {N a l y : ℕ}
    (hA : IsConnectedSkew A) (hN : span A = N) (I : ItemOf A a l D) (hy : y ≤ l) :
    ent (cM hA hN) a (N - (a + l - y)) = 0 ↔ coeff y (I.mu hA) = 0 := by
  rw [I.opening_row hA hN hy, neg_eq_zero, mul_eq_zero]
  have hn : (chi I.connected)⁻¹ ≠ 0 := inv_ne_zero (chi_ne_zero I.connected)
  simp [hn]

/-- The analogous comparison at the real closing. -/
theorem closing_zero_iff_gauge {A D : Diagram} {N a l x : ℕ}
    (hA : IsConnectedSkew A) (hN : span A = N) (I : ItemOf A a l D) (hx : x ≤ l) :
    ent (cM hA hN) (a + x) (N - (a + l)) = 0 ↔ coeff x (I.nu hA) = 0 := by
  rw [I.closing_col hA hN hx, neg_eq_zero, mul_eq_zero]
  have hn : (chi I.connected)⁻¹ ≠ 0 := inv_ne_zero (chi_ne_zero I.connected)
  simp [hn]

/-- The numerical fit used in the separate-margin short conjugation. -/
theorem separate_margin_fit {b ρ ε C j w : ℕ} (phase : ε < ρ) (rb : ρ < b)
    (wide : 3 * b + ρ ≤ C) (lo : ρ - ε < j) (hi : j ≤ ρ - ε + b)
    (hw : w < b) :
    ρ < j + ε ∧ j + w < 3 * b ∧ j + w < C - ρ ∧
      0 < j - (ρ - ε) ∧ j - (ρ - ε) ≤ b := by omega

/-- A positive off-grid index below the older modulus cannot carry its supported
older coefficient.  This is the first off-grid exclusion in the full-cycle test. -/
theorem older_term_vanishes {R : ℕ → ℕ → HField} {h i j : ℕ}
    (support : ∀ i j, R i j ≠ 0 → h ∣ i ∧ h ∣ j)
    (i0 : 0 < i) (ih : i < h) : R i j = 0 := by
  by_contra ne
  exact (Nat.not_le_of_lt ih) (Nat.le_of_dvd i0 (support i j ne).1)

end SkewExistenceAyb.WiderPhysicalWindow
