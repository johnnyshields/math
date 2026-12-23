/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.NativeActualRelative

/-!
# Every labeled exterior is realized by an actual connected parent

For an exterior `ExtOK p I C lab k` the diagram `(extProfile h hk).cells` is a connected skew diagram
whose first `k` bands are admitted over the baseline board `(I, C)` (`ext_realize`).  The
hypotheses of the actual-diagram theorems are therefore satisfiable for every exterior, and the
exterior is the model of the actual parent.

Sorry-free.
-/

namespace SkewRestorationBash

namespace Recurrence

open SkewGluing SkewRibbonPeriod SkewRibbonPeriod.Response BandUnion PeriodBand HeadCoeff

variable {p k : ℕ} {I C : Finset ℕ} {lab : ℕ → Band}

theorem cells_xi_zero (h : ExtOK p I C lab k) (hk : 0 < k) :
    (cellProfile (extProfile h hk).cells).2.xi 0 = (((k * p - 1 : ℕ) + 1 : ℕ) : ℤ) := by
  have hkp : 0 < k * p := Nat.mul_pos hk h.hp
  rw [cellProfile_cells, extProfile_xi_zero]
  congr 1
  omega

theorem Xw_cells_iff (h : ExtOK p I C lab k) (hk : 0 < k) {x : ℕ} (h1 : 1 ≤ x)
    (h2 : x ≤ k * p - 1) :
    Xw (extProfile h hk).cells (x : ℤ) = 1 ↔ x ∈ unionAt p k (rowsB I lab k) := by
  have hD := (extProfile h hk).isConnectedSkew_cells
  rw [← proper_row_value_iff _ hD (cells_xi_zero h hk) h1 h2, cellProfile_cells]
  exact flagProfile_row_mem _ _ _ _ _ _ _ _ _ _ _ x

theorem Yw_cells_iff (h : ExtOK p I C lab k) (hk : 0 < k) {x : ℕ} (h1 : 1 ≤ x)
    (h2 : x ≤ k * p - 1) :
    Yw (extProfile h hk).cells (x : ℤ) = 1 ↔ x ∈ unionAt p k (colsB C lab k) := by
  have hD := (extProfile h hk).isConnectedSkew_cells
  rw [← proper_col_value_iff _ hD (cells_xi_zero h hk) h1 h2, cellProfile_cells]
  exact flagProfile_col_mem _ _ _ _ _ _ _ _ _ _ _ x h1

theorem bandFlags_cells (h : ExtOK p I C lab k) (hk : 0 < k) {m : ℕ} (hm1 : 1 ≤ m) (hmk : m < k) :
    bandFlags p (extProfile h hk).cells m = (rowsB I lab k m, colsB C lab k m) := by
  classical
  have hp := h.hp
  have hbound : ∀ x, x < p → m * p + x ≤ k * p - 1 := by
    intro x hx
    have : (m + 1) * p ≤ k * p := Nat.mul_le_mul_right _ hmk
    rw [Nat.add_mul] at this
    omega
  have hpos : ∀ x, 1 ≤ m * p + x := by
    intro x
    have : p ≤ m * p := Nat.le_mul_of_pos_left p (by omega)
    omega
  unfold bandFlags
  refine Prod.ext ?_ ?_
  · ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hx, hX⟩
      have hX' : Xw (extProfile h hk).cells (((m * p + x : ℕ)) : ℤ) = 1 := by
        push_cast; exact hX
      obtain ⟨m', hm', z, hz, hzx⟩ := mem_unionAt_iff.mp
        ((Xw_cells_iff h hk (hpos x) (hbound x hx)).mp hX')
      have hzp : z < p := Finset.mem_range.mp (rowsB_subset h m' hz)
      obtain ⟨rfl, rfl⟩ := idx_unique (j := m') (a := m) (y := z) (x := x) hzp hx (by linarith)
      exact hz
    · intro hx
      have hxp : x < p := Finset.mem_range.mp (rowsB_subset h m hx)
      refine ⟨hxp, ?_⟩
      have := (Xw_cells_iff h hk (hpos x) (hbound x hxp)).mpr
        (mem_unionAt_iff.mpr ⟨m, hmk, x, hx, by ring⟩)
      push_cast at this
      exact this
  · ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hx, hY⟩
      have hY' : Yw (extProfile h hk).cells (((m * p + x : ℕ)) : ℤ) = 1 := by
        push_cast; exact hY
      obtain ⟨m', hm', z, hz, hzx⟩ := mem_unionAt_iff.mp
        ((Yw_cells_iff h hk (hpos x) (hbound x hx)).mp hY')
      have hzp : z < p := Finset.mem_range.mp (colsB_subset h m' hz)
      obtain ⟨rfl, rfl⟩ := idx_unique (j := m') (a := m) (y := z) (x := x) hzp hx (by linarith)
      exact hz
    · intro hx
      have hxp : x < p := Finset.mem_range.mp (colsB_subset h m hx)
      refine ⟨hxp, ?_⟩
      have := (Yw_cells_iff h hk (hpos x) (hbound x hxp)).mpr
        (mem_unionAt_iff.mpr ⟨m, hmk, x, hx, by ring⟩)
      push_cast at this
      exact this

theorem baseline_cells (h : ExtOK p I C lab k) (hk : 0 < k) :
    baselineBoard p (extProfile h hk).cells = (I, C) := by
  classical
  have hp := h.hp
  have hkp : p ≤ k * p := Nat.le_mul_of_pos_left p hk
  unfold baselineBoard bandFlags
  refine Prod.ext ?_ ?_
  · ext x
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hx0, hx, hX⟩
      have hX' : Xw (extProfile h hk).cells ((x : ℕ) : ℤ) = 1 := by
        simpa using hX
      obtain ⟨m', hm', z, hz, hzx⟩ := mem_unionAt_iff.mp
        ((Xw_cells_iff h hk (by omega) (by omega)).mp hX')
      have hzp : z < p := Finset.mem_range.mp (rowsB_subset h m' hz)
      obtain ⟨rfl, rfl⟩ := idx_unique (j := m') (a := 0) (y := z) (x := x) hzp hx (by linarith)
      unfold rowsB at hz
      rw [if_pos hm'] at hz
      simpa [bandOf, Band.rows] using hz
    · intro hx
      have hx1 := Finset.mem_Icc.mp (h.hI hx)
      have hxp : x < p := by omega
      have hxk : x ≤ k * p - 1 := by omega
      have hmem : x ∈ unionAt p k (rowsB I lab k) := by
        refine mem_unionAt_iff.mpr ⟨0, hk, x, ?_, by ring⟩
        unfold rowsB; rw [if_pos hk]; simpa [bandOf, Band.rows] using hx
      have := (Xw_cells_iff h hk hx1.1 hxk).mpr hmem
      exact ⟨by omega, hxp, by simpa using this⟩
  · ext x
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hx0, hx, hY⟩
      have hY' : Yw (extProfile h hk).cells ((x : ℕ) : ℤ) = 1 := by
        simpa using hY
      obtain ⟨m', hm', z, hz, hzx⟩ := mem_unionAt_iff.mp
        ((Yw_cells_iff h hk (by omega) (by omega)).mp hY')
      have hzp : z < p := Finset.mem_range.mp (colsB_subset h m' hz)
      obtain ⟨rfl, rfl⟩ := idx_unique (j := m') (a := 0) (y := z) (x := x) hzp hx (by linarith)
      unfold colsB at hz
      rw [if_pos hm'] at hz
      simpa [bandOf, Band.cols] using hz
    · intro hx
      have hx1 := Finset.mem_Icc.mp (h.hC hx)
      have hxp : x < p := by omega
      have hxk : x ≤ k * p - 1 := by omega
      have hmem : x ∈ unionAt p k (colsB C lab k) := by
        refine mem_unionAt_iff.mpr ⟨0, hk, x, ?_, by ring⟩
        unfold colsB; rw [if_pos hk]; simpa [bandOf, Band.cols] using hx
      have := (Yw_cells_iff h hk hx1.1 hxk).mpr hmem
      exact ⟨by omega, hxp, by simpa using this⟩

/-- **Every labeled exterior is realized by an actual connected parent**: the diagram of the
exterior profile is connected, has the baseline board `(I, C)`, and its first `k` bands are
admitted. -/
theorem ext_realize (h : ExtOK p I C lab k) (hk : 0 < k) :
    IsConnectedSkew (extProfile h hk).cells ∧ BandsAdmitted p (extProfile h hk).cells k ∧
      (cellProfile (extProfile h hk).cells).2.xi 0 = (((k * p - 1 : ℕ) + 1 : ℕ) : ℤ) ∧
      k * p ≤ (k * p - 1) + 1 := by
  classical
  have hkp : 0 < k * p := Nat.mul_pos hk h.hp
  refine ⟨(extProfile h hk).isConnectedSkew_cells, ⟨?_, ?_⟩, cells_xi_zero h hk, by omega⟩
  · unfold BaselineOK
    rw [baseline_cells h hk]
    refine ⟨h.hcard, fun x hx => h.hbase x hx, ?_⟩
    unfold PeriodBand.height
    have e1 : C.filter (· ≤ p - 1) = C := Finset.filter_true_of_mem fun x hx => by
      have := Finset.mem_Icc.mp (h.hC hx); omega
    have e2 : I.filter (· ≤ p - 1) = I := Finset.filter_true_of_mem fun x hx => by
      have := Finset.mem_Icc.mp (h.hI hx); omega
    rw [e1, e2, h.hcard]
    simp
  · intro m hm1 hmk
    rw [baseline_cells h hk, bandFlags_cells h hk hm1 hmk]
    exact band_mem_spectrum h hmk

end Recurrence

end SkewRestorationBash
