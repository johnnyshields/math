/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedLiveMatePlaced
import SkewRestorationBash.OrdinaryAsymmetricDriver
import SkewRestorationBash.OrdinaryConnectedWindowAtlas

/-!
# The beta lists of a window head are the beta lists of the window board

A window of a read at a pin carries the words of a connected board `U` of span `w`.  The flags of
the head `E` read off that window, the positions of the window that are proper rows (columns) of
the whole read, are the positions where the words of `U` are one.  So the row labels of `E`,
completed by the span, are the beta list `X` of `U`, and its column labels, completed by the
normalizing zero, are the beta list `Y` of `U`.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (rowPos colPos rowPos_cast colPos_cast rowSet colSet)

section Flags

variable {w : ℕ}

/-- The top row of a normalized board of span `w` is `w`. -/
theorem mixed_live_row_zero {r : ℕ} (E : BetaDiagram (r + 1))
    (hEn : E.col (Fin.last r) = 0) (hEw : SkewCoframeRigidity.Coframe.span E = w) :
    E.row 0 = (w : ℤ) := by
  have h1 : E.col (Fin.last r) < E.row (Fin.last r) := E.row_nonempty _
  have h2 := E.row_strictAnti.antitone (Fin.zero_le (Fin.last r))
  have h3 : (0 : ℤ) ≤ E.row 0 - E.col (Fin.last r) := by omega
  have h4 : (SkewCoframeRigidity.Coframe.span E : ℤ) = E.row 0 - E.col (Fin.last r) :=
    Int.toNat_of_nonneg h3
  rw [hEw] at h4
  rw [hEn] at h4
  omega

/-- The row labels of a normalized board of span `w`, completed by `w`, are the values of its
row function. -/
theorem mixed_live_row_label_mem {r : ℕ} (E : BetaDiagram (r + 1))
    (hEn : E.col (Fin.last r) = 0) (hEw : SkewCoframeRigidity.Coframe.span E = w) (x : ℕ) :
    x ∈ insert w (rowSet E) ↔ (x : ℤ) ∈ Set.range E.row := by
  have h0 := mixed_live_row_zero E hEn hEw
  constructor
  · intro hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨0, h0⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      refine ⟨i.succ, ?_⟩
      have := rowPos_cast E i
      rw [hEn, sub_zero] at this
      exact this.symm
  · rintro ⟨i, hi⟩
    refine Fin.cases ?_ (fun k hk => ?_) i hi
    · intro hi
      rw [h0] at hi
      exact Finset.mem_insert.mpr (Or.inl (Int.ofNat_inj.mp hi.symm))
    · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, ?_⟩)
      have := rowPos_cast E k
      rw [hEn, sub_zero] at this
      exact Int.ofNat_inj.mp (this.trans hk)

/-- The column labels of a normalized board, completed by `0`, are the values of its column
function. -/
theorem mixed_live_col_label_mem {r : ℕ} (E : BetaDiagram (r + 1))
    (hEn : E.col (Fin.last r) = 0) (y : ℕ) :
    y ∈ insert 0 (colSet E) ↔ (y : ℤ) ∈ Set.range E.col := by
  constructor
  · intro hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact ⟨Fin.last r, by rw [hEn]; rfl⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
      refine ⟨j.castSucc, ?_⟩
      have := colPos_cast E j
      rw [hEn, sub_zero] at this
      exact this.symm
  · rintro ⟨i, hi⟩
    refine Fin.lastCases ?_ (fun k hk => ?_) i hi
    · intro hi
      rw [hEn] at hi
      exact Finset.mem_insert.mpr (Or.inl (Int.ofNat_inj.mp hi.symm))
    · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, ?_⟩)
      have := colPos_cast E k
      rw [hEn, sub_zero] at this
      exact Int.ofNat_inj.mp (this.trans hk)

/-- Labels of a normalized board of span `w` lie in `[0, w]`. -/
theorem mixed_live_labels_le {r : ℕ} (E : BetaDiagram (r + 1))
    (hEn : E.col (Fin.last r) = 0) (hEw : SkewCoframeRigidity.Coframe.span E = w) :
    (∀ i, 0 ≤ E.row i ∧ E.row i ≤ w) ∧ (∀ i, 0 ≤ E.col i ∧ E.col i ≤ w) := by
  have h0 := mixed_live_row_zero E hEn hEw
  have hrow (i : Fin (r + 1)) : 0 ≤ E.row i ∧ E.row i ≤ w := by
    have a := E.row_strictAnti.antitone (Fin.zero_le i)
    have b := E.row_nonempty i
    have c := E.col_strictAnti.antitone (Fin.le_last i)
    omega
  refine ⟨hrow, fun i => ?_⟩
  have a := (hrow i).2
  have b := E.row_nonempty i
  have c := E.col_strictAnti.antitone (Fin.le_last i)
  omega

/-- **The beta lists of a window head.**  If the window of the read `D` at the pin `j` carries the
words of a connected board `U` of span `w`, and the head `E` (normalized, of span `w`) has the
positions of the window that are proper rows and columns of the whole read as its row and column
labels, then the row labels of `E`, completed by `w`, are the beta list `X` of `U`, and its column
labels, completed by `0`, are the beta list `Y` of `U`. -/
theorem mixed_live_flags_of_window_ranges {N p j : ℕ} (D : NoTailRead N)
    (hD : IsConnectedSkew D.diagram) {U : Diagram} (hU : IsConnectedSkew U) (hUw : span U = w)
    (hjp : 0 < j * p) (hJ : j * p + (w + 1) ≤ N + 1)
    (hword : ∀ k : ℕ, k ≤ w → Xw D.diagram ((j * p + k : ℕ) : ℤ) = Xw U k ∧
      Yw D.diagram ((j * p + k : ℕ) : ℤ) = Yw U k)
    {r : ℕ} (E : BetaDiagram (r + 1)) (hEn : E.col (Fin.last r) = 0)
    (hEw : SkewCoframeRigidity.Coframe.span E = w)
    (hrows : ∀ x : Fin (w + 1), strideWindow hJ x ∈ Set.range
        (wholeProperRows (cellProfile D.diagram).2 D.top) ↔ (x.val : ℤ) ∈ Set.range E.row)
    (hcols : ∀ x : Fin (w + 1), strideWindow hJ x ∈ Set.range
        (wholeProperCols (cellProfile D.diagram).2 D.top) ↔ (x.val : ℤ) ∈ Set.range E.col) :
    (∀ x : ℕ, x ∈ insert w (rowSet E) ↔ (x : ℤ) ∈ betaX U) ∧
      (∀ y : ℕ, y ∈ insert 0 (colSet E) ↔ (y : ℤ) ∈ betaY U) := by
  obtain ⟨hr, hc⟩ := mixed_live_labels_le E hEn hEw
  have hspD : (span D.diagram : ℤ) = ((N + 1 : ℕ) : ℤ) := by
    rw [SkewRibbonPeriod.span_eq_xi_zero hD, D.top]
  have hspU : 1 ≤ (span U : ℤ) := span_pos hU
  have hUw' : (span U : ℤ) = w := by exact_mod_cast hUw
  have hbound (x : ℕ) (hx : x ≤ w) : j * p + x ≤ N := by omega
  constructor
  · intro x
    rw [mixed_live_row_label_mem E hEn hEw, mem_betaX_iff_Xw hU]
    constructor
    · rintro ⟨i, hi⟩
      have hx : x ≤ w := by have := (hr i).2; omega
      have hx' : x < w + 1 := by omega
      have h := (hrows ⟨x, hx'⟩).mpr ⟨i, hi⟩
      have hd := (driver_proper_flags D (strideWindow hJ ⟨x, hx'⟩)
        (by change 0 < j * p + x; omega)).1.mp h
      have hv : ((strideWindow hJ ⟨x, hx'⟩).val : ℤ) = ((j * p + x : ℕ) : ℤ) := rfl
      rw [hv, mem_betaX_iff_Xw hD] at hd
      have hw := (hword x hx).1
      rw [hw] at hd
      refine ⟨?_, by omega, hd.2.2⟩
      by_contra hn
      have hx0 : x = 0 := by omega
      rw [hx0] at hd
      have := hd.2.2
      simp [Xw_zero] at this
    · rintro ⟨h1, h2, h3⟩
      have hx : x ≤ w := by omega
      have hx' : x < w + 1 := by omega
      apply (hrows ⟨x, hx'⟩).mp
      apply (driver_proper_flags D (strideWindow hJ ⟨x, hx'⟩)
        (by change 0 < j * p + x; omega)).1.mpr
      have hv : ((strideWindow hJ ⟨x, hx'⟩).val : ℤ) = ((j * p + x : ℕ) : ℤ) := rfl
      rw [hv, mem_betaX_iff_Xw hD]
      refine ⟨by omega, by rw [hspD]; have := hbound x hx; omega, ?_⟩
      rw [(hword x hx).1]
      exact h3
  · intro y
    rw [mixed_live_col_label_mem E hEn, mem_betaY_iff_Yw hU]
    constructor
    · rintro ⟨i, hi⟩
      have hy : y ≤ w := by have := (hc i).2; omega
      have hy' : y < w + 1 := by omega
      have h := (hcols ⟨y, hy'⟩).mpr ⟨i, hi⟩
      have hd := (driver_proper_flags D (strideWindow hJ ⟨y, hy'⟩)
        (by change 0 < j * p + y; omega)).2.mp h
      have hv : ((strideWindow hJ ⟨y, hy'⟩).val : ℤ) = ((j * p + y : ℕ) : ℤ) := rfl
      rw [hv, mem_betaY_iff_Yw hD] at hd
      have hw := (hword y hy).2
      rw [hw] at hd
      refine ⟨by omega, ?_, hd.2.2⟩
      by_contra hn
      have hyw : y = w := by omega
      have h3 : Yw U (span U : ℤ) = 0 := Yw_span hspU
      have h4 : (y : ℤ) = (span U : ℤ) := by omega
      rw [h4] at hd
      omega
    · rintro ⟨h1, h2, h3⟩
      have hy : y ≤ w := by omega
      have hy' : y < w + 1 := by omega
      apply (hcols ⟨y, hy'⟩).mp
      apply (driver_proper_flags D (strideWindow hJ ⟨y, hy'⟩)
        (by change 0 < j * p + y; omega)).2.mpr
      have hv : ((strideWindow hJ ⟨y, hy'⟩).val : ℤ) = ((j * p + y : ℕ) : ℤ) := rfl
      rw [hv, mem_betaY_iff_Yw hD]
      refine ⟨by omega, by rw [hspD]; have := hbound y hy; omega, ?_⟩
      rw [(hword y hy).2]
      exact h3

end Flags

end SkewRestorationBash
