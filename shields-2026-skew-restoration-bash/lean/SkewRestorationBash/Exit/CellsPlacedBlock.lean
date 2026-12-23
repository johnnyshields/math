/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsNodeCut
import SkewRestorationBash.Exit.CellsBoardLastColumn
import SkewRestorationBash.Exit.CellsPlacedChild
import SkewRestorationBash.LeastCrossing
import SkewRestorationBash.Exit.OneTailPlacedBlock

/-!
# The terminal block of a node is a connected child with the words of the read

At a node of a run, the terminal block of a read is the part of its flag words in
`[g p + s, g p + w]`.  It has a strict cut at `g p + s` and at `g p + w + 1`, and the nonzero corner
of its window at `(s, w)` excludes every cut strictly inside: the last column of the inverse of a
weak board with a cut at `c > s` vanishes at the output `s` (`sorted_no_inner_cut`).  A connected
block between two cuts is a `PlacedPositiveComponent`, hence an actual interior component whose words
on `[0, L]` are those of the read on the block, ends included.

The paper: ``the block of the mate has a nonzero corner, so it is a single connected component with
the words of the mate on it''.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity (IsNorm)
open SkewCoframeRigidity.Coframe
open SkewCoframeRigidity.Coframe (CohField)

/-! ### Placed components and cuts -/

private theorem pb_col_le_row {n : ℕ} {D : BetaDiagram (n + 1)} (hD : D.Connected) (i : Fin n) :
    colPos D i ≤ rowPos D i := by
  have h : D.col i.castSucc ≤ D.row i.succ := hD.2 i.castSucc (by simp)
  have hdiff := rowPos_sub_colPos D i i
  omega

/-- **Two cuts and no cut between them make a placed component.**  The block `[q, q + L]` of a
normalized connected diagram, with a flag at its first column, strict cuts at `q` and `q + L + 1`,
and no strict cut at any `c` with `q < c ≤ q + L`, is a placed component. -/
theorem placed_of_cuts_no_inner {n : ℕ} {D : BetaDiagram (n + 1)} (hD : D.Connected)
    (hDn : IsNorm D) {q L : ℕ} (hL : 0 < L) (i0 : Fin n) (hi0 : colPos D i0 = q)
    (c0 : HasSquareCutBefore (rowPos D) (colPos D) q)
    (c1 : HasSquareCutBefore (rowPos D) (colPos D) (q + L + 1))
    (hno : ∀ c, q < c → c ≤ q + L → ¬ HasSquareCutBefore (rowPos D) (colPos D) c) :
    PlacedPositiveComponent D q (q + L) := by
  have hle := pb_col_le_row hD i0
  rcases proper_flag_in_canonical_block hD hDn i0 with ⟨hu, -⟩ | ⟨q', t', hP, hq', ht'⟩
  · exfalso
    apply hno (q + 1) (by omega) (by omega)
    intro j
    have hjle := pb_col_le_row hD j
    constructor
    · intro hr
      omega
    · intro hc
      have hij : i0 ≤ j := by
        by_contra hlt
        have hlt' : j < i0 := not_le.mp hlt
        have h1 := D.col_strictAnti (Fin.castSucc_lt_castSucc_iff.mpr hlt')
        have e1 := colPos_cast D j
        have e2 := colPos_cast D i0
        omega
      have h2 := D.row_strictAnti.antitone (Fin.succ_le_succ_iff.mpr hij)
      have e1 := rowPos_cast D j
      have e2 := rowPos_cast D i0
      omega
  · have hqq : q' = q := by
      by_contra hne
      have hlt : q' < q := by omega
      exact placed_no_inner_cut hP hlt (by omega) c0
    subst hqq
    have htt : t' = q' + L := by
      rcases lt_trichotomy t' (q' + L) with hlt | heq | hgt
      · exfalso
        obtain ⟨m, E, -, -, -, -, hcut2, -⟩ := hP
        exact hno (t' + 1) (by omega) (by omega) hcut2
      · exact heq
      · exact absurd c1 (placed_no_inner_cut hP (by omega) (by omega))
    rw [htt] at hP
    exact hP

/-! ### From a window board to a placed component -/

section Window

variable {n : ℕ}

theorem rowPos_chartBeta_eq {D : Diagram} (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (i : Fin (cellProfile D).1) :
    rowPos (chartBeta D) i = (wholeProperRows (cellProfile D).2 hT i).val := by
  let S := (cellProfile D).2
  let B := SkewAreaInduction.profileBetaDiagram S
  have hr := SkewCoframeRigidity.Coframe.rowPos_cast B i
  change (SkewCoframeRigidity.Coframe.rowPos B i : ℤ) =
    wholeProperRowFlags S i - S.zeta (Fin.last _) at hr
  rw [S.zeta_last, sub_zero] at hr
  exact_mod_cast hr.trans (whole_proper_row_int S hT i).symm

theorem colPos_chartBeta_eq {D : Diagram} (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (i : Fin (cellProfile D).1) :
    colPos (chartBeta D) i = (wholeProperCols (cellProfile D).2 hT i).val := by
  let S := (cellProfile D).2
  let B := SkewAreaInduction.profileBetaDiagram S
  have hk := SkewCoframeRigidity.Coframe.colPos_cast B i
  change (SkewCoframeRigidity.Coframe.colPos B i : ℤ) =
    wholeProperColFlags S i - S.zeta (Fin.last _) at hk
  rw [S.zeta_last, sub_zero] at hk
  exact_mod_cast hk.trans (whole_proper_col_int S hT i).symm

/-- The numbers of proper rows and of proper columns of the whole in `[g p, g p + s')` are the
numbers of rows and columns of the window board below `s'`. -/
theorem window_band_counts {D : Diagram} (hD : IsConnectedSkew D) {p g w : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hg : 1 ≤ g) (hp : 0 < p)
    (hfit : g * p + 0 + (w + 1) ≤ n + 1)
    (W : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hrows : ∀ i : Fin (w + 1), i ∈ W.rows ↔ Xw D ((g * p + 0 + i.val : ℕ) : ℤ) = 1)
    (hcols : ∀ i : Fin (w + 1), i ∈ W.cols ↔ Yw D ((g * p + 0 + i.val : ℕ) : ℤ) = 1)
    (s' : ℕ) (hs : s' ≤ w + 1) :
    (Finset.univ.filter fun i => g * p ≤ (wholeProperRows (cellProfile D).2 hT i).val ∧
        (wholeProperRows (cellProfile D).2 hT i).val < g * p + s').card =
      (W.rows.filter fun x => x.val < s').card ∧
    (Finset.univ.filter fun i => g * p ≤ (wholeProperCols (cellProfile D).2 hT i).val ∧
        (wholeProperCols (cellProfile D).2 hT i).val < g * p + s').card =
      (W.cols.filter fun x => x.val < s').card := by
  classical
  set P := (cellProfile D).2 with hP
  have a1 : 1 ≤ g * p := Nat.mul_pos hg hp
  constructor
  · have r1 := card_window_flags (a := g * p + 0) (s := s') (fun i => (wholeProperRows P hT i).val)
      (fun i j h => (wholeProperRows P hT).injective (Fin.ext h)) W.rows
      (fun y => Xw D (y : ℤ) = 1)
      (fun x => by simpa using hrows x)
      (fun y hy1 hy2 => by
        have := proper_row_mem_iff_Xw D hD hT (p := y) (by omega) (by omega) (by omega)
        constructor
        · rintro ⟨i, hi⟩
          exact this.mp ⟨i, Fin.ext hi⟩
        · intro hx
          obtain ⟨i, hi⟩ := this.mpr hx
          exact ⟨i, congrArg Fin.val hi⟩) hs
    simpa only [Nat.add_zero] using r1
  · have c1 := card_window_flags (a := g * p + 0) (s := s') (fun i => (wholeProperCols P hT i).val)
      (fun i j h => (wholeProperCols P hT).injective (Fin.ext h)) W.cols
      (fun y => Yw D (y : ℤ) = 1)
      (fun x => by simpa using hcols x)
      (fun y hy1 hy2 => by
        have := proper_col_mem_iff_Yw D hD hT (p := y) (by omega) (by omega) (by omega)
        constructor
        · rintro ⟨i, hi⟩
          exact this.mp ⟨i, Fin.ext hi⟩
        · intro hx
          obtain ⟨i, hi⟩ := this.mpr hx
          exact ⟨i, congrArg Fin.val hi⟩) hs
    simpa only [Nat.add_zero] using c1

/-- **A cut of the whole inside the window is a cut of the window board.** -/
theorem window_board_cut_of_whole {D : Diagram} (hD : IsConnectedSkew D) {p g w : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hg : 1 ≤ g) (hp : 0 < p)
    (hfit : g * p + 0 + (w + 1) ≤ n + 1)
    (c₀ : HasPhysicalSquareCutBefore D (g * p))
    (W : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hrows : ∀ i : Fin (w + 1), i ∈ W.rows ↔ Xw D ((g * p + 0 + i.val : ℕ) : ℤ) = 1)
    (hcols : ∀ i : Fin (w + 1), i ∈ W.cols ↔ Yw D ((g * p + 0 + i.val : ℕ) : ℤ) = 1)
    {c : ℕ} (hc : c ≤ w + 1) (cc : HasPhysicalSquareCutBefore D (g * p + c)) :
    (W.rows.filter fun x => x.val < c).card = (W.cols.filter fun x => x.val < c).card := by
  classical
  rw [physical_cut_iff_proper hT] at c₀ cc
  have hrA : StrictAnti (fun i => (wholeProperRows (cellProfile D).2 hT i).val) := by
    intro i j hij
    have := (cellProfile D).2.minor_strictAnti.1 hij
    have h1 := whole_proper_row_int (cellProfile D).2 hT i
    have h2 := whole_proper_row_int (cellProfile D).2 hT j
    have : ((wholeProperRows (cellProfile D).2 hT j).val : ℤ) < ((wholeProperRows (cellProfile D).2 hT i).val : ℤ) := by
      rw [h1, h2]; exact this
    exact_mod_cast this
  have hcA : StrictAnti (fun i => (wholeProperCols (cellProfile D).2 hT i).val) := by
    intro i j hij
    have := (cellProfile D).2.minor_strictAnti.2 hij
    have h1 := whole_proper_col_int (cellProfile D).2 hT i
    have h2 := whole_proper_col_int (cellProfile D).2 hT j
    have : ((wholeProperCols (cellProfile D).2 hT j).val : ℤ) < ((wholeProperCols (cellProfile D).2 hT i).val : ℤ) := by
      rw [h1, h2]; exact this
    exact_mod_cast this
  obtain ⟨r1, c1⟩ := window_band_counts hD hT hg hp hfit W hrows hcols c hc
  rw [← r1, ← c1]
  rw [hasSquareCutBefore_iff_card _ _ hrA hcA] at c₀ cc
  have split (f : Fin (cellProfile D).1 → ℕ) :
      (Finset.univ.filter fun i => f i < g * p + c).card =
        (Finset.univ.filter fun i => f i < g * p).card +
          (Finset.univ.filter fun i => g * p ≤ f i ∧ f i < g * p + c).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      omega
    · rw [Finset.disjoint_left]
      intro i hi hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      omega
  have e1 := split (fun i => (wholeProperRows (cellProfile D).2 hT i).val)
  have e2 := split (fun i => (wholeProperCols (cellProfile D).2 hT i).val)
  omega

open Classical in
/-- **The terminal block of a window is a placed component.**  The source and the mate of a node,
the paper's ``the block has a nonzero corner, so it is connected'': the flag at the output `s`,
the cuts at `g p + s` and `g p + w + 1`, and a nonzero corner of the physical inverse at `(s, w)`
with the last column vanishing below `s`. -/
theorem window_block_placed {D : Diagram} {p w s g : ℕ} (hD : IsConnectedSkew D)
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hp : 0 < p) (hg1 : 1 ≤ g) (hsw : s < w)
    (hfit : g * p + 0 + (w + 1) ≤ n + 1)
    (c₀ : HasPhysicalSquareCutBefore D (g * p))
    (c₁ : HasPhysicalSquareCutBefore D (g * p + w + 1))
    (cs : HasPhysicalSquareCutBefore D (g * p + s))
    (W : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hrows : ∀ i : Fin (w + 1), i ∈ W.rows ↔ Xw D ((g * p + 0 + i.val : ℕ) : ℤ) = 1)
    (hcols : ∀ i : Fin (w + 1), i ∈ W.cols ↔ Yw D ((g * p + 0 + i.val : ℕ) : ℤ) = 1)
    (hwrow : Fin.last w ∈ W.rows)
    (hz : ∀ b : Fin (w + 1), b.val < s → W.physicalInverse b (Fin.last w) = 0)
    (hne : W.physicalInverse ⟨s, by omega⟩ (Fin.last w) ≠ 0) :
    PlacedPositiveComponent (chartBeta D) (g * p + s) (g * p + s + (w - s)) := by
  have hbd := (gapBoard_last_column_cuts W hwrow hz ⟨s, by omega⟩ rfl hne).2
  have hno : ∀ c, g * p + s < c → c ≤ g * p + s + (w - s) →
      ¬ HasSquareCutBefore (rowPos (chartBeta D)) (colPos (chartBeta D)) c := by
    intro c hc1 hc2 hcut
    have hcut' : HasPhysicalSquareCutBefore D (g * p + (c - g * p)) := by
      have : g * p + (c - g * p) = c := by omega
      rw [this]; exact hcut
    exact hbd (c - g * p) (by omega) (by omega)
      (window_board_cut_of_whole hD hT hg1 hp hfit c₀ W hrows hcols (by omega) hcut')
  have hsC : (⟨s, by omega⟩ : Fin (w + 1)) ∈ W.cols := by
    by_contra hb
    exact hne (W.output_absent hb)
  have hYw := (hcols ⟨s, by omega⟩).mp hsC
  have hpm := proper_col_mem_iff_Yw D hD hT (p := g * p + s)
    (by have := Nat.mul_pos hg1 hp; omega) (by omega) (by omega)
  obtain ⟨i0, hi0⟩ := hpm.mpr (by simpa using hYw)
  have hcol : colPos (chartBeta D) i0 = g * p + s := by
    rw [colPos_chartBeta_eq hT, hi0]
  exact placed_of_cuts_no_inner (profileBetaDiagram_connected _) (cellProfile D).2.zeta_last
    (by omega) i0 hcol cs
    (by
      have : g * p + s + (w - s) + 1 = g * p + w + 1 := by omega
      rw [this]; exact c₁) hno

end Window

/-! ### Words of a placed block, ends included -/

/-- **The words of a read at the two ends of a placed block.**  The first position of the block
is a column and not a row, and the last is a row and not a column: both come from the two
strict cuts around the block and from the strict inequality `col < row` in the block's own
diagram. -/
theorem placed_end_words {H : Diagram} (hH : IsConnectedSkew H) {n : ℕ}
    (hspan : span H = n + 1) {c S : ℕ}
    (hP : PlacedPositiveComponent (chartBeta H) c (c + S)) :
    (Xw H (c : ℤ) = 0 ∧ Yw H (c : ℤ) = 1) ∧ (Xw H ((c + S : ℕ) : ℤ) = 1 ∧
      Yw H ((c + S : ℕ) : ℤ) = 0) := by
  obtain ⟨m, E, he, en, hSE, h1, h2, e, hr, hc⟩ := hP
  have hSE' : span E = S := by omega
  have hHT := cells_top_of_span hH hspan
  have hrow0 : E.row 0 = (S : ℤ) := by rw [row_zero_eq E en, hSE']
  have hlast : E.col (Fin.last m) = 0 := en
  have hDc : (chartBeta H).Connected := profileBetaDiagram_connected _
  have hspB : span (chartBeta H) = span H := by
    apply Int.ofNat_injective
    exact (row_zero_eq (chartBeta H) (cellProfile H).2.zeta_last).symm.trans
      (SkewRibbonPeriod.span_eq_xi_zero hH).symm
  have hSn : c + S ≤ n := by
    have h0 := hr 0
    have h3 := rowPos_lt_span (chartBeta H) (e 0).val
    rw [hspB, hspan] at h3
    omega
  have hc0 : 0 < c := by
    have h0 := hc (Fin.last m)
    have hpos := colPos_pos (chartBeta H) (e (Fin.last m)).val
    omega
  have hblk : ∀ j : Fin (cellProfile H).1, c ≤ colPos (chartBeta H) j →
      colPos (chartBeta H) j ≤ c + S → ∃ i, (e i).val = j := fun j hj1 hj2 =>
    ⟨e.symm ⟨j, hj1, by omega⟩, by simp⟩
  have bc := cells_beta_flags_iff_words hH hHT (k := c) hc0 (by omega)
  have bt := cells_beta_flags_iff_words hH hHT (k := c + S) (by omega) hSn
  have hspZ : ((c + S : ℕ) : ℤ) ≤ span H := by
    have : (span H : ℤ) = ((n + 1 : ℕ) : ℤ) := by rw [hspan]
    omega
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rcases Xw_bit hH (k := (c : ℤ)) (by positivity) (by omega) with h | h
    · exact h
    · exfalso
      obtain ⟨j, hj⟩ := bc.1.mpr h
      have hl := pb_col_le_row hDc j
      have hcj : ¬ colPos (chartBeta H) j < c := fun hh => by
        have := (h1 j).mpr hh
        omega
      obtain ⟨i, hi⟩ := hblk j (by omega) (by omega)
      have a1 := hr i
      have a2 := hc i
      have a4 := E.row_nonempty i
      rw [hi] at a1 a2
      omega
  · rcases Yw_bit hH (k := (c : ℤ)) (by positivity) (by omega) with h | h
    · exfalso
      have := bc.2.mp ⟨(e (Fin.last m)).val, by
        have := hc (Fin.last m)
        omega⟩
      omega
    · exact h
  · rcases Xw_bit hH (k := ((c + S : ℕ) : ℤ)) (by positivity) hspZ with h | h
    · exfalso
      have := bt.1.mp ⟨(e 0).val, by
        have := hr 0
        omega⟩
      omega
    · exact h
  · rcases Yw_bit hH (k := ((c + S : ℕ) : ℤ)) (by positivity) hspZ with h | h
    · exact h
    · exfalso
      obtain ⟨j, hj⟩ := bt.2.mpr h
      have hl := pb_col_le_row hDc j
      have hrj : rowPos (chartBeta H) j < c + S + 1 := (h2 j).mpr (by omega)
      obtain ⟨i, hi⟩ := hblk j (by omega) (by omega)
      have a1 := hr i
      have a2 := hc i
      have a4 := E.row_nonempty i
      rw [hi] at a1 a2
      omega

/-- **A placed block carries an actual connected child with the words of the read.**
`cells_placed_words` gives the interior words; at the two ends of the block the child has the
conventional first and last words, and the read has them because the block is cut off on both
sides: its first position is a column and not a row, its last a row and not a column. -/
theorem placed_words_full {H : Diagram} (hH : IsConnectedSkew H) {n : ℕ}
    (hspan : span H = n + 1) {c S : ℕ} (hS : 0 < S)
    (hP : PlacedPositiveComponent (chartBeta H) c (c + S)) :
    ∃ Y : Diagram, IsConnectedSkew Y ∧ span Y = S ∧ ∀ k : ℕ, k ≤ S →
      Xw H ((c + k : ℕ) : ℤ) = Xw Y (k : ℤ) ∧ Yw H ((c + k : ℕ) : ℤ) = Yw Y (k : ℤ) := by
  obtain ⟨Y, hY, hspanY, hmid⟩ := cells_placed_words hH hspan hP
  have hy := isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hY
  obtain ⟨⟨x0, y0⟩, ⟨xS, yS⟩⟩ := placed_end_words hH hspan hP
  refine ⟨Y, hy, hspanY, fun k hk => ?_⟩
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.add_zero, Nat.cast_zero, Xw_zero, Yw_zero]
    exact ⟨x0, y0⟩
  by_cases hkS : k = S
  · subst hkS
    have h1 : (1 : ℤ) ≤ (span Y : ℤ) := by rw [hspanY]; exact_mod_cast hS
    have a := Xw_span h1
    have b := Yw_span h1
    rw [hspanY] at a b
    exact ⟨xS.trans a.symm, yS.trans b.symm⟩
  · exact hmid k (Nat.pos_of_ne_zero hk0) (lt_of_le_of_ne hk hkS)

/-! ### The block data of a node -/

open Classical in
/-- **The terminal block of a node, on both reads.**  At a node of a run that is free in the mate
and in the source, if the window difference vanishes in the last column at every output `b ≤ s`,
and the source has a strict cut at `g p + s` with a nonzero corner of its window at `(s, w)`, then
the mate has the same cut and both reads carry, on `[g p + s, g p + w]`, the words of a connected
diagram of span `w - s`. -/
theorem node_block_diagrams {F H : Diagram} {n p w s g : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hp : 0 < p) (hg1 : 1 ≤ g) (hs1 : 1 ≤ s) (hsw : s < w)
    (hfit : g * p + 0 + (w + 1) ≤ n + 1)
    (hfH : FreeAt H p w g) (hfF : FreeAt F p w g)
    (gs : (PowerSeries CohField)ˣ)
    (hg0 : PowerSeries.constantCoeff (gs : PowerSeries CohField) = 1)
    (gH : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile H).2 hHT).coefficients k =
      PowerSeries.coeff k (gs : PowerSeries CohField))
    (gF : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile F).2 hFT).coefficients k =
      PowerSeries.coeff k (gs : PowerSeries CohField))
    (hX : ∀ b : Fin (w + 1), b.val ≤ s →
      (headWin hHT p w g - headWin hFT p w g) b (Fin.last w) = 0)
    (cF : HasPhysicalSquareCutBefore F (g * p + s))
    (hFc : headWin hFT p w g ⟨s, by omega⟩ (Fin.last w) ≠ 0) :
    HasPhysicalSquareCutBefore H (g * p + s) ∧
    ∃ U V : Diagram, IsConnectedSkew U ∧ span U = w - s ∧ IsConnectedSkew V ∧ span V = w - s ∧
      (∀ k : ℕ, k ≤ w - s → Xw H ((g * p + s + k : ℕ) : ℤ) = Xw U (k : ℤ) ∧
        Yw H ((g * p + s + k : ℕ) : ℤ) = Yw U (k : ℤ)) ∧
      (∀ k : ℕ, k ≤ w - s → Xw F ((g * p + s + k : ℕ) : ℤ) = Xw V (k : ℤ) ∧
        Yw F ((g * p + s + k : ℕ) : ℤ) = Yw V (k : ℤ)) := by
  obtain ⟨WH, hWH, hQH⟩ := free_window_board hg1 hp hH hHT hfit gs gH hfH
  obtain ⟨WF, hWF, hQF⟩ := free_window_board hg1 hp hF hFT hfit gs gF hfF
  have hF0 : ∀ b : Fin (w + 1), b.val < s → WF.physicalInverse b (Fin.last w) = 0 := by
    have h := last_col_eq_of_normalized gs hg0 WF.physicalInverse 0 (s - 1) (fun b hb => by
      rw [← hQF] at *
      have e0 : normalizedInverse (capSeriesGauge w gs) (0 : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
          b (Fin.last w) = 0 := by
        simp [normalizedInverse]
      rw [e0, ← hQF]
      exact window_block_lower hFT cF b (Fin.last w) (by omega) (by simp; omega))
    intro b hb
    simpa using h b (by omega)
  have hFcorner : WF.physicalInverse ⟨s, by omega⟩ (Fin.last w) ≠ 0 := by
    rw [← norm_last_at_s gs hg0 WF.physicalInverse ⟨s, by omega⟩ (fun b hb => hF0 b hb), ← hQF]
    exact hFc
  have heq : ∀ b : Fin (w + 1), b.val ≤ s →
      normalizedInverse (capSeriesGauge w gs) WH.physicalInverse b (Fin.last w) =
        normalizedInverse (capSeriesGauge w gs) WF.physicalInverse b (Fin.last w) := by
    intro b hb
    rw [← hQH, ← hQF]
    have := hX b hb
    rw [Matrix.sub_apply] at this
    exact sub_eq_zero.mp this
  obtain ⟨hwrow, hz, hne⟩ := board_last_col_of_ceiling gs hg0 WH WF s heq hF0 ⟨s, by omega⟩ rfl
    hFcorner
  obtain ⟨hwrowF, hzF, hneF⟩ := board_last_col_of_ceiling gs hg0 WF WF s (fun _ _ => rfl) hF0
    ⟨s, by omega⟩ rfl hFcorner
  have hcnt := gapBoard_cut_of_last_column WH hwrow hz ⟨s, by omega⟩ rfl hne
  have cH := window_cut_lift hH hHT hg1 hp hfit (by omega) (freeAt_cuts hg1 hfH).1 WH
    (fun i => (hWH i).1) (fun i => (hWH i).2) hcnt
  have pH := window_block_placed hH hHT hp hg1 hsw hfit (freeAt_cuts hg1 hfH).1
    (freeAt_cuts hg1 hfH).2 cH WH (fun i => (hWH i).1) (fun i => (hWH i).2) hwrow hz hne
  have pF := window_block_placed hF hFT hp hg1 hsw hfit (freeAt_cuts hg1 hfF).1
    (freeAt_cuts hg1 hfF).2 cF WF (fun i => (hWF i).1) (fun i => (hWF i).2) hwrowF hzF hneF
  have spH : span H = n + 1 := by
    have := (SkewRibbonPeriod.span_eq_xi_zero hH).trans hHT
    exact_mod_cast this
  have spF : span F = n + 1 := by
    have := (SkewRibbonPeriod.span_eq_xi_zero hF).trans hFT
    exact_mod_cast this
  obtain ⟨U, hUc, hUs, hUw⟩ := placed_words_full hH spH (by omega) pH
  obtain ⟨V, hVc, hVs, hVw⟩ := placed_words_full hF spF (by omega) pF
  exact ⟨cH, U, V, hUc, hUs, hVc, hVs, hUw, hVw⟩

end SkewRestorationBash
