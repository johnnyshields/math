/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsZeroRunBoards
import SkewRestorationBash.Exit.CellsPoleLocation
import SkewRestorationBash.Exit.CellsBitOneFlags

/-!
# The window equality at a zero/zero grid whose zero table spans

`rs:terminal-high-blocks`: "If at least one source bit is \(1\), the actual pair consists of the
two native heads with the same bit inventory.  The same conclusion holds at the zero/zero pair if
\(N_0\) is itself connected of full span \(w\)."  The paper's argument for the one-bit case is
written once, with the roles of the two native tables read through the pole of the table that
carries the corner; at the zero/zero pair the zero table carries it.  Step by step, with the
declaration each step uses:

1. **The pair of source windows.**  At a grid free in the four reads whose coarse source bits both
   vanish, the source window of each direction is the native zero model:
   `native_words_of_bit` gives the flags of the source head as those of the zero table, and
   `lower_flags_native`, `upper_flags_native` give the native probe boards the same flags.
   (`CellsBitOneFlags`.)
2. **The corner of the zero table is a pole.**  By `a19initial:corner-pole`, entry \((0,w)\) of a
   complete board is zero or \(-1/(h_w-\alpha)\) according as the board is not or is one connected
   board of full span.  A nonzero corner of the zero table rules out `NonspanningZero`
   (`zero_corner_zero_of_nonspanning`), so the zero table keeps its column at zero and its last
   row and has no interior prefix sum \(0\); that is exactly the data making the minor (last row
   and column zero removed) a board (`zero_minor_board_of_spanning`, the zero-table form of
   `exists_minor_board`), and `pole_corner_of_minor_board` gives \(\alpha\) in the lower field
   (`zero_table_pole_of_corner_ne_zero`).
3. **The common gap separates the two tables.**  The corner of the one table is \(-\chi^{-1}\) and
   the gap scalar \(-\chi^{-1}-z\) of the pair laws is nonzero (`native_gap_scalar_ne_zero`), so
   the one table's corner is not the pole of the zero table, and the common gap gives the swap
   identity of the paired sum (`native_full_corner_of_zero_root`, the mirror of
   `native_full_corner_of_root` with the zero table in the role of the carrier).
4. **The full corner is allocated.**  The paired sum of the four head windows at the grid is the
   same for the mate and the source (`cells_head_pair_sum`).  With the source bits equal to the
   carrier's bit, `double_free_full_span_at_window` returns the mate's two window boards as the
   two native zero tables, in either order; both orders put the zero table on the first board.
5. **The window equality.**  Equal flags give equal windows
   (`double_free_window_eq_iff_flags`), so the mate's window is the source's
   (`zero_windows_eq_of_pole`).  `spanning_zero_windows` is the statement of
   `SpanningZeroWindows`.

The frame data carries the pair laws with an arbitrary zero corner
(`h8NativePairLaws_of_boards_corner`): the gap scalar is \(-\chi^{-1}-z\) and both zero corners are
the \(z\) of the pair data, so no nonspanning hypothesis is read anywhere.  Nothing is assumed
beyond the hypotheses of `noBadZeroGrids_of_frame_zero_runs`, and
`noBadZeroGrids_of_frame_zero_runs_spanning` is that theorem with `SpanningZeroWindows` discharged.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner
open SkewCoframeRigidity.Coframe (CohField)

noncomputable section

section Pole

/-- **The minor of a spanning zero table is a board.**  If the zero table of `ω` is not
nonspanning, the minor that removes the last row and the column at position zero is a board.  This
is `exists_minor_board` for the zero table. -/
theorem zero_minor_board_of_spanning {ω : MarkedInner} (hω : ω.IsLegalNonempty) {s t : ℤ}
    (hph : ω.IsPhases s t) (hne : (ω.case = .c ∨ ω.case = .d) → s ≠ t)
    (hns : ¬ NonspanningZero ω s t) :
    ∃ P : OrdinaryGapBoard (physicalRawMatrix (ω.width + 1)), ∀ i : Fin (ω.width + 1),
      (i ∈ P.rows ↔ (i.val : ℤ) ≠ (ω.width : ℤ) ∧
        nativeGridRowWord ω s t (i.val : ℤ) 0 0 = 1) ∧
      (i ∈ P.cols ↔ (i.val : ℤ) ≠ 0 ∧ nativeGridColWord ω s t (i.val : ℤ) 0 0 = 1) := by
  simp only [NonspanningZero, not_or, not_not, not_exists, not_and] at hns
  obtain ⟨hc0, hrw, hcut⟩ := hns
  have hrw' : nativeGridRowWord ω s t (ω.width : ℤ) 0 0 = 1 := hrw
  have hw1 : 1 ≤ ω.width := by
    have := hω.width_pos
    change 0 < (ω.width : ℤ) at this
    omega
  let f : ℤ → ℤ := fun x => if x = (ω.width : ℤ) then 0 else nativeGridRowWord ω s t x 0 0
  let g : ℤ → ℤ := fun x => if x = 0 then 0 else nativeGridColWord ω s t x 0 0
  have hpt (x : ℤ) : g x - f x = (nativeGridColWord ω s t x 0 0 - nativeGridRowWord ω s t x 0 0) -
      (if x = 0 then 1 else 0) + (if x = (ω.width : ℤ) then 1 else 0) := by
    simp only [f, g]
    by_cases h0 : x = 0
    · have hw' : x ≠ (ω.width : ℤ) := by omega
      subst h0
      simp [hw', hc0]
    · by_cases hw' : x = (ω.width : ℤ)
      · rw [hw']
        simp [hrw', show ω.width ≠ 0 by omega]
      · simp [h0, hw']
  have hsum (c : ℤ) (hc : 0 ≤ c) : ∑ x ∈ Finset.Icc (0 : ℤ) c, (g x - f x) =
      tableSum ω s t 0 0 c - 1 + (if (ω.width : ℤ) ≤ c then 1 else 0) := by
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp [tableSum, Finset.sum_ite_eq', Finset.mem_Icc, hc]
  have hexists : ∃ B : OrdinaryGapBoard (physicalRawMatrix (ω.width + 1)), ∀ i : Fin (ω.width + 1),
      (i ∈ B.rows ↔ f (i.val : ℤ) = 1) ∧ (i ∈ B.cols ↔ g (i.val : ℤ) = 1) := by
    refine exists_board_of_bit_words (w := ω.width) f g (fun x h0 h1 => ?_) (fun x h0 h1 => ?_)
      (fun c h0 h1 => ?_) ?_
    · simp only [f]
      split_ifs
      · exact Or.inl rfl
      · exact (native_words_bit hω s t 0 (Or.inl rfl) h0 h1).1
    · simp only [g]
      split_ifs
      · exact Or.inl rfl
      · exact (native_words_bit hω s t 0 (Or.inl rfl) h0 h1).2
    · rw [hsum c h0]
      have hnn := (tableSum_ports_nonneg hω hph hne 0 (Or.inl rfl) c h0 h1).1
      have hwz : ω.widthZ = (ω.width : ℤ) := rfl
      have hcut' : c < (ω.width : ℤ) → tableSum ω s t 0 0 c ≠ 0 := fun h => hcut c h0 h
      split_ifs <;> omega
    · rw [hsum _ (Int.natCast_nonneg _)]
      have htot := (tableSum_ports_nonneg hω hph hne 0 (Or.inl rfl) ω.widthZ
        (Int.natCast_nonneg _) le_rfl).2 rfl
      have hwz : ω.widthZ = (ω.width : ℤ) := rfl
      rw [hwz] at htot
      split_ifs <;> omega
  obtain ⟨P, hP⟩ := hexists
  refine ⟨P, fun i => ?_⟩
  refine ⟨?_, ?_⟩
  · rw [(hP i).1]
    simp only [f]
    by_cases h : (i.val : ℤ) = (ω.width : ℤ) <;> simp [h]
  · rw [(hP i).2]
    simp only [g]
    have hi : (i = 0) ↔ ((i.val : ℤ) = 0) := by rw [Fin.ext_iff]; simp
    by_cases h : (i.val : ℤ) = 0
    · have h' : i = 0 := hi.mpr h
      simp [h']
    · have h' : ¬ i = 0 := fun h2 => h (hi.mp h2)
      simp [h']

/-- **The pole location of a spanning zero table.**  If the corner of the zero table of a native
read is nonzero, it is the negative reciprocal of an affine monic \(h_w-\alpha\) with \(\alpha\) in
the lower field.  A nonzero corner excludes `NonspanningZero`, the zero table then carries the
last row and the column at zero with a minor that is a board, and the corner of such a board is
the pole of `pole_corner_of_minor_board`. -/
theorem zero_table_pole_of_corner_ne_zero {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hw1 : 1 ≤ η.width) (N : H8NativeRead η.width)
    (hZ : NativeZeroTable η s t N) (hz : N.zero.physicalInverse 0 (Fin.last η.width) ≠ 0) :
    ∃ α : markedCapLowerField η.width,
      N.zero.physicalInverse 0 (Fin.last η.width) =
        -(noTailTopEval η.width (Polynomial.X - Polynomial.C α))⁻¹ := by
  classical
  have hne := phases_ne_of_mixed hη hph
  have hns : ¬ NonspanningZero η s t := fun h =>
    hz (zero_corner_zero_of_nonspanning hη hph hne rfl N hZ h)
  obtain ⟨P, hP⟩ := zero_minor_board_of_spanning hη hph hne hns
  have hext : nativeGridColWord η s t 0 0 0 = 1 ∧ nativeGridRowWord η s t η.widthZ 0 0 = 1 := by
    simp only [NonspanningZero, not_or, not_not] at hns
    exact ⟨hns.1, hns.2.1⟩
  have hrow : Fin.last η.width ∈ N.zero.rows := by
    refine (hZ (Fin.last η.width)).1.mpr ?_
    have h2 : nativeGridRowWord η s t (η.width : ℤ) 0 0 = 1 := hext.2
    simpa using h2
  have hcol : (0 : Fin (η.width + 1)) ∈ N.zero.cols := by
    refine (hZ 0).2.mpr ?_
    simpa using hext.1
  exact pole_corner_of_minor_board (by omega) N.zero P hrow hcol
    (by
      ext i
      rw [Finset.mem_erase, (hP i).1, (hZ i).1]
      have : (i = Fin.last η.width) ↔ ((i.val : ℤ) = (η.width : ℤ)) := by
        rw [Fin.ext_iff]; simp
      simp only [ne_eq, this])
    (by
      ext i
      rw [Finset.mem_erase, (hP i).2, (hZ i).2]
      have : (i = 0) ↔ ((i.val : ℤ) = 0) := by rw [Fin.ext_iff]; simp
      simp only [ne_eq, this])

end Pole

section Window

/-- Equal flags give equal pole windows, in any gauge. -/
private theorem zero_pole_eq_of_same_flags {w : ℕ} {A B : DoubleFreeHeadBoard w}
    {g : (PowerSeries (Polynomial (markedCapLowerField w)))ˣ} (h : A.SameFlags B) :
    secondPoleHead A.board (noTailTopEval w) g = secondPoleHead B.board (noTailTopEval w) g := by
  have hP : secondPoleHead A.board (markedCapRawEval w) g =
      secondPoleHead B.board (markedCapRawEval w) g :=
    (double_free_window_eq_iff_flags A B g).mpr h
  have he := congrArg (fun Q => Q.map positiveRawEmbedding) hP
  simpa only [second_pole_head_maps] using he

private theorem zero_head_win_eq_cap {D : Diagram} {n p w g : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hfit : g * p + 0 + (w + 1) ≤ n + 1)
    (ha : g * p + (w + 1) ≤ n + 1) :
    headWin hT p w g = (wholePhysicalCoframeCap (cellProfile D).2 hT).normalized.submatrix
      (strideWindow ha) (strideWindow ha) := by
  unfold headWin
  exact cellsWin_pos hT hfit

/-- **The full-corner allocation of the native probes when the zero table carries the corner.**
If the corner \(z\) of the zero table is the negative reciprocal of an affine monic
\(h_w-\alpha\) with \(\alpha\) in the lower field, the zero table carries the full corner at the
root \(\alpha\) in both reads, the one table is regular there (its corner \(-\chi^{-1}\) differs
from \(z\) by the nonzero gap scalar), and the common gap gives the swap identity of the paired
sum.  This is `native_full_corner_of_root` with the bit \(0\) in the role of the carrier. -/
theorem native_full_corner_of_zero_root {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) {C H : Diagram}
    (D : CellsFrameNativeCore2 η s t C H) (T : DoubleFreeNativeProbes η η.period η.width)
    (g1 g2 : (PowerSeries (Polynomial (markedCapLowerField η.width)))ˣ)
    (hg1 : (liveGauge η.width (noTailTopEval η.width) g1 :
        Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField) =
      (capSeriesGauge η.width D.N.gauge :
        Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField))
    (hg2 : (liveGauge η.width (noTailTopEval η.width) g2 :
        Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField) =
      (capSeriesGauge η.width D.O.gauge :
        Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField))
    (hz : ∃ α : markedCapLowerField η.width,
      D.pd.z = -(noTailTopEval η.width (Polynomial.X - Polynomial.C α))⁻¹) :
    ∃ P : DoubleFreeNativeFullCorner g1 g2 T.lower T.upper, P.bit = false := by
  classical
  obtain ⟨α, hα⟩ := hz
  have hu1 : liveGauge η.width (noTailTopEval η.width) g1 = capSeriesGauge η.width D.N.gauge :=
    Units.ext hg1
  have hu2 : liveGauge η.width (noTailTopEval η.width) g2 = capSeriesGauge η.width D.O.gauge :=
    Units.ext hg2
  have mL : ∀ b : Bool, secondPoleHead (T.lower b).board (noTailTopEval η.width) g1 =
      (if b then D.N.oneModel else D.N.zeroModel) := by
    intro b
    rw [pole_head_eq_normalized (T.lower b).board (if b then D.N.one else D.N.zero)
      (fun x => ⟨((lower_flags_native hη hph hq D.N D.tableZ D.tableO T b x).1).symm,
        ((lower_flags_native hη hph hq D.N D.tableZ D.tableO T b x).2).symm⟩) g1, hu1]
    cases b <;> rfl
  have mR : ∀ b : Bool, secondPoleHead (T.upper b).board (noTailTopEval η.width) g2 =
      (if b then D.O.oneModel else D.O.zeroModel) := by
    intro b
    rw [pole_head_eq_normalized (T.upper b).board (if b then D.O.one else D.O.zero)
      (fun x => ⟨((upper_flags_native hη hph hq D.O D.tableZR D.tableOR T b x).1).symm,
        ((upper_flags_native hη hph hq D.O D.tableZR D.tableOR T b x).2).symm⟩) g2, hu2]
    cases b <;> rfl
  have hc1 : D.N.oneModel 0 (Fin.last η.width) = -D.pd.χ⁻¹ :=
    (normalized_corner D.N.gauge D.N.one.physicalInverse D.pd.hg0).trans D.pd.hl
  have hc0 : D.N.zeroModel 0 (Fin.last η.width) = D.pd.z :=
    (normalized_corner D.N.gauge D.N.zero.physicalInverse D.pd.hg0).trans D.pd.hzc
  have ho1 : D.O.oneModel 0 (Fin.last η.width) = -D.pd.χ⁻¹ :=
    (normalized_corner D.O.gauge D.O.one.physicalInverse D.pd.hh0).trans D.pd.hlo
  have ho0 : D.O.zeroModel 0 (Fin.last η.width) = D.pd.z :=
    (normalized_corner D.O.gauge D.O.zero.physicalInverse D.pd.hh0).trans
      ((turn_corner_eq D.pd.hNNR).trans D.pd.hzc)
  have hne : -D.pd.χ⁻¹ - D.pd.z ≠ 0 :=
    native_gap_scalar_ne_zero hη hph rfl D.N D.tableZ D.tableO _ D.pd.laws.left_gap
  have hz' : -D.pd.χ⁻¹ ≠ D.pd.z := fun h => hne (sub_eq_zero.mpr h)
  have hgapL := D.pd.laws.left_gap
  have hgapR := D.pd.laws.right_gap
  refine ⟨⟨false, α, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · rw [mL false, ← hα]; exact hc0
  · rw [mR false, ← hα]; exact ho0
  · rw [show (!false) = true from rfl, mL true, ← hα]
    change D.N.oneModel 0 (Fin.last η.width) ≠ _
    rw [hc1]; exact hz'
  · rw [show (!false) = true from rfl, mR true, ← hα]
    change D.O.oneModel 0 (Fin.last η.width) ≠ _
    rw [ho1]; exact hz'
  · rw [show (!false) = true from rfl, mL false, mR true, mL true, mR false]
    have h := hgapL.trans hgapR.symm
    change D.N.zeroModel + D.O.oneModel = D.N.oneModel + D.O.zeroModel
    rw [add_comm D.N.zeroModel D.O.oneModel]
    exact (sub_eq_sub_iff_add_eq_add.mp h).symm

set_option maxHeartbeats 3200000 in
-- The two ambient reads, the mate boards and the pole allocation are assembled in one proof.
/-- **The window equality at a zero/zero grid, from the pole of the zero table.**  At a grid free in
the four reads whose coarse source bits both vanish, the mate's head window is the source's, given
that the corner of the zero table is the negative reciprocal of an affine monic \(h_w-\alpha\)
with \(\alpha\) in the lower field. -/
theorem zero_windows_eq_of_pole {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) (hw1 : 1 ≤ η.width) {C H : Diagram}
    (hC : IsConnectedSkew C) (hH : IsConnectedSkew H)
    (D : CellsFrameNativeCore2 η s t C H)
    (T : DoubleFreeNativeProbes η η.period η.width)
    (hz : ∃ α : markedCapLowerField η.width,
      D.pd.z = -(noTailTopEval η.width (Polynomial.X - Polynomial.C α))⁻¹)
    (hwhole : cellSchur (η.compose C) = cellSchur H) :
    ∀ {n g : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
      (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)), 1 ≤ g → g < span C →
      FreeAt (η.compose C) η.period.toNat η.width g →
      FreeAt (rotate (η.compose C)) η.period.toNat η.width g →
      FreeAt H η.period.toNat η.width g → FreeAt (rotate H) η.period.toNat η.width g →
      Xw C (g : ℤ) = 0 → Xw (rotate C) (g : ℤ) = 0 →
      headWin hHT η.period.toNat η.width g = headWin hFT η.period.toNat η.width g := by
  classical
  intro n g hFT hHT hg1 hgC hfF hfFr hfH hfHr hX0 hXr0
  have hp0 : 0 < η.period.toNat := by have := hη.1.period_pos; omega
  have hF := hη.1.isConnectedSkew_compose hC
  have hFr := isConnectedSkew_rotate hF
  have hHr := isConnectedSkew_rotate hH
  have hFrT := rotate_top hF hFT
  have hHrT := rotate_top hH hHT
  have hfit := grid_fit hη.1 hC hFT g hgC
  have ha : g * η.period.toNat + (η.width + 1) ≤ n + 1 := by omega
  have h₀ : 0 + (η.width + 1) ≤ n + 1 := by
    have : 0 ≤ g * η.period.toNat := Nat.zero_le _
    omega
  -- the ambient reads of the source and of its half-turn
  obtain ⟨cF, cFr⟩ := compose_cut_w1 hη.1 hq hC
  obtain ⟨lF, rF'⟩ := freeAt_cuts hg1 hfF
  obtain ⟨lFr, rFr'⟩ := freeAt_cuts hg1 hfFr
  obtain ⟨f⟩ := original_double_free_ambient_read (w := η.width) hFT h₀ ha cF lF rF'
  obtain ⟨fr⟩ := original_double_free_ambient_read (w := η.width) hFrT h₀ ha cFr lFr rFr'
  -- the gauges of the four reads
  have hGF := (D.readF.gauge hFT).1
  have hGFr := (D.readFr.gauge hFrT).1
  have hGH := (D.readH.gauge hHT).1
  have hGHr := (D.readHr.gauge hHrT).1
  have hgF : (liveGauge η.width (noTailTopEval η.width) f.gauge :
      Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField) =
      (capSeriesGauge η.width D.N.gauge :
        Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField) :=
    f.original_gauge.trans (h8_original_head_gauge ha _ D.N.gauge hGF).symm
  have hgFr : (liveGauge η.width (noTailTopEval η.width) fr.gauge :
      Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField) =
      (capSeriesGauge η.width D.O.gauge :
        Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField) :=
    fr.original_gauge.trans (h8_original_head_gauge ha _ D.O.gauge hGFr).symm
  obtain ⟨P, hbit⟩ := native_full_corner_of_zero_root hη hph hq D T f.gauge fr.gauge hgF hgFr hz
  -- the mate's head boards in the two gauges
  obtain ⟨A, hA, hAw⟩ := mate_head_board hH hg1 hp0 hHT hfit hfH f.gauge D.N.gauge hGH hgF
  obtain ⟨Am, hAm, -⟩ := mate_head_board hHr hg1 hp0 hHrT hfit hfHr fr.gauge D.O.gauge hGHr hgFr
  have hAwin := hA
  rw [zero_head_win_eq_cap hHT hfit ha] at hA
  rw [zero_head_win_eq_cap hHrT hfit ha] at hAm
  -- the source bits
  have hXY := source_bit_of_free hη hph hq hC hg1 hgC hF hfF
  have hηr : η.rotate.IsLegalNonempty := hη.rotate
  have hphr : η.rotate.IsPhases (η.widthZ - t) (η.widthZ - s) := hη.isPhases_rotate hph
  have hq' : 2 ≤ η.rotate.period := by rwa [MarkedInner.period_rotate]
  have hCr := isConnectedSkew_rotate hC
  have hcomp : η.rotate.compose (rotate C) = rotate (η.compose C) :=
    MarkedInner.rotate_compose hC.2.1 η
  have hgCr : g < span (rotate C) := by rw [span_rotate]; exact hgC
  have hfFr' : FreeAt (η.rotate.compose (rotate C)) η.rotate.period.toNat η.rotate.width g := by
    rw [hcomp, MarkedInner.period_rotate, MarkedInner.width_rotate]; exact hfFr
  have hFr' : IsConnectedSkew (η.rotate.compose (rotate C)) := by rw [hcomp]; exact hFr
  have hXYr := source_bit_of_free hηr hphr hq' hCr hg1 hgCr hFr' hfFr'
  have hb : Xw C (g : ℤ) = ((false : Bool).toNat : ℤ) := by simpa using hX0
  have hbr : Xw (rotate C) (g : ℤ) = ((false : Bool).toNat : ℤ) := by simpa using hXr0
  -- the source flags are those of the native probes
  have hp1 : 0 < g * η.period.toNat := Nat.mul_pos (by omega) hp0
  have hFw : ∀ x : Fin (η.width + 1),
      (x ∈ Set.range f.head.board.rows ↔
        Xw (η.compose C) ((g * η.period.toNat + 0 + x.val : ℕ) : ℤ) = 1) ∧
      (x ∈ Set.range f.head.board.cols ↔
        Yw (η.compose C) ((g * η.period.toNat + 0 + x.val : ℕ) : ℤ) = 1) := fun x =>
    ⟨(f.flags x).1.symm.trans (proper_flags_words hF hp1 ha x).1,
      (f.flags x).2.symm.trans (proper_flags_words hF hp1 ha x).2⟩
  have hFrw : ∀ x : Fin (η.width + 1),
      (x ∈ Set.range fr.head.board.rows ↔
        Xw (rotate (η.compose C)) ((g * η.period.toNat + 0 + x.val : ℕ) : ℤ) = 1) ∧
      (x ∈ Set.range fr.head.board.cols ↔
        Yw (rotate (η.compose C)) ((g * η.period.toNat + 0 + x.val : ℕ) : ℤ) = 1) := fun x =>
    ⟨(fr.flags x).1.symm.trans (proper_flags_words hFr hp1 ha x).1,
      (fr.flags x).2.symm.trans (proper_flags_words hFr hp1 ha x).2⟩
  have hFlags : f.head.SameFlags (T.lower false) := by
    refine ⟨Set.ext fun x => ?_, Set.ext fun x => ?_⟩
    · have h2 := (native_words_of_bit hη hph hq hC (g := g) hgC.le hXY rfl D.N D.tableZ D.tableO
        false hb x).1
      have h3 := (lower_flags_native hη hph hq D.N D.tableZ D.tableO T false x).1
      exact (hFw x).1.trans (h2.symm.trans h3.symm)
    · have h2 := (native_words_of_bit hη hph hq hC (g := g) hgC.le hXY rfl D.N D.tableZ D.tableO
        false hb x).2
      have h3 := (lower_flags_native hη hph hq D.N D.tableZ D.tableO T false x).2
      exact (hFw x).2.trans (h2.symm.trans h3.symm)
  have hFlagsR : fr.head.SameFlags (T.upper false) := by
    have hn := fun x : Fin (η.width + 1) => native_words_of_bit hηr hphr hq' hCr (g := g) hgCr.le
      hXYr (MarkedInner.width_rotate η) D.O D.tableZR D.tableOR false hbr x
    simp only [hcomp, MarkedInner.period_rotate] at hn
    refine ⟨Set.ext fun x => ?_, Set.ext fun x => ?_⟩
    · have h3 := (upper_flags_native hη hph hq D.O D.tableZR D.tableOR T false x).1
      exact (hFrw x).1.trans ((hn x).1.symm.trans h3.symm)
    · have h3 := (upper_flags_native hη hph hq D.O D.tableZR D.tableOR T false x).2
      exact (hFrw x).2.trans ((hn x).2.symm.trans h3.symm)
  -- the pole step
  have hres := double_free_full_span_at_window hF hH hwhole (by omega) ha hFT hFrT hHT hHrT f fr
    A Am hA hAm T.lower T.upper false false hFlags hFlagsR P (Or.inl hbit.symm)
  have hsrc : headWin hFT η.period.toNat η.width g =
      secondPoleHead (T.lower false).board (noTailTopEval η.width) f.gauge := by
    rw [zero_head_win_eq_cap hFT hfit ha, ← f.original]
    exact zero_pole_eq_of_same_flags hFlags
  have hS : A.SameFlags (T.lower false) := by
    rcases hres with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact h1
  rw [hsrc, ← hAwin]
  exact zero_pole_eq_of_same_flags hS

/-- **The window equality at a zero/zero grid when the zero table spans.**  This is
`SpanningZeroWindows`: if the corner of the zero table is nonzero, the mate's head window equals
the source's at every grid free in the four reads whose coarse source bits both vanish
(`rs:terminal-high-blocks`: "The same conclusion holds at the zero/zero pair if \(N_0\) is itself
connected of full span \(w\)"). -/
theorem spanning_zero_windows {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) (hw1 : 1 ≤ η.width) {C H : Diagram}
    (hC : IsConnectedSkew C) (hH : IsConnectedSkew H)
    (hwhole : cellSchur (η.compose C) = cellSchur H) (D : CellsFrameData η s t C H) :
    SpanningZeroWindows D := by
  intro hz
  obtain ⟨T⟩ := double_free_native_probes_of_legal_mark hη.1 hq
  obtain ⟨α, hα⟩ := zero_table_pole_of_corner_ne_zero hη hph hw1 D.N D.tableZ hz
  exact zero_windows_eq_of_pole hη hph hq hw1 hC hH D.toCore.toCore2 T
    ⟨α, D.pd.hzc.symm.trans hα⟩ hwhole

end Window

section Frame

/-- **The zero-bit grid statement of a frame, with the spanning case derived.**
`noBadZeroGrids_of_frame_zero_runs` with the binder `hspan : SpanningZeroWindows D` discharged by
`spanning_zero_windows`; what remains is the two `ZeroRunTail`s. -/
theorem noBadZeroGrids_of_frame_zero_runs_spanning {η : MarkedInner} (hη : η.IsLegalNonempty)
    {s t : ℤ} (hph : η.IsPhases s t) (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C)
    (hH : IsConnectedSkew H) (hwhole : cellSchur (η.compose C) = cellSchur H)
    (hw : 0 < η.width) (D : CellsFrameData η s t C H)
    (hC2 : 2 ≤ C.card) (hdisc : HasDiscreteInterior C)
    (hintne : (SkewRibbonPeriod.interior C).Nonempty)
    (hC2' : 2 ≤ (rotate C).card) (hdisc' : HasDiscreteInterior (rotate C))
    (hintne' : (SkewRibbonPeriod.interior (rotate C)).Nonempty)
    (hwhole' : cellSchur (η.rotate.compose (rotate C)) = cellSchur (rotate H))
    (Dm : CellsFrameData η.rotate (η.widthZ - t) (η.widthZ - s) (rotate C) (rotate H))
    (hOne : NoBadOneAt' η s t C H)
    (hOneM : NoBadOneAt' η.rotate (η.widthZ - t) (η.widthZ - s) (rotate C) (rotate H))
    (T : ∀ {L : ℕ}, ZeroRunBoardFacts D.N D.O L → ZeroRunTail hη hC hH D L)
    (Tm : ∀ {L : ℕ}, ZeroRunBoardFacts Dm.N Dm.O L →
      ZeroRunTail hη.rotate (isConnectedSkew_rotate hC) (isConnectedSkew_rotate hH) Dm L) :
    NoBadZeroGrids η C H :=
  noBadZeroGrids_of_frame_zero_runs hη hph hq hC hH hwhole hw D hC2 hdisc hintne hC2' hdisc'
    hintne' hwhole' Dm hOne hOneM (spanning_zero_windows hη hph hq hw hC hH hwhole D) T Tm

end Frame

end

end SkewRestorationBash
