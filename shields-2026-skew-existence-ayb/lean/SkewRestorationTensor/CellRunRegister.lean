/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/CellRunRegister.lean (cited tensor)
import SkewRestorationTensor.CellRunStop
import SkewRestorationTensor.ExceptionalHeadObservations
import SkewRestorationTensor.SourceHeadStationary
import SkewRestorationClock.Cell.UniqBefore

/-!
# The common reference pair of a nonspanning cell run

The zero corners in the mate transfer to the source. The source heads are therefore constant on
these cuts in each reading, and equality of the paired readings gives the actual mate deviation
with respect to the last internal pair.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock SkewRestorationClock.Operators SkewRestorationClock.Words
  SkewRestorationClock.Grid SkewRestorationClock.Cell SkewRestorationClock.Compensation
  SkewRestorationClock.Ribbon SkewRestorationClock.Strip SkewRestorationClock.Windows
  PowerSeries Matrix
open ExceptionalHeadObservations (HeadCuts reflect_zero_corners)

/-- Positive heads in one source reading with common corner, at two cut sites, coincide. -/
theorem source_cut_heads_eq_of_corner {r p j k : ℕ} (P : Profile (r + 1)) {χ : Chart}
    (hχ : IsProperLegalOfPitch χ p) (hch : χ.IsChartOf P.cells)
    (hj : 1 ≤ j) (hjM : j < span χ.D) (hk : 1 ≤ k) (hkM : k < span χ.D)
    (c0 : IsCut (Prof.properPaddedInverse P) (χ.ω.width + 1))
    (cM : IsCut (Prof.properPaddedInverse P) (span χ.D * p))
    (cj : HeadCuts P p χ.ω.width j) (ck : HeadCuts P p χ.ω.width k)
    (hcorner : pB (Prof.span P) (Prof.properPaddedInverse P) (j * p) χ.ω.width 0
      (Fin.last χ.ω.width) = pB (Prof.span P) (Prof.properPaddedInverse P) (k * p) χ.ω.width 0
      (Fin.last χ.ω.width)) :
    pB (Prof.span P) (Prof.properPaddedInverse P) (j * p) χ.ω.width =
      pB (Prof.span P) (Prof.properPaddedInverse P) (k * p) χ.ω.width := by
  obtain ⟨hs, _, hM, hp, hw⟩ := hχ.span_data hch
  obtain ⟨R, C, hslot⟩ := slotWords_of_varies P.isConnectedSkew_cells hp hM hw hs
    (chart_at_most_two_slots P.isConnectedSkew_cells hχ.1 hch hχ.2)
  have h := source_head_sub P hslot (by omega) (Prof.span_cells.symm.trans hs) c0 cM
    hj hjM hk hkM cj.1 cj.2.1 ck.1 ck.2.1
  simp only [pB] at hcorner
  rw [hcorner, sub_self, zero_smul] at h
  exact sub_eq_zero.mp h

/-- Reflection of a source or mate head in the actual padded board and its common gauge. -/
theorem cell_reflect_head {r p w M j : ℕ} (P : Profile (r + 1))
    (hs : Prof.span P = M * p + w) (hj : j ≤ M)
    (hc : HeadCuts P p w j) (hr : HeadCuts P p w (M - j)) :
    let m := Prof.span P
    let L := Prof.properPaddedInverse P
    pB m (antiT L) (j * p) w = ClosedPath.adjoint (rhoRow w (bW m L)) (pB m L ((M - j) * p) w) := by
  intro m L
  have h := Prof.isPaddedInverse_properPaddedInverse (P := P)
  obtain ⟨hT, hzT, _⟩ :=
    board_antiT h (Prof.properPadded_zero_notMem P) (Prof.properPadded_last_notMem P)
  have hU : constantCoeff (unitU m L jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (h.row_eq_zero 0 (Prof.properPadded_zero_notMem P))]
    exact one_ne_zero
  have hV : constantCoeff (unitU m (antiT L) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hT.row_eq_zero 0 hzT)]
    exact one_ne_zero
  have he := congrArg (· * p) (Nat.sub_add_cancel hj)
  rw [Nat.add_mul] at he
  have fit : (M - j) * p + (w + 1) + j * p = m + 1 := by dsimp [m]; omega
  change _ = ClosedPath.adjoint (headCoefficientWeight (bW m L) w) _
  rw [CellWideGap.adjoint_eq_adj]
  exact blk_projOp_antiT_adj fit hr.1 hr.2.1 hc.2.2.1 hc.2.2.2 hU hV

/-- The four cuts at a doubly free head on both source and mate. -/
theorem cell_head_cuts_of_free_data {r p w M j : ℕ} {P Q : Profile (r + 1)}
    {e : Prof.span Q = Prof.span P} (ED : FreeEnterData P Q e p w M)
    (hj : 1 ≤ j) (hjM : j < M) (hf : ¬ CoverHead Q p w j) (hfr : ¬ CoverHead Q p w (M - j)) :
    HeadCuts P p w j ∧ HeadCuts Q p w j := by
  obtain ⟨D, hLF, hLH⟩ := ED j hj hjM hf hfr
  refine ⟨?_, ?_⟩
  · unfold HeadCuts
    rw [← hLF]
    exact ⟨D.cF1, D.cF2, D.cG1, D.cG2⟩
  · have h1 := D.cH1
    have h2 := D.cH2
    have h3 := D.cK1
    have h4 := D.cK2
    rw [hLH, castBoard] at h1 h2
    rw [hLH, castBoard, Strip.antiT_cast] at h3 h4
    exact ⟨(Compensation.isCut_cast e _ _).mp h1, (Compensation.isCut_cast e _ _).mp h2,
      (Compensation.isCut_cast e _ _).mp h3, (Compensation.isCut_cast e _ _).mp h4⟩

/-- At any doubly free head, transport the pair of mate cuts to the source. If both mate corners
vanish, so do both source corners. This applies also at the reflected last internal head. -/
theorem cell_source_cuts_and_zero_corners {r p w M j : ℕ} {P Q : Profile (r + 1)}
    (hS : P.schur = Q.schur) (e : Prof.span Q = Prof.span P) (hw : 0 < w)
    (ED : FreeEnterData P Q e p w M) (hj : 1 ≤ j) (hjM : j < M)
    (hf : ¬ CoverHead Q p w j) (hf' : ¬ CoverHead Q p w (M - j))
    (hz : BothCornersZeroAt Q p w j) :
    HeadCuts P p w j ∧ HeadCuts Q p w j ∧ BothCornersZeroAt P p w j := by
  obtain ⟨D, hLF, hLH⟩ := ED j hj hjM hf hf'
  have hPcuts : HeadCuts P p w j := by
    unfold HeadCuts
    rw [← hLF]
    exact ⟨D.cF1, D.cF2, D.cG1, D.cG2⟩
  have hQ := Prof.isPaddedInverse_properPaddedInverse (P := Q)
  have h0Q := Prof.properPadded_zero_notMem Q
  obtain ⟨hQT, h0QT, _⟩ := board_antiT hQ h0Q (Prof.properPadded_last_notMem Q)
  have cc1 : IsCut (Prof.properPaddedInverse Q) (j * p) := by
    have h := D.cH1
    rw [hLH] at h
    exact (Compensation.isCut_cast e _ _).mp h
  have cc2 : IsCut (Prof.properPaddedInverse Q) (j * p + (w + 1)) := by
    have h := D.cH2
    rw [hLH] at h
    exact (Compensation.isCut_cast e _ _).mp h
  have cc3 : IsCut (antiT (Prof.properPaddedInverse Q)) (j * p) := by
    have h := D.cK1
    rw [hLH, castBoard, Strip.antiT_cast] at h
    exact (Compensation.isCut_cast e _ _).mp h
  have cc4 : IsCut (antiT (Prof.properPaddedInverse Q)) (j * p + (w + 1)) := by
    have h := D.cK2
    rw [hLH, castBoard, Strip.antiT_cast] at h
    exact (Compensation.isCut_cast e _ _).mp h
  have hfQ : j * p + (w + 1) ≤ Prof.span Q + 1 := by rw [e]; exact D.hws
  have hzQ : blk (Prof.properPaddedInverse Q) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0 ∧
      blk (antiT (Prof.properPaddedInverse Q)) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0 := by
    have hp := (corner_projOp_blk hQ h0Q hfQ cc1 cc2).symm.trans hz.1
    have hm := (corner_projOp_blk hQT h0QT hfQ cc3 cc4).symm.trans hz.2
    exact ⟨hp, hm⟩
  have hQcast (m : ℕ) (e' : Prof.span Q = m) :
      blk (castBoard Q e') (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0 ∧
        blk (antiT (castBoard Q e')) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0 := by
    subst m
    exact hzQ
  have hjcuts : WinCuts P Q e (j * p) (j * p + (w + 1)) := by
    refine ⟨hPcuts, ?_⟩
    change IsCut (castBoard Q e) _ ∧ IsCut (castBoard Q e) _ ∧
      IsCut (antiT (castBoard Q e)) _ ∧ IsCut (antiT (castBoard Q e)) _
    rw [← hLH]
    exact ⟨D.cH1, D.cH2, D.cK1, D.cK2⟩
  have h0cuts : WinCuts P Q e (0 * p) (w + 1) := by
    rw [zero_mul]
    refine ⟨⟨Strip.isCut_zero' _, ?_, Strip.isCut_zero' _, ?_⟩,
      ⟨Strip.isCut_zero' _, ?_, Strip.isCut_zero' _, ?_⟩⟩
    · rw [← hLF]; exact D.cF0
    · rw [← hLF]; exact D.cG0
    · change IsCut (castBoard Q e) _; rw [← hLH]; exact D.cH0
    · change IsCut (antiT (castBoard Q e)) _; rw [← hLH]; exact D.cK0
  obtain ⟨hp, hm⟩ := source_corners_zero_of_cuts p P Q hS j e hjcuts h0cuts hw D.hws
    (hQcast _ e).1 (hQcast _ e).2
  have hF := Prof.isPaddedInverse_properPaddedInverse (P := P)
  have h0F := Prof.properPadded_zero_notMem P
  obtain ⟨hFT, h0FT, _⟩ := board_antiT hF h0F (Prof.properPadded_last_notMem P)
  exact ⟨hPcuts, ⟨cc1, cc2, cc3, cc4⟩,
    (corner_projOp_blk hF h0F D.hws hPcuts.1 hPcuts.2.1).trans hp,
    (corner_projOp_blk hFT h0FT D.hws hPcuts.2.2.1 hPcuts.2.2.2).trans hm⟩

/-- The source reads are stationary over the nonspanning free run. Consequently the mate's
paired heads have the same sum as the last internal mate pair. -/
theorem cell_run_stationary_register {r p k j : ℕ} {P Q : Profile (r + 1)} {χ : Chart}
    (hχ : IsProperLegalOfPitch χ p) (hch : χ.IsChartOf P.cells) (hS : P.schur = Q.schur)
    (e : Prof.span Q = Prof.span P) (hw : 0 < χ.ω.width) (hk : 2 ≤ k) (hkM : k < span χ.D)
    (ED : FreeEnterData P Q e p χ.ω.width (span χ.D))
    (hfree : ∀ i, 1 ≤ i → i < k →
      ¬ CoverHead Q p χ.ω.width i ∧ ¬ CoverHead Q p χ.ω.width (span χ.D - i))
    (hzero : ∀ i, 1 ≤ i → i < k → BothCornersZeroAt Q p χ.ω.width i)
    (hj : 1 ≤ j) (hjk : j < k) :
    let m := Prof.span P
    let LF := Prof.properPaddedInverse P
    let LH := castBoard Q e
    let w := χ.ω.width
    let a := (span χ.D - 1) * p
    (pB m LF (j * p) w = pB m LF p w ∧ pB m (antiT LF) (j * p) w = pB m (antiT LF) p w) ∧
    (pB m LF a w = pB m LF p w ∧ pB m (antiT LF) a w = pB m (antiT LF) p w) ∧
    pB m LH (j * p) w + pB m (antiT LH) (j * p) w = pB m LH a w + pB m (antiT LH) a w := by
  intro m LF LH w a
  let M := span χ.D
  obtain ⟨hs, _, hM, hp, _⟩ := hχ.span_data hch
  have hsP : Prof.span P = M * p + w := Prof.span_cells.symm.trans hs
  have hsQ : Prof.span Q = M * p + w := e.trans hsP
  have get (i : ℕ) (hi : 1 ≤ i) (hiM : i < M)
      (hf : ¬ CoverHead Q p w i ∧ ¬ CoverHead Q p w (M - i)) (hz : BothCornersZeroAt Q p w i) :=
    cell_source_cuts_and_zero_corners hS e hw ED hi hiM hf.1 hf.2 hz
  have data (i : ℕ) (hi : 1 ≤ i) (hik : i < k) :
      (HeadCuts P p w i ∧ BothCornersZeroAt P p w i) ∧
      (HeadCuts P p w (M - i) ∧ BothCornersZeroAt P p w (M - i)) := by
    have hiM : i < M := by dsimp [M]; omega
    have hf := hfree i hi hik
    have hz := hzero i hi hik
    obtain ⟨cP, cQ, hP⟩ := get i hi hiM hf hz
    have hrefl : M - (M - i) = i := by omega
    have hfix : ¬ CoverHead Q p w (M - i) ∧ ¬ CoverHead Q p w (M - (M - i)) := by
      rw [hrefl]
      exact ⟨hf.2, hf.1⟩
    have dQ := (cell_head_cuts_of_free_data ED (by omega : 1 ≤ M - i)
      (by omega) hfix.1 hfix.2).2
    have hzr := reflect_zero_corners hsQ hiM.le cQ dQ hz
    obtain ⟨cPr, _, hPr⟩ := get (M - i) (by omega) (by omega) hfix hzr
    exact ⟨⟨cP, hP⟩, cPr, hPr⟩
  obtain ⟨D, hLF, _⟩ := ED 1 le_rfl (by omega) (hfree 1 le_rfl (by omega)).1
    (hfree 1 le_rfl (by omega)).2
  have c0 : IsCut LF (w + 1) := by
    have h := D.cF0
    rw [hLF] at h
    exact h
  have c0' : IsCut (antiT LF) (w + 1) := by
    have h := D.cG0
    rw [hLF] at h
    exact h
  have cM : IsCut LF (M * p) := by
    have h := Ribbon.isCut_antiT_of (antiT LF) (d := M * p) (by omega)
      (by rwa [show m + 1 - M * p = w + 1 by omega])
    rwa [Operators.antiT_antiT] at h
  obtain ⟨d1, dl⟩ := data 1 le_rfl (by omega)
  have to_first (i : ℕ) (hi : 1 ≤ i) (hiM : i < M)
      (d : HeadCuts P p w i ∧ BothCornersZeroAt P p w i) :
      pB m LF (i * p) w = pB m LF p w := by
    have hz := d.2.1.trans d1.2.1.symm
    simpa only [one_mul] using source_cut_heads_eq_of_corner P hχ hch hi hiM le_rfl
      (by omega) c0 cM d.1 d1.1 hz
  have turned_eq (i : ℕ) (hi : 1 ≤ i) (hiM : i < M)
      (di : HeadCuts P p w i) (dr : HeadCuts P p w (M - i))
      (h : pB m LF ((M - i) * p) w = pB m LF ((M - 1) * p) w) :
      pB m (antiT LF) (i * p) w = pB m (antiT LF) p w := by
    have h₁ := cell_reflect_head P hsP (by omega : 1 ≤ M) d1.1 dl.1
    rw [one_mul] at h₁
    rw [cell_reflect_head P hsP hiM.le di dr, h]
    exact h₁.symm
  obtain ⟨dj, djr⟩ := data j hj hjk
  have jl := to_first (M - j) (by omega) (by omega) djr
  have ll := to_first (M - 1) (by omega) (by omega) dl
  have hfP := to_first j hj (by omega) dj
  have hfM := turned_eq j hj (by omega) dj.1 djr.1 (jl.trans ll.symm)
  have hleft : M - (M - 1) = 1 := by omega
  have hlr : HeadCuts P p w (M - (M - 1)) := by rw [hleft]; exact d1.1
  have hLminus := turned_eq (M - 1) (by omega) (by omega) dl.1 hlr
    (by rw [hleft, one_mul]; exact ll.symm)
  refine ⟨⟨hfP, hfM⟩, ⟨ll, hLminus⟩, ?_⟩
  have paired (i : ℕ) :
      pB m LF (i * p) w + pB m (antiT LF) (i * p) w =
        pB m LH (i * p) w + pB m (antiT LH) (i * p) w :=
    hsum_of_profiles' P Q e hS (by have := Nat.mul_pos (by omega : 0 < M) (by omega : 0 < p); omega)
      (i * p) (w + 1)
  rw [← paired j, ← paired (M - 1), hfP, hfM, ll, hLminus]

/-- A spanning internal head has initial positive rows in both reads, using only the local
source cuts; no mark on the cell window or mate is required. -/
theorem cell_spanning_stop_rows {r p j : ℕ} {P Q : Profile (r + 1)} {χ : Chart}
    (hχ : IsProperLegalOfPitch χ p) (hch : χ.IsChartOf P.cells) (hS : P.schur = Q.schur)
    (e : Prof.span Q = Prof.span P) (hw : 0 < χ.ω.width) (hj : 1 ≤ j) (hjM : j < span χ.D)
    (ED : FreeEnterData P Q e p χ.ω.width (span χ.D))
    (hf : ¬ CoverHead Q p χ.ω.width j ∧ ¬ CoverHead Q p χ.ω.width (span χ.D - j))
    (hz : ¬ BothCornersZeroAt Q p χ.ω.width j) :
    let m := Prof.span P
    let L := castBoard Q e
    let w := χ.ω.width
    Cell.RowEq (pB m L (j * p) w) (pB m L 0 w) ∧
      Cell.RowEq (pB m (antiT L) (j * p) w) (pB m (antiT L) 0 w) := by
  classical
  intro m L w
  let M := span χ.D
  let F := Prof.properPaddedInverse P
  obtain ⟨hsP, _, hM, hp, hwp⟩ := hχ.span_data hch
  change 2 ≤ M at hM
  change j < M at hjM
  change w < p at hwp
  have hs : m = M * p + w := Prof.span_cells.symm.trans hsP
  have hmul := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hjM)
  rw [Nat.succ_mul] at hmul
  have hsFit : j * p + (w + 1) ≤ m + 1 := by omega
  have hpos : 1 ≤ j * p := Nat.mul_pos hj (by omega)
  obtain ⟨D, hLF, hLH⟩ := ED j hj hjM hf.1 hf.2
  have hj' : 1 ≤ M - j := by omega
  have hjM' : M - j < M := by omega
  have he : M - (M - j) = j := by omega
  obtain ⟨E, hEF, _⟩ := ED (M - j) hj' hjM' hf.2 (by
    change ¬ CoverHead Q p w (M - (M - j))
    rw [he]
    exact hf.1)
  have hmulR := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hjM')
  rw [Nat.succ_mul] at hmulR
  have hRpos : 1 ≤ (M - j) * p := Nat.mul_pos hj' (by omega)
  have cutJ : HeadCuts P p w j := by
    unfold HeadCuts
    rw [← hLF]
    exact ⟨D.cF1, D.cF2, D.cG1, D.cG2⟩
  have cutR : HeadCuts P p w (M - j) := by
    unfold HeadCuts
    rw [← hEF]
    exact ⟨E.cF1, E.cF2, E.cG1, E.cG2⟩
  have cut0 : IsCut F (w + 1) ∧ IsCut (antiT F) (w + 1) := by
    change IsCut (Prof.properPaddedInverse P) _ ∧ IsCut (antiT (Prof.properPaddedInverse P)) _
    rw [← hLF]
    exact ⟨D.cF0, D.cG0⟩
  have cutM : IsCut F (M * p) := by
    have h := Ribbon.isCut_antiT_of (antiT F) (d := M * p) (by omega)
      (by rw [show m + 1 - M * p = w + 1 by omega]; exact cut0.2)
    rwa [Operators.antiT_antiT] at h
  have height (q : ℕ) (hq : 1 ≤ q) (hqm : q ≤ m) (hc : IsCut F q) :
      heightB P.cells (q - 1) = 1 := Domino.heightB_of_isCut P hq hqm hc
  have ha : heightB P.cells w = 1 := by simpa using height _ (by omega) (by omega) cut0.1
  have hb := height (M * p) (Nat.mul_pos (by omega) (by omega)) (by omega) cutM
  have hc := height _ hpos (by omega) cutJ.1
  have hd : heightB P.cells (j * p + w) = 1 := by
    have h := height (j * p + (w + 1)) (by omega) (by omega) cutJ.2.1
    rwa [show j * p + (w + 1) - 1 = j * p + w by omega] at h
  have hf' := height _ hRpos (by omega) cutR.1
  have he' : heightB P.cells ((M - j) * p + w) = 1 := by
    have h := height ((M - j) * p + (w + 1)) (by omega) (by omega) cutR.2.1
    rwa [show (M - j) * p + (w + 1) - 1 = (M - j) * p + w by omega] at h
  have plain {s : ℕ} (Q' : Profile (s + 1)) (e' : Prof.span Q' = m)
      (hS' : P.schur = Q'.schur)
      (corner' : blk (castBoard Q' e') (j * p) (j * p) (w + 1) 0 (Fin.last w) ≠ 0) :
      Cell.RowEq (pB m (castBoard Q' e') (j * p) w) (pB m (castBoard Q' e') 0 w) := by
    have hz' : blk (e' ▸ Prof.properPaddedInverse Q') (j * p) (j * p) (w + 1) 0 (Fin.last w) ≠ 0 :=
      corner'
    obtain ⟨hcP, hcQ⟩ := Operators.conj_of_corner P Q' hS' e' hw hsFit hz'
    have hincl := Domino.chart_hsrcIncl hχ hch P 0 SkewGluing.translate_zero.symm hj hjM hs hsFit
    obtain ⟨_, _, _, _, _, hpRows, _⟩ := lem_span_head_incl_local P Q' hS' (by omega) hs
      ha hb hc hd he' hf' hj hjM e' hw hsFit hcP hcQ hz' hincl
    intro i hi l
    have hi0 : i ≠ 0 := fun h => hi (by simp [h])
    have h := congrFun (congrFun hpRows i) l
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, coeffVec_one_eq_e0_data,
      e0, Pi.single_eq_of_ne hi0, zero_mul] at h
    exact sub_eq_zero.mp h
  have h0Q := Prof.properPadded_zero_notMem Q
  have hQ := Prof.isPaddedInverse_properPaddedInverse (P := Q)
  obtain ⟨hQT, h0QT, _⟩ := board_antiT hQ h0Q (Prof.properPadded_last_notMem Q)
  have cQ (d : ℕ) (h : IsCut (castBoard Q e) d) : IsCut (Prof.properPaddedInverse Q) d :=
    (Compensation.isCut_cast e _ _).mp h
  have cQT (d : ℕ) (h : IsCut (antiT (castBoard Q e)) d) :
      IsCut (antiT (Prof.properPaddedInverse Q)) d := by
    rw [castBoard, Strip.antiT_cast] at h
    exact (Compensation.isCut_cast e _ _).mp h
  have qc1 : IsCut (Prof.properPaddedInverse Q) (j * p) := cQ _ (by rw [← hLH]; exact D.cH1)
  have qc2 : IsCut (Prof.properPaddedInverse Q) (j * p + (w + 1)) :=
    cQ _ (by rw [← hLH]; exact D.cH2)
  have qct1 : IsCut (antiT (Prof.properPaddedInverse Q)) (j * p) :=
    cQT _ (by rw [← hLH]; exact D.cK1)
  have qct2 : IsCut (antiT (Prof.properPaddedInverse Q)) (j * p + (w + 1)) :=
    cQT _ (by rw [← hLH]; exact D.cK2)
  have hcorners :
      blk (Prof.properPaddedInverse Q) (j * p) (j * p) (w + 1) 0 (Fin.last w) ≠ 0 ∨
      blk (antiT (Prof.properPaddedInverse Q)) (j * p) (j * p) (w + 1) 0 (Fin.last w) ≠ 0 := by
    by_contra! h
    exact hz ⟨(corner_projOp_blk hQ h0Q (by omega) qc1 qc2).trans h.1,
      (corner_projOp_blk hQT h0QT (by omega) qct1 qct2).trans h.2⟩
  have hOne : Cell.RowEq (pB m L (j * p) w) (pB m L 0 w) ∨
      Cell.RowEq (pB m (antiT L) (j * p) w) (pB m (antiT L) 0 w) := by
    rcases hcorners with h | h
    · left
      apply plain Q e hS
      rw [castBoard, Operators.blk_cast e]
      exact h
    · right
      have hS' : P.schur = Q.rotate.schur := by rwa [Profile.schur_rotate]
      have er : Prof.span Q.rotate = m := (Domino.span_rotate_eq Q).trans e
      have hrot := plain Q.rotate er hS' (by
        rw [castBoard, Operators.blk_cast er, blk_rotate]
        exact h)
      have transfer (d : ℕ) (e' : Prof.span Q = d) :
          castBoard Q.rotate ((Domino.span_rotate_eq Q).trans e') = antiT (castBoard Q e') := by
        subst d
        exact proper_padded_inverse_rotate Q
      rwa [transfer m e] at hrot
  have pSum (i : ℕ) : pB m F (i * p) w + pB m (antiT F) (i * p) w =
      pB m L (i * p) w + pB m (antiT L) (i * p) w :=
    hsum_of_profiles' P Q e hS (by omega) (i * p) (w + 1)
  obtain ⟨sP, sM⟩ :=
    chart_source_rows_initial hχ hch P 0 SkewGluing.translate_zero.symm (j := j) hj hjM
  have paired (i l : Fin (w + 1)) (hi : i.val ≠ 0) :
      pB m L (j * p) w i l + pB m (antiT L) (j * p) w i l =
        pB m L 0 w i l + pB m (antiT L) 0 w i l := by
    have hj' := congrFun (congrFun (pSum j) i) l
    have h0 := congrFun (congrFun (pSum 0) i) l
    simp only [pB, Matrix.add_apply, zero_mul] at hj' h0
    rw [sP i (fun h => hi (congrArg Fin.val h)) l, sM i (fun h => hi (congrArg Fin.val h)) l]
      at hj'
    exact hj'.symm.trans h0
  rcases hOne with h | h
  · refine ⟨h, fun i hi l => ?_⟩
    have hpair := paired i l hi
    rw [h i hi l] at hpair
    exact add_left_cancel hpair
  · refine ⟨fun i hi l => ?_, h⟩
    have hpair := paired i l hi
    rw [h i hi l] at hpair
    exact add_right_cancel hpair

/-- Data at the first observed stop of the two-free-first cell comparison. -/
structure CellObservedStop {r p w M : ℕ} (P Q : Profile (r + 1))
    (e : Prof.span Q = Prof.span P) where
  /-- Board data at the first internal head. -/
  first : EnterBoardData (Prof.span P) w p
  source : first.LF = Prof.properPaddedInverse P
  mate : first.LH = castBoard Q e
  /-- The first spanning free pair before the first cell start, or the first cell start. -/
  index : ℕ
  positive : 1 ≤ index
  internal : index < M
  before : ∀ i, 1 ≤ i → i < index → ¬ CoverHead Q p w i ∧ ¬ CoverHead Q p w (M - i)
  zero_corners : ∀ i, 1 ≤ i → i < index → BothCornersZeroAt Q p w i
  free_cuts : FreeHeadCuts first.LH p w M (CoverHead Q p w)
  terminal_cut : IsCut first.LH (M * p)
  free_first_plus : ∀ x, rhoRow w (boardW (Prof.span P) first.LH jtSeries) ⬝ᵥ x = 0 →
    pB (Prof.span P) first.LH p w *ᵥ x = pB (Prof.span P) first.LH (M * p) w *ᵥ x
  free_first_minus : ∀ x, rhoRow w (boardW (Prof.span P) first.LH jtSeries) ⬝ᵥ x = 0 →
    pB (Prof.span P) (antiT first.LH) p w *ᵥ x = pB (Prof.span P) (antiT first.LH) (M * p) w *ᵥ x
  stop_plus : Cell.RowEq (pB (Prof.span P) first.LH (index * p) w) (pB (Prof.span P) first.LH 0 w)
  stop_minus : Cell.RowEq (pB (Prof.span P) (antiT first.LH) (index * p) w)
    (pB (Prof.span P) (antiT first.LH) 0 w)
  row_source_plus : NoLaterRows (Prof.span P) w (index * p) first.LF
  row_source_minus : NoLaterRows (Prof.span P) w (index * p) (antiT first.LF)
  row_mate_plus : NoLaterRows (Prof.span P) w (index * p) first.LH
  row_mate_minus : NoLaterRows (Prof.span P) w (index * p) (antiT first.LH)

set_option maxHeartbeats 1000000 in
-- The two stop alternatives transport the bundled cut and row certificates to the same board.
/-- Stop at the first spanning free pair, or at the first cell start if none spans earlier. -/
theorem cell_observed_stop {r s p : ℕ} {P Q : Profile (r + 1)} (K : Profile s) {χ : Chart}
    (hχ : IsProperLegalOfPitch χ p) (hch : χ.IsChartOf P.cells) (hS : P.schur = Q.schur)
    (e : Prof.span Q = Prof.span P) (hw : 0 < χ.ω.width)
    (hK : Prof.span K = p + χ.ω.width) (hwin : WindowsAgree p K.cells Q.cells)
    (hcells : AllLargeAreCells Q p χ.ω.width) (hlarge : ∃ a l, LargeComp Q p χ.ω.width a l)
    (hfree : ¬ ((∃ l, LargeComp Q p χ.ω.width 1 l) ∨
      ∃ a l, LargeComp Q p χ.ω.width a l ∧ a + l = span χ.D - 1)) :
    Nonempty (CellObservedStop (p := p) (w := χ.ω.width) (M := span χ.D) P Q e) := by
  classical
  obtain ⟨k₀, hk₀, hk₀M, hbefore₀, _, hcuts₀, _, _, _⟩ :=
    cell_free_first_observations K hχ hch hS e hK hwin hcells hlarge hfree
  have hsp : Prof.span Q = span χ.D * p + χ.ω.width :=
    e.trans (Prof.span_cells.symm.trans (hχ.span_data hch).1)
  have ED := freeEnterData_of_chart hS hχ.1 hch hχ.2 rfl rfl e hcuts₀ hsp
  obtain ⟨D₀, hLF₀, hLH₀⟩ := ED 1 le_rfl (by omega)
    (hbefore₀ 1 le_rfl (by omega)).1 (hbefore₀ 1 le_rfl (by omega)).2
  obtain ⟨D, hLF, hLH⟩ := enterData_cast (one_mul p) D₀
  rw [hLF₀] at hLF
  rw [hLH₀] at hLH
  obtain ⟨k, hk2, hkM, hbefore, _, hcuts, cM, hplus, hminus, _, rP, rM, rF, rG, rH, rK⟩ :=
    cell_first_stop_geometry K hχ hch hS e hK hwin hcells hlarge hfree D hLF hLH
  by_cases hx : ∃ j, 1 ≤ j ∧ j < k ∧ ¬ BothCornersZeroAt Q p χ.ω.width j
  · let j := Nat.find hx
    have hj := (Nat.find_spec hx).1
    have hjk := (Nat.find_spec hx).2.1
    have hjM : j < span χ.D := hjk.trans hkM
    have hz := (Nat.find_spec hx).2.2
    obtain ⟨r₁, r₂⟩ :=
      cell_spanning_stop_rows hχ hch hS e hw hj hjM ED (hbefore j hj hjk) hz
    have cP := (hcuts j hjM.le (hbefore j hj hjk).1).2
    have cr := (hcuts (span χ.D - j) (by omega) (hbefore j hj hjk).2).1
    have cT : IsCut (antiT D.LH) (j * p + (χ.ω.width + 1)) := by
      apply Ribbon.isCut_antiT_of _ (by
        have := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hjM)
        have hs := (Prof.span_cells.symm.trans (hχ.span_data hch).1 : Prof.span P = _)
        rw [Nat.succ_mul] at this
        omega)
      have h := congrArg (· * p) (Nat.sub_add_cancel hjM.le)
      rw [Nat.add_mul] at h
      have hs := (Prof.span_cells.symm.trans (hχ.span_data hch).1 : Prof.span P = _)
      rw [show Prof.span P + 1 - (j * p + (χ.ω.width + 1)) = (span χ.D - j) * p by omega]
      exact cr
    obtain ⟨sF, sG⟩ := chart_source_noLaterRows hχ hch P 0
      SkewGluing.translate_zero.symm (j := j) hjM
    refine ⟨⟨D, hLF, hLH, j, hj, hjM, fun i hi hij => hbefore i hi (hij.trans hjk),
      ?_, hcuts, cM, hplus, hminus, ?_, ?_, ?_, ?_, noLaterRows_of_cut cP,
      noLaterRows_of_cut cT⟩⟩
    · intro i hi hij
      by_contra hz'
      exact (Nat.find_min hx hij) ⟨hi, hij.trans hjk, hz'⟩
    · rw [hLH]; exact r₁
    · rw [hLH]; exact r₂
    · rw [hLF]; exact sF
    · rw [hLF]; exact sG
  · refine ⟨⟨D, hLF, hLH, k, by omega, hkM, hbefore, ?_, hcuts, cM, hplus, hminus,
      ?_, ?_, rF, rG, rH, rK⟩⟩
    · intro i hi hik
      by_contra hn
      exact hx ⟨i, hi, hik, hn⟩
    · exact fun i hi j => rP i (fun h => hi (congrArg Fin.val h)) j
    · exact fun i hi j => rM i (fun h => hi (congrArg Fin.val h)) j

end SkewRestorationTensor
