/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2RowsMain.lean (dependency closure of the cell admission)
import SkewRestorationClock.Operators.Tied2Rows

/-!
# The rows of the leading windows of two tied heads agree: the statement

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "the literal flags, the same at sites `1` through `M`".

`tied_rows_eq`: for an internal head `s` and the terminal head `M`, when the leading components of the
two mate readings at both heads have the same color (the corner of the window block is nonzero and the
Schur functions of the four components are associate), the selected rows of the leading window of the
mate at the head `s` are those at the head `M`, in the plus reading and in the minus reading.  The
absent rows of the window are the columns of the conjugate board (`conj_win_head`), where
`tied_win_sel_eq_b` applies.  The conjugate colors at the head `M` are those at the head `s`: the corners of
the conjugate mate blocks are, as an unordered pair, those of the conjugate source blocks
(`source_mate_corner_data_win`), which agree at `s` and `M`, and the two mate corners at `s` agree.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **The rows of the leading windows of the heads `s` and `M` of the mate agree.** -/
theorem tied_rows_eq {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {M p w d s : ℕ} (hp : 1 ≤ p) (hspan : Prof.span PF = M * p + w)
    (hd0 : 0 < d) (hdw : d + 1 ≤ w) (hs1 : 1 ≤ s) (hsM : s < M)
    (hm : Prof.span PH = Prof.span PF)
    (h1 : ∀ j, j < M → heightB PF.cells (j * p + w) = 1)
    (h2 : ∀ j, j < M → heightB PF.cells ((j + 1) * p - 1) = 1)
    (hall : ∀ i ≤ M, heightB PF.cells (i * p + d) = 1 ∧
      heightB PF.cells (i * p + (w - d - 1)) = 1)
    (hconjF : ∃ s, conjN PF = s + 1) (hconjH : ∃ s, conjN PH = s + 1)
    (hws : s * p + (d + 1) ≤ Prof.span PF + 1) (hwM : M * p + (d + 1) ≤ Prof.span PF + 1)
    (hcs : blk (hm ▸ Prof.properPaddedInverse PH) (s * p) (s * p) (d + 1) 0 (Fin.last d) ≠ 0)
    (hcsm : blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (s * p) (s * p) (d + 1) 0
      (Fin.last d) ≠ 0)
    (hcM : blk (hm ▸ Prof.properPaddedInverse PH) (M * p) (M * p) (d + 1) 0 (Fin.last d) ≠ 0)
    (hcMm : blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (M * p) (M * p) (d + 1) 0
      (Fin.last d) ≠ 0)
    (hA1 : ∀ {n n' : ℕ} (P : Profile n) (P' : Profile n') (hs : Prof.span P = d)
      (hs' : Prof.span P' = d),
      blk (hm ▸ Prof.properPaddedInverse PH) (s * p) (s * p) (d + 1) =
        hs ▸ Prof.fullPaddedInverse P →
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (s * p) (s * p) (d + 1) =
        hs' ▸ Prof.fullPaddedInverse P' → Associated P.schur P'.schur)
    (hsrcSel : ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      winSel (s * p) d hws CF = winSel (M * p) d hwM CF ∧
        winSel (s * p) d hws IF = winSel (M * p) d hwM IF ∧
        winSel (s * p) d hws (CF.map Fin.revPerm.toEmbedding) =
          winSel (M * p) d hwM (CF.map Fin.revPerm.toEmbedding) ∧
        winSel (s * p) d hws (IF.map Fin.revPerm.toEmbedding) =
          winSel (M * p) d hwM (IF.map Fin.revPerm.toEmbedding))
    (hsrcIncl : ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      Incl d (s * p) (by omega) hws CF IF ∧
      Incl d (s * p) (by omega) hws (IF.map Fin.revPerm.toEmbedding)
        (CF.map Fin.revPerm.toEmbedding)) :
    ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      winSel (s * p) d hws IH = winSel (M * p) d hwM IH ∧
        winSel (s * p) d hws (CH.map Fin.revPerm.toEmbedding) =
          winSel (M * p) d hwM (CH.map Fin.revPerm.toEmbedding) := by
  intro CH0 IH0 hH0
  have hsp : s * p + p ≤ M * p := by
    have := Nat.mul_le_mul_right p (show s + 1 ≤ M by omega)
    rwa [Nat.add_mul, one_mul] at this
  have hs1p : 1 ≤ s * p := Nat.mul_pos hs1 hp
  have hM1p : 1 ≤ M * p := Nat.mul_pos (by omega) hp
  have hbm : s * p + (d + 1) ≤ Prof.span PF := by omega
  have hbM : M * p + (d + 1) ≤ Prof.span PF := by omega
  obtain ⟨CF, IF, CH, IH, hF, hH, h0F, h0H, hlF, hlH, hK⟩ := span_head_boards PF PH hS hm
  obtain ⟨e1, e2⟩ := padded_sel_unique hH0 hH
  rw [e1, e2]
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlH
  -- the cuts of the original boards
  have wcs := winCuts_lead PF PH hS hm hp hspan hdw hs1 hsM.le h1 h2 hall
  have wcM := winCuts_lead PF PH hS hm hp hspan hdw (show 1 ≤ M by omega) le_rfl h1 h2 hall
  -- the leading components of the mate at the heads `s` and `M`
  obtain ⟨n1, P1, hP1, hh1, hC1, hI1⟩ := window_profile_of_corner hd0 hws hH wcs.2.1 wcs.2.2.1 hcs
  obtain ⟨n1', P1', hP1', hh1', hC1', hI1'⟩ :=
    window_profile_of_corner hd0 hws hH' wcs.2.2.2.1 wcs.2.2.2.2 hcsm
  obtain ⟨n2, P2, hP2, hh2, hC2, hI2⟩ := window_profile_of_corner hd0 hwM hH wcM.2.1 wcM.2.2.1 hcM
  obtain ⟨n2', P2', hP2', hh2', hC2', hI2'⟩ :=
    window_profile_of_corner hd0 hwM hH' wcM.2.2.2.1 wcM.2.2.2.2 hcMm
  -- the conjugate profiles and their boards
  obtain ⟨sF, hsF⟩ := hconjF
  obtain ⟨sH, hsH⟩ := hconjH
  obtain ⟨QF, hQF, hQFs⟩ := exists_conj_succ PF hsF
  obtain ⟨QH, hQH, hQHs⟩ := exists_conj_succ PH hsH
  have hSc : QF.schur = QH.schur := by rw [hQFs, hQHs, hS]
  have hspF : Prof.span QF = Prof.span PF := hQF.2.2
  have hspH : Prof.span QH = Prof.span PH := hQH.2.2
  have hmc : Prof.span QH = Prof.span QF := by omega
  have hspQ : Prof.span QF = M * p + w := by omega
  obtain ⟨CFc, IFc, CHc, IHc, hFc, hHc, h0Fc, h0Hc, hlFc, hlHc, hKc⟩ :=
    span_head_boards QF QH hSc hmc
  obtain ⟨hFc', h0Fc', hlFc'⟩ := board_antiT hFc h0Fc hlFc
  obtain ⟨hHc', h0Hc', hlHc'⟩ := board_antiT hHc h0Hc hlHc
  -- heights of the conjugate source
  have hjp : ∀ j, j < M → j * p + p ≤ M * p := fun j hj => by
    have := Nat.mul_le_mul_right p (show j + 1 ≤ M by omega)
    rwa [Nat.add_mul, one_mul] at this
  have hjp' : ∀ j, j ≤ M → j * p ≤ M * p := fun j hj => Nat.mul_le_mul_right p hj
  have h1c : ∀ j, j < M → heightB QF.cells (j * p + w) = 1 := fun j hj =>
    (heightB_conj_iff hQF (p := j * p + w) (by have := hjp j hj; omega)).mpr (h1 j hj)
  have h2c : ∀ j, j < M → heightB QF.cells ((j + 1) * p - 1) = 1 := fun j hj =>
    (heightB_conj_iff hQF (p := (j + 1) * p - 1) (by
      have := Nat.mul_le_mul_right p (show j + 1 ≤ M by omega)
      have h3 : 1 ≤ (j + 1) * p := Nat.mul_pos (by omega) hp
      omega)).mpr (h2 j hj)
  have hallc : ∀ i ≤ M, heightB QF.cells (i * p + d) = 1 ∧
      heightB QF.cells (i * p + (w - d - 1)) = 1 := fun i hi =>
    ⟨(heightB_conj_iff hQF (p := i * p + d) (by have := hjp' i hi; omega)).mpr (hall i hi).1,
      (heightB_conj_iff hQF (p := i * p + (w - d - 1)) (by have := hjp' i hi; omega)).mpr
        (hall i hi).2⟩
  have wcsc := winCuts_lead QF QH hSc hmc hp hspQ hdw hs1 hsM.le h1c h2c hallc
  have wcMc := winCuts_lead QF QH hSc hmc hp hspQ hdw (show 1 ≤ M by omega) le_rfl h1c h2c hallc
  have wc0c := winCuts_init QF QH hSc hmc hspQ hdw hallc
  -- values of the selections
  have hFnat : natSet CF = natC PF ∧ natSet IF = natR PF := by
    obtain ⟨e1, e2⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse PF)
    rw [e1, e2, natSet_image_properCol, natSet_image_properRow]; exact ⟨rfl, rfl⟩
  have hHnat : natSet CH = natC PH ∧ natSet IH = natR PH := by
    have := natSet_sel_cast hm (Prof.isPaddedInverse_properPaddedInverse PH) hH
    rw [this.1, this.2, natSet_image_properCol, natSet_image_properRow]; exact ⟨rfl, rfl⟩
  have hFcnat : natSet CFc = natC QF ∧ natSet IFc = natR QF := by
    obtain ⟨e1, e2⟩ := padded_sel_unique hFc (Prof.isPaddedInverse_properPaddedInverse QF)
    rw [e1, e2, natSet_image_properCol, natSet_image_properRow]; exact ⟨rfl, rfl⟩
  have hHcnat : natSet CHc = natC QH ∧ natSet IHc = natR QH := by
    have := natSet_sel_cast hmc (Prof.isPaddedInverse_properPaddedInverse QH) hHc
    rw [this.1, this.2, natSet_image_properCol, natSet_image_properRow]; exact ⟨rfl, rfl⟩
  have hpH : pSpan PH = Prof.span PF := hm
  have hCC : ∀ y : ℕ, y ∈ natSet CFc ↔ 1 ≤ y ∧ y + 1 ≤ Prof.span PF ∧ y ∉ natSet IF := fun y => by
    rw [hFcnat.1, hFnat.2]; exact mem_natC_conj hQF y
  have hII : ∀ y : ℕ, y ∈ natSet IFc ↔ 1 ≤ y ∧ y + 1 ≤ Prof.span PF ∧ y ∉ natSet CF := fun y => by
    rw [hFcnat.2, hFnat.1]; exact mem_natR_conj hQF y
  have hCH : ∀ y : ℕ, y ∈ natSet CHc ↔ 1 ≤ y ∧ y + 1 ≤ Prof.span PF ∧ y ∉ natSet IH := fun y => by
    rw [hHcnat.1, hHnat.2, mem_natC_conj hQH y, hpH]
  have hIH : ∀ y : ℕ, y ∈ natSet IHc ↔ 1 ≤ y ∧ y + 1 ≤ Prof.span PF ∧ y ∉ natSet CH := fun y => by
    rw [hHcnat.2, hHnat.1, mem_natR_conj hQH y, hpH]
  have hCCr := conj_rel_turn (m := Prof.span PF) rfl hspF hII
  have hIIr := conj_rel_turn (m := Prof.span PF) rfl hspF hCC
  have hCHr := conj_rel_turn (m := Prof.span PF) rfl hspF hIH
  have hIHr := conj_rel_turn (m := Prof.span PF) rfl hspF hCH
  -- the source residue at the head `s` (conjugate boards)
  have hwc : s * p + (d + 1) ≤ Prof.span QF + 1 := by omega
  have hwMc : M * p + (d + 1) ≤ Prof.span QF + 1 := by omega
  obtain ⟨i1, i3⟩ := hsrcIncl CF IF hF
  have ic1 := incl_conj (by omega) hws (by omega) hwc hbm hCC hII i1
  have ic3 := incl_conj (by omega) hws (by omega) hwc hbm hCCr hIIr i3
  obtain ⟨⟨cF, cF', cFa, cFa'⟩, -⟩ := id wcsc
  obtain ⟨⟨cM, cM', cMa, cMa'⟩, -⟩ := id wcMc
  obtain ⟨⟨f0, f0', f0a, f0a'⟩, -⟩ := id wc0c
  have hZ1 : ∀ (c : KK) (ι : LambdaField →+* LaurentSeries KK),
      (∀ q : Lambda, ι (algebraMap Lambda LambdaField q) = expandHom ⟨d, hd0⟩ c q) →
      SourceResidueRowB (Prof.properPaddedInverse QF) (s * p) d ι := fun c ι hι =>
    sourceResidueRow_of_first_b hd0 hwc hFc h0Fc hlFc cF cF' f0' cFa cFa' f0a' ic1 ic3 ι c hι
      (fun j => first_row_sum_simplePole hd0 hwc hFc hFc' h0Fc h0Fc' cF cF' f0' cFa cFa' f0a' ι c
        hι j)
  -- the source residue at the head `M`: the principal blocks of the source windows agree
  obtain ⟨sC, sI, sCt, sIt⟩ := hsrcSel CF IF hF
  have hbl : blk (Prof.properPaddedInverse QF) (s * p) (s * p) (d + 1) =
      blk (Prof.properPaddedInverse QF) (M * p) (M * p) (d + 1) :=
    blk_eq_of_winSel hFc hwc hwMc cF cF' cM cM'
      (conj_winSel_eq hws hwM hwc hwMc hs1p hM1p hbm hbM hCC sI)
      (conj_winSel_eq hws hwM hwc hwMc hs1p hM1p hbm hbM hII sC)
  have hblt : blk (antiT (Prof.properPaddedInverse QF)) (s * p) (s * p) (d + 1) =
      blk (antiT (Prof.properPaddedInverse QF)) (M * p) (M * p) (d + 1) :=
    blk_eq_of_winSel hFc' hwc hwMc cFa cFa' cMa cMa'
      (conj_winSel_eq hws hwM hwc hwMc hs1p hM1p hbm hbM hCCr sCt)
      (conj_winSel_eq hws hwM hwc hwMc hs1p hM1p hbm hbM hIIr sIt)
  have hZ2 : ∀ (c : KK) (ι : LambdaField →+* LaurentSeries KK),
      (∀ q : Lambda, ι (algebraMap Lambda LambdaField q) = expandHom ⟨d, hd0⟩ c q) →
      SourceResidueRowB (Prof.properPaddedInverse QF) (M * p) d ι := fun c ι hι =>
    sourceResidueRowB_congr ι hbl hblt (hZ1 c ι hι)
  -- the window selections of the conjugate mate
  obtain ⟨hCs1c, hIs1c, hq1x, hb1x⟩ := conj_win_head P1 hP1 hd0 hws hwc hs1p hbm hC1 hI1 hCH hIH hHc
    wcsc.2.1 wcsc.2.2.1
  obtain ⟨hCs1c', hIs1c', hq1y, hb1y⟩ := conj_win_head P1' hP1' hd0 hws hwc hs1p hbm hC1' hI1' hCHr hIHr
    hHc' wcsc.2.2.2.1 wcsc.2.2.2.2
  obtain ⟨hCs2c, hIs2c, hq2x, hb2x⟩ := conj_win_head P2 hP2 hd0 hwM hwMc hM1p hbM hC2 hI2 hCH hIH hHc
    wcMc.2.1 wcMc.2.2.1
  obtain ⟨hCs2c', hIs2c', hq2y, hb2y⟩ := conj_win_head P2' hP2' hd0 hwM hwMc hM1p hbM hC2' hI2' hCHr hIHr
    hHc' wcMc.2.2.2.1 wcMc.2.2.2.2
  -- equal terminal Schur complements of the four conjugate components
  have hq1 := span_conj_eq P1 hP1
  have hq1' := span_conj_eq P1' hP1'
  have hq2 := span_conj_eq P2 hP2
  have hq2' := span_conj_eq P2' hP2'
  have hχ1 := chi_conj_eq P1 P1' hd0 hq1 hq1' (hA1 P1 P1' hP1 hP1' hh1 hh1')
  -- the conjugate colors at the head `M` from those at the head `s`: the corners of the conjugate
  -- mate blocks are, as pairs, those of the conjugate source blocks, which agree at `s` and `M`
  have c1 := conj_win_corner P1 hq1x hb1x
  have c1' := conj_win_corner P1' hq1y hb1y
  have c2 := conj_win_corner P2 hq2x hb2x
  have c2' := conj_win_corner P2' hq2y hb2y
  obtain ⟨pS, -⟩ := source_mate_corner_data_win p QF QH hSc s hmc wcsc (by simpa using wc0c) hd0 hwc
  obtain ⟨pM, -⟩ := source_mate_corner_data_win p QF QH hSc M hmc wcMc (by simpa using wc0c) hd0 hwMc
  have hcc : blk (hmc ▸ Prof.properPaddedInverse QH) (s * p) (s * p) (d + 1) 0 (Fin.last d) =
      blk (antiT (hmc ▸ Prof.properPaddedInverse QH)) (s * p) (s * p) (d + 1) 0 (Fin.last d) := by
    rw [c1, c1', hχ1]
  have eA : blk (Prof.properPaddedInverse QF) (s * p) (s * p) (d + 1) 0 (Fin.last d) =
      blk (Prof.properPaddedInverse QF) (M * p) (M * p) (d + 1) 0 (Fin.last d) := by rw [hbl]
  have eB : blk (antiT (Prof.properPaddedInverse QF)) (s * p) (s * p) (d + 1) 0 (Fin.last d) =
      blk (antiT (Prof.properPaddedInverse QF)) (M * p) (M * p) (d + 1) 0 (Fin.last d) := by
    rw [hblt]
  have hsc : blk (Prof.properPaddedInverse QF) (s * p) (s * p) (d + 1) 0 (Fin.last d) =
        blk (hmc ▸ Prof.properPaddedInverse QH) (s * p) (s * p) (d + 1) 0 (Fin.last d) ∧
      blk (antiT (Prof.properPaddedInverse QF)) (s * p) (s * p) (d + 1) 0 (Fin.last d) =
        blk (hmc ▸ Prof.properPaddedInverse QH) (s * p) (s * p) (d + 1) 0 (Fin.last d) := by
    rcases pS with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, by rw [h2, ← hcc]⟩
    · exact ⟨by rw [h1, ← hcc], h2⟩
  have hMc : blk (hmc ▸ Prof.properPaddedInverse QH) (M * p) (M * p) (d + 1) 0 (Fin.last d) =
        blk (hmc ▸ Prof.properPaddedInverse QH) (s * p) (s * p) (d + 1) 0 (Fin.last d) ∧
      blk (antiT (hmc ▸ Prof.properPaddedInverse QH)) (M * p) (M * p) (d + 1) 0 (Fin.last d) =
        blk (hmc ▸ Prof.properPaddedInverse QH) (s * p) (s * p) (d + 1) 0 (Fin.last d) := by
    rcases pM with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by rw [← h1, ← eA, hsc.1], by rw [← h2, ← eB, hsc.2]⟩
    · exact ⟨by rw [← h2, ← eB, hsc.2], by rw [← h1, ← eA, hsc.1]⟩
  have hχ2 : coeff d (valueV d (hq1 ▸ Prof.properPaddedInverse (conjProfile P1)) jtSeries) =
      coeff d (valueV d (hq2 ▸ Prof.properPaddedInverse (conjProfile P2)) jtSeries) := by
    have := hMc.1.symm
    rw [c1, c2] at this
    exact inv_injective this
  have hχ2' : coeff d (valueV d (hq1 ▸ Prof.properPaddedInverse (conjProfile P1)) jtSeries) =
      coeff d (valueV d (hq2' ▸ Prof.properPaddedInverse (conjProfile P2')) jtSeries) := by
    have := hMc.2.symm
    rw [c1, c2'] at this
    exact inv_injective this
  have key := tied_win_sel_eq_b (a := s * p) (b := M * p) (w := d)
    (LF := Prof.properPaddedInverse QF) (LH := hmc ▸ Prof.properPaddedInverse QH) hFc hHc h0Fc
    h0Hc hlFc hlHc hKc (conjProfile P1) (conjProfile P1') (conjProfile P2) (conjProfile P2') hq1
    hq1' hq2 hq2' hd0 wcsc wcMc wc0c hwc hwMc hCs1c hIs1c hCs1c' hIs1c' hCs2c hIs2c hCs2c'
    hIs2c' hχ1 hχ2 hχ2' hZ1 hZ2
  obtain ⟨kc, kc'⟩ := key
  -- back to the rows of the original windows
  have rows : ∀ {k k' : ℕ} (Q : Profile k) (Q' : Profile k'), Prof.span Q = d → Prof.span Q' = d →
      Prof.selC (conjProfile Q) d = Prof.selC (conjProfile Q') d →
      insert (Fin.last d) (Prof.selI Q d) = insert (Fin.last d) (Prof.selI Q' d) :=
    fun Q Q' hq hq' hk => by
      ext x
      have e1 := mem_insert_selC_conj Q hq hd0 x
      have e2 := mem_insert_selC_conj Q' hq' hd0 x
      rw [hk] at e1
      constructor
      · intro h
        by_contra h'
        exact (e1.mp (e2.mpr h')) h
      · intro h
        by_contra h'
        exact (e2.mp (e1.mpr h')) h
  refine ⟨?_, ?_⟩
  · exact ((show winSel (s * p) d hws IH = insert (Fin.last d) (Prof.selI P1 d) from hI1).trans
      (rows P1 P2 hP1 hP2 kc)).trans
      (show winSel (M * p) d hwM IH = insert (Fin.last d) (Prof.selI P2 d) from hI2).symm
  · exact ((show winSel (s * p) d hws (CH.map Fin.revPerm.toEmbedding) =
        insert (Fin.last d) (Prof.selI P1' d) from hI1').trans
      (rows P1' P2' hP1' hP2' kc')).trans
      (show winSel (M * p) d hwM (CH.map Fin.revPerm.toEmbedding) =
        insert (Fin.last d) (Prof.selI P2' d) from hI2').symm

end SkewRestorationClock.Operators
