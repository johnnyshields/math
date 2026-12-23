/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/SpanHeadInclMinusLocal.lean (dependency closure of the cell admission)
import SkewRestorationClock.Operators.SpanHeadRows
import SkewRestorationClock.Operators.SpanHeadIncl
import SkewRestorationClock.Operators.SpanHeadRowsLocal
import SkewRestorationClock.Operators.SpanHeadInclMinus
import SkewRestorationClock.Operators.SpanHeadInclLocal
import SkewRestorationClock.Ribbon.HeadCutsLocal

/-!
# `lem:span-head`, spanning minus head: the local form

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`).

The statement of `lem_span_head_incl_minus` with the heights `H_B(jp + w) = H_B((j + 1) p - 1) = 1`
at every head
`j < M` replaced by the six heights it consumes: at the first window `H_B(w)` and `H_B(Mp - 1)`, and
at the
head window `t` the heights `H_B(tp - 1)`, `H_B(tp + w)` and their reflections `H_B((M - t)p + w)`,
`H_B((M - t)p - 1)` (`head_cuts_of_local_heights`).  The proof is that of
`lem_span_head_incl_minus`, with `lem_span_head_rows_local` for the rows.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

set_option maxHeartbeats 1600000 in
/-- **The inclusions `Incl` for both readings at an internal head whose minus reading spans.** -/
theorem lem_span_head_incl_minus_local {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {M p w t : ℕ} (hp : 1 ≤ p) (hspan : Prof.span PF = M * p + w)
    (gA : heightB PF.cells w = 1) (gB : heightB PF.cells (M * p - 1) = 1)
    (gC : heightB PF.cells (t * p - 1) = 1) (gD : heightB PF.cells (t * p + w) = 1)
    (gE : heightB PF.cells ((M - t) * p + w) = 1)
    (gF : heightB PF.cells ((M - t) * p - 1) = 1)
    (ht1 : 1 ≤ t) (htM : t < M) (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < w)
    (hw : t * p + (w + 1) ≤ Prof.span PF + 1)
    (hconjF : ∃ s, conjN PF = s + 1) (hconjH : ∃ s, conjN PH = s + 1)
    (hcorner : blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (w + 1) 0
      (Fin.last w) ≠ 0)
    (hsrcIncl : ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      Incl w (t * p) (by omega) hw CF IF ∧
      Incl w (Prof.span PF + 1 - (t * p + (w + 1))) (by omega) (by omega) CF IF ∧
      Incl w (t * p) (by omega) hw (IF.map Fin.revPerm.toEmbedding)
        (CF.map Fin.revPerm.toEmbedding) ∧
      Incl w (Prof.span PF + 1 - (t * p + (w + 1))) (by omega) (by omega)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding)) :
    ∃ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH ∧
      Incl w (t * p) (by omega) hw CH IH ∧
      Incl w (t * p) (by omega) hw (IH.map Fin.revPerm.toEmbedding)
        (CH.map Fin.revPerm.toEmbedding) ∧
      (blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) (t * p) (t * p)
          (w + 1) -
        blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) 0 0 (w + 1) =
        Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
          (blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) (t * p) (t * p)
            (w + 1) 0)) ∧
      (blk (projOp (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) (t * p)
          (t * p) (w + 1) -
        blk (projOp (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) 0 0
          (w + 1) =
        Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
          (blk (projOp (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries)
            (t * p) (t * p) (w + 1) 0)) := by
  have hjp : ∀ j, j < M → j * p + p ≤ M * p := fun j hj => by
    have := Nat.mul_le_mul_right p (show j + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at this
    exact this
  have htp : t * p + p ≤ M * p := hjp t htM
  have htp1 : 1 ≤ t * p := Nat.mul_pos ht1 hp
  have hbm : t * p + (w + 1) ≤ Prof.span PF := by omega
  have hpH : pSpan PH = Prof.span PH := rfl
  -- the original boards and cuts
  obtain ⟨CF, IF, CH, IH, hF, hH, h0F, h0H, hlF, hlH, hK⟩ := span_head_boards PF PH hS hm
  obtain ⟨_, ⟨cF, cF', cFa, cFa'⟩, ⟨cH, cH', cHa, cHa'⟩⟩ :=
    head_cuts_of_local_heights PF PH hS hp hspan htM (fun _ => gC) gD (fun _ => gE) gF
  obtain ⟨_, ⟨_, f0', _, f0a'⟩, ⟨_, c0', _, c0a'⟩⟩ :=
    head_cuts_of_local_heights PF PH hS hp hspan (show 0 < M by omega) (fun h => absurd h (lt_irrefl
      0)) (by simpa using gA) (fun h => absurd h (lt_irrefl 0)) (by simpa using gB)
  have e : t * p + w + 1 = t * p + (w + 1) := by omega
  rw [e] at cH' cF' cFa' cHa'
  have e0 : 0 * p + w + 1 = w + 1 := by omega
  rw [e0] at f0' f0a' c0' c0a'
  obtain ⟨hF2, h0F2, hlF2⟩ := board_antiT hF h0F hlF
  obtain ⟨hH2, h0H2, hlH2⟩ := board_antiT hH h0H hlH
  obtain ⟨i1, i2, i3, i4⟩ := hsrcIncl CF IF hF
  have ha : t * p + (w + 1) + (Prof.span PF + 1 - (t * p + (w + 1))) = Prof.span PF + 1 := by
    omega
  -- the minus head is a profile
  obtain ⟨n, P, hs, hhead, hCs, hIs⟩ := window_profile_of_corner hw0 hw hH2 cHa cHa' hcorner
  -- (B): the columns of the minus head, on the turned boards
  have hB := span_head_cols_abs (m := Prof.span PF) (a := t * p)
    (a' := Prof.span PF + 1 - (t * p + (w + 1))) (w := w) hw0 ha hF2 hH2 h0F2 h0H2 hlF2 hlH2
    (by simp only [antiT_antiT]; exact (add_comm _ _).trans (hK.trans (add_comm _ _)))
    cFa cFa' (by rw [antiT_antiT]; exact cF) (by rw [antiT_antiT]; exact cF')
    cHa cHa' (by rw [antiT_antiT]; exact cH) (by rw [antiT_antiT]; exact cH')
    f0a' (by rw [antiT_antiT]; exact f0') c0a' (by rw [antiT_antiT]; exact c0') P hs hhead
    ⟨i3, i4, by rw [map_rev_rev, map_rev_rev]; exact i1, by rw [map_rev_rev, map_rev_rev]; exact i2⟩
  -- the conjugate pair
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
  have hMp : 0 < M * p := Nat.mul_pos (by omega) (by omega)
  have hlt1 : t * p < M * p := Nat.mul_lt_mul_of_pos_right htM (by omega)
  have hlt2 : (M - t) * p < M * p := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have qhA : heightB QF.cells w = 1 := (heightB_conj_iff hQF (p := w) (by omega)).mpr gA
  have qhB : heightB QF.cells (M * p - 1) = 1 :=
    (heightB_conj_iff hQF (p := M * p - 1) (by omega)).mpr gB
  have qhC : heightB QF.cells (t * p - 1) = 1 :=
    (heightB_conj_iff hQF (p := t * p - 1) (by omega)).mpr gC
  have qhD : heightB QF.cells (t * p + w) = 1 :=
    (heightB_conj_iff hQF (p := t * p + w) (by omega)).mpr gD
  have qhE : heightB QF.cells ((M - t) * p + w) = 1 :=
    (heightB_conj_iff hQF (p := (M - t) * p + w) (by omega)).mpr gE
  have qhF : heightB QF.cells ((M - t) * p - 1) = 1 :=
    (heightB_conj_iff hQF (p := (M - t) * p - 1) (by omega)).mpr gF
  obtain ⟨_, ⟨cFc, cFc', cFac, cFac'⟩, ⟨cHc, cHc', cHac, cHac'⟩⟩ :=
    head_cuts_of_local_heights QF QH hSc hp hspQ htM (fun _ => qhC) qhD (fun _ => qhE) qhF
  obtain ⟨_, ⟨_, f0c', _, f0ac'⟩, ⟨_, c0c', _, c0ac'⟩⟩ :=
    head_cuts_of_local_heights QF QH hSc hp hspQ (show 0 < M by omega) (fun h => absurd h (lt_irrefl
      0)) (by simpa using qhA) (fun h => absurd h (lt_irrefl 0)) (by simpa using qhB)
  rw [e] at cHc' cFc' cFac' cHac'
  rw [e0] at f0c' f0ac' c0c' c0ac'
  have hwc : t * p + (w + 1) ≤ Prof.span QF + 1 := by omega
  obtain ⟨hFc2, h0Fc2, hlFc2⟩ := board_antiT hFc h0Fc hlFc
  obtain ⟨hHc2, h0Hc2, hlHc2⟩ := board_antiT hHc h0Hc hlHc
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
  have hpH : pSpan PH = Prof.span PH := rfl
  have hCC : ∀ y : ℕ, y ∈ natSet CFc ↔ 1 ≤ y ∧ y + 1 ≤ Prof.span PF ∧ y ∉ natSet IF := fun y => by
    rw [hFcnat.1, hFnat.2]; exact mem_natC_conj hQF y
  have hII : ∀ y : ℕ, y ∈ natSet IFc ↔ 1 ≤ y ∧ y + 1 ≤ Prof.span PF ∧ y ∉ natSet CF := fun y => by
    rw [hFcnat.2, hFnat.1]; exact mem_natR_conj hQF y
  have hCCr := conj_rel_turn (m := Prof.span PF) rfl hspF hII
  have hIIr := conj_rel_turn (m := Prof.span PF) rfl hspF hCC
  have hCCh : ∀ y : ℕ, y ∈ natSet CHc ↔ 1 ≤ y ∧ y + 1 ≤ Prof.span PF ∧ y ∉ natSet IH :=
    fun y => by
    rw [hHcnat.1, hHnat.2, mem_natC_conj hQH]
    constructor <;> rintro ⟨h1', h2', h3'⟩ <;> exact ⟨h1', by omega, h3'⟩
  have hIIh : ∀ y : ℕ, y ∈ natSet IHc ↔ 1 ≤ y ∧ y + 1 ≤ Prof.span PF ∧ y ∉ natSet CH :=
    fun y => by
    rw [hHcnat.2, hHnat.1, mem_natR_conj hQH]
    constructor <;> rintro ⟨h1', h2', h3'⟩ <;> exact ⟨h1', by omega, h3'⟩
  have ic1 := incl_conj (by omega) hw (by omega) hwc hbm hCC hII i1
  have ic2 := incl_conj (by omega) (by omega) (by omega) (by omega) (by omega) hCC hII i2
  have ic3 := incl_conj (by omega) hw (by omega) hwc hbm hCCr hIIr i3
  have ic4 := incl_conj (by omega) (by omega) (by omega) (by omega) (by omega) hCCr hIIr i4
  -- the conjugate of the minus head
  have hspQP : Prof.span (conjProfile P) = w := by
    have : Prof.span (conjProfile P) = Prof.span P := (isConjOf_conjProfile P).2.2
    omega
  have hIsm : winSel (t * p) w hw (CH.map Fin.revPerm.toEmbedding) =
      insert (Fin.last w) (Prof.selI P w) := hIs
  have hCsm : winSel (t * p) w hw (IH.map Fin.revPerm.toEmbedding) =
      insert 0 (Prof.selC P w) := hCs
  have hrelI := conj_rel_turn (m := Prof.span PF) rfl hspF hIIh
  have hrelC := conj_rel_turn (m := Prof.span PF) rfl hspF hCCh
  have hCsc : winSel (t * p) w hwc (IHc.map Fin.revPerm.toEmbedding) =
      insert 0 (Prof.selC (conjProfile P) w) :=
    win_conj_C P hs hw0 hw hwc htp1 hbm hIsm hrelI
  have hIsc : winSel (t * p) w hwc (CHc.map Fin.revPerm.toEmbedding) =
      insert (Fin.last w) (Prof.selI (conjProfile P) w) :=
    win_conj_I P hs hw0 hw hwc htp1 hbm hCsm hrelC
  have hheadc : blk (antiT (hmc ▸ Prof.properPaddedInverse QH)) (t * p) (t * p) (w + 1) =
      hspQP ▸ Prof.fullPaddedInverse (conjProfile P) := by
    have hb := isPaddedInverse_blk hHc2 hwc cHac cHac'
    have hb' : IsPaddedInverse (mulMat w jtSeries)
        (blk (antiT (hmc ▸ Prof.properPaddedInverse QH)) (t * p) (t * p) (w + 1))
        (insert 0 (Prof.selC (conjProfile P) w))
        (insert (Fin.last w) (Prof.selI (conjProfile P) w)) := by
      rw [← hCsc, ← hIsc]; exact hb
    exact padded_unique hb' (full_window_data (conjProfile P) hspQP)
  have ha' : (t * p + (w + 1)) + (Prof.span PF + 1 - (t * p + (w + 1))) = Prof.span QF + 1 := by
    omega
  -- (D): the rows of the minus head, from the columns of the conjugate minus head
  have qhD := span_head_cols_abs (m := Prof.span QF) (a := t * p)
    (a' := Prof.span PF + 1 - (t * p + (w + 1))) (w := w) hw0 ha' hFc2 hHc2 h0Fc2 h0Hc2 hlFc2
    hlHc2 (by simp only [antiT_antiT]; exact (add_comm _ _).trans (hKc.trans (add_comm _ _)))
    cFac cFac' (by rw [antiT_antiT]; exact cFc) (by rw [antiT_antiT]; exact cFc')
    cHac cHac' (by rw [antiT_antiT]; exact cHc) (by rw [antiT_antiT]; exact cHc')
    f0ac' (by rw [antiT_antiT]; exact f0c') c0ac' (by rw [antiT_antiT]; exact c0c')
    (conjProfile P) hspQP hheadc
    ⟨ic3, ic4, by rw [map_rev_rev, map_rev_rev]; exact ic1,
      by rw [map_rev_rev, map_rev_rev]; exact ic2⟩
  have hI1 : ∀ y ∈ natSet (CH.map Fin.revPerm.toEmbedding), 1 ≤ y := by
    intro y hy
    obtain ⟨h1', h2'⟩ := (mem_natSet_map_rev CH y).mp hy
    rw [hHnat.1] at h2'
    have := (natC_lt PH h2').2
    omega
  have hD : winSel 0 w (by omega) (CH.map Fin.revPerm.toEmbedding) ⊆
      winSel (t * p) w hw (CH.map Fin.revPerm.toEmbedding) :=
    rows_of_conj_cols (m := Prof.span PF) (by omega) hw (by omega) hwc htp1 hbm hI1 hrelI qhD
  have hBsub : winSel (t * p) w hw (IH.map Fin.revPerm.toEmbedding) ⊆
      insert 0 (winSel 0 w (by omega) (IH.map Fin.revPerm.toEmbedding)) := by
    intro x hx
    by_cases h0 : x = 0
    · exact Finset.mem_insert.mpr (Or.inl h0)
    · exact Finset.mem_insert_of_mem ((mem_winSel_iff (by omega) _ x).mpr
        ((mem_natSet_iff _ _).mpr (hB x h0 hx)))
  -- the plus board and `Y = 0`, from the minus inclusions on the turned boards
  obtain ⟨e', he'⟩ := exists_sorted_pairing (padded_card_eq hH2)
  have hweak := padded_col_le_row hH2 e' he'
  have hvar := exists_variation (Prof.span PF)
  obtain ⟨CFx, IFx, CHx, IHx, hFx, hHx, hχ⟩ := span_head_boards_chi PF PH hS hm
  obtain ⟨rfl, rfl⟩ := padded_sel_unique hFx hF
  obtain ⟨rfl, rfl⟩ := padded_sel_unique hHx hH
  have hχt : coeff (Prof.span PF) (valueV (Prof.span PF)
        (antiT (Prof.properPaddedInverse PF)) jtSeries) =
      coeff (Prof.span PF) (valueV (Prof.span PF)
        (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) := by
    rw [chi_antiT, chi_antiT]; exact hχ
  have hm1 := incl_minus_of_plus he' hweak hF2 hH2 h0F2 h0H2 hlF2 hlH2 hχt hw cFa cFa' f0a'
    (by rw [antiT_antiT]; exact cF) (by rw [antiT_antiT]; exact cF') (by rw [antiT_antiT]; exact
    f0')
    cHa cHa' c0a' (by rw [antiT_antiT]; exact cH) (by rw [antiT_antiT]; exact cH')
    (by rw [antiT_antiT]; exact c0')
    i3.1 i3.2 (by rw [map_rev_rev]; exact i1.1) (by rw [map_rev_rev]; exact i1.2) htp1 hvar hD hBsub
  have hE := enter_zero_of_plus he' hweak hF2 hH2 h0F2 h0H2 hlF2 hlH2 hχt hw cFa cFa' f0a'
    (by rw [antiT_antiT]; exact cF) (by rw [antiT_antiT]; exact cF') (by rw [antiT_antiT]; exact
    f0')
    cHa cHa' c0a' (by rw [antiT_antiT]; exact cH) (by rw [antiT_antiT]; exact cH')
    (by rw [antiT_antiT]; exact c0')
    i3.1 i3.2 (by rw [map_rev_rev]; exact i1.1) (by rw [map_rev_rev]; exact i1.2) htp1 hvar hD hBsub
  rw [antiT_antiT] at hE
  rw [map_rev_rev, map_rev_rev] at hm1
  exact ⟨CHx, IHx, hH, hm1, ⟨hD, hBsub⟩, hE.2, hE.1⟩

end SkewRestorationClock.Operators
