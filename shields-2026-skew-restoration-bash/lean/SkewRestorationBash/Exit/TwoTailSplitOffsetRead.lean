/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitHeadRead

/-!
# The local read of an original window at an arbitrary offset

`tts_one_tail_local_read` and `tts_second_pole_window` read the window of an original read at a
pin `j * p`.  Nothing in either argument uses the pin form of the offset: the local read needs
the three square cuts before the width of the window, before its start `a`, and after it, and the
window head of a connected pole needs the actual cap of the same width.  This file restates both
for a window `D.Q.submatrix (strideWindow hh) (strideWindow hh)` at an offset `a`, so a window of
width `B` inside a width `w` grid, such as the trailing end block of a pin window, is read against
the cap of width `B`.

Sorry-free.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (CohField topQuotientOf)
open SkewAreaInduction (PhysicalCoframeField physicalCoframeLetters connectedBetaProfile)

section OffsetRead

variable {N a w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Low" => markedCapLowerField w
local notation "Kphys" => PhysicalCoframeField
local notation "Mat" K => Matrix Seat Seat K
local notation "aLow" => livePhysicalLowerLetters w
local notation "inc" => positiveRawEmbedding

theorem tts_offset_local_read (D : NoTailRead N) (h₀ : 0 + (w + 1) ≤ N + 1)
    (hh : a + (w + 1) ≤ N + 1) (hc : HasPhysicalSquareCutBefore D.diagram (w + 1))
    (hl : HasPhysicalSquareCutBefore D.diagram a)
    (hr : HasPhysicalSquareCutBefore D.diagram (a + (w + 1))) :
    let P := (cellProfile D.diagram).2
    ∃ (m n : ℕ) (L : BiasLocalRead w m n),
      (∀ x : Fin (w + 1),
        (strideWindow h₀ x ∈ Set.range (wholeProperRows P D.top) ↔ x ∈ Set.range L.cap.rows) ∧
        (strideWindow h₀ x ∈ Set.range (wholeProperCols P D.top) ↔ x ∈ Set.range L.cap.cols)) ∧
      (∀ x : Fin (w + 1),
        (strideWindow hh x ∈ Set.range (wholeProperRows P D.top) ↔ x ∈ Set.range L.head.rows) ∧
        (strideWindow hh x ∈ Set.range (wholeProperCols P D.top) ↔ x ∈ Set.range L.head.cols)) ∧
      D.Q.submatrix (strideWindow hh) (strideWindow hh) =
        L.normalizedHead ordinaryPhysicalBiasEval := by
  intro P
  let r := wholeProperRows P D.top
  let c := wholeProperCols P D.top
  have hR : StrictAnti r := by
    intro i k hi
    have hr := P.xi_strictAnti (show i.succ < k.succ from by
      have h := Fin.lt_def.mp hi
      exact Fin.lt_def.mpr (by simpa only [Fin.val_succ] using Nat.add_lt_add_right h 1))
    have hri := whole_proper_row_int P D.top i
    have hrk := whole_proper_row_int P D.top k
    change ((r i).val : ℤ) = P.xi i.succ at hri
    change ((r k).val : ℤ) = P.xi k.succ at hrk
    exact Fin.lt_def.mpr (by omega)
  have hC : StrictAnti c := by
    intro i k hi
    have hr := P.zeta_strictAnti (show i.castSucc < k.castSucc from Fin.lt_def.mpr
      (Fin.lt_def.mp hi))
    have hci := whole_proper_col_int P D.top i
    have hck := whole_proper_col_int P D.top k
    change ((c i).val : ℤ) = P.zeta i.castSucc at hci
    change ((c k).val : ℤ) = P.zeta k.castSucc at hck
    exact Fin.lt_def.mpr (by omega)
  have hfeas (i) : c i ≤ r i := by
    have h := P.zeta_le_xi_succ i
    have hr := whole_proper_row_int P D.top i
    have hcol := whole_proper_col_int P D.top i
    change ((r i).val : ℤ) = P.xi i.succ at hr
    change ((c i).val : ℤ) = P.zeta i.castSucc at hcol
    exact Fin.le_def.mpr (by omega)
  have hzero : HasSquareCutBefore (fun i => (r i).val) (fun i => (c i).val) 0 := by
    intro i
    simp
  have hR₀ : HasSquareCutBefore (fun i => (r i).val) (fun i => (c i).val) (w + 1) :=
    tts_profile_flag_cut P D.top hc
  have hLj := tts_profile_flag_cut P D.top hl
  have hRj : HasSquareCutBefore (fun i => (r i).val) (fun i => (c i).val)
      (a + (w + 1)) := tts_profile_flag_cut P D.top hr
  obtain ⟨m, A, hA⟩ := one_tail_matched_weak_window r c hR hC hfeas h₀ hzero
    (by simpa only [Nat.zero_add] using hR₀)
  obtain ⟨n, B, hB⟩ := one_tail_matched_weak_window r c hR hC hfeas hh hLj hRj
  have ha : ∀ i, A.cols i ≠ 0 := by
    intro i hi
    obtain ⟨k, hk⟩ := (hA 0).2.mpr ⟨i, hi⟩
    exact whole_proper_cols_ne_zero P D.top k (hk.trans (Fin.ext rfl))
  let L : BiasLocalRead w m n := ⟨A, B, ha⟩
  refine ⟨m, n, L, hA, hB, ?_⟩
  exact ordinary_driver_window_of_whole_flags r c (wholeProperInverse P)
    (whole_proper_cols_ne_zero P D.top) a
    (whole_proper_inverse_laws P D.top).1 (whole_proper_inverse_laws P D.top).2
    h₀ hh hR₀ hLj hRj L (fun x => (hA x).1) (fun x => (hA x).2)
    (fun x => (hB x).1) (fun x => (hB x).2)

theorem tts_offset_second_pole_window (D : NoTailRead N) (hw : 0 < w)
    (h₀ : 0 + (w + 1) ≤ N + 1) (hh : a + (w + 1) ≤ N + 1)
    (hc : HasPhysicalSquareCutBefore D.diagram (w + 1))
    (hl : HasPhysicalSquareCutBefore D.diagram a)
    (hr : HasPhysicalSquareCutBefore D.diagram (a + (w + 1)))
    (A : OneTailActualCap D.diagram w) (α : Low) :
    ∃ P : Mat Kphys, P.map inc = D.Q.submatrix (strideWindow hh) (strideWindow hh) ∧
      ∃ obs : SecondPoleHeadObservation α (liveCapGaugeResidue α A.lowerInverse A.no_zero)
        (D.Q.submatrix (strideWindow hh) (strideWindow hh)) P,
        obs.HasFlagRanges
          {x : Seat | strideWindow hh x ∈ Set.range
            (wholeProperRows (cellProfile D.diagram).2 D.top)}
          {x : Seat | strideWindow hh x ∈ Set.range
            (wholeProperCols (cellProfile D.diagram).2 D.top)} := by
  obtain ⟨m, n, L, hCap, hHead, hWhole⟩ := tts_offset_local_read D h₀ hh hc hl hr
  let g := liveCapPolynomialGauge aLow A.lowerInverse A.no_zero
  have hA := one_tail_original_cap_flag_ranges D A hc h₀
  have hrr : Set.range L.cap.rows = Set.range (capFlag A.rows) := by
    ext x
    exact ((hCap x).1.symm.trans (hA x).1).trans
      ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.property⟩
  have hcol : Set.range L.cap.cols = Set.range (capFlag A.cols) := by
    ext x
    exact ((hCap x).2.symm.trans (hA x).2).trans
      ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.property⟩
  have hQ : secondPoleHead L.head (noTailTopEval w) g =
      D.Q.submatrix (strideWindow hh) (strideWindow hh) :=
    (second_pole_original_head_read A L hrr hcol).trans hWhole.symm
  refine ⟨secondPoleHead L.head (markedCapRawEval w) g,
    (second_pole_head_maps L.head g).trans hQ, ?_⟩
  rw [← hQ]
  obtain ⟨obs, hObs⟩ :=
    second_pole_read_flags_with_ranges hw L.head α g (polynomial_cap_gauge_one A)
  refine ⟨obs, ?_⟩
  have hr' : Set.range L.head.rows = {x : Seat |
      strideWindow hh x ∈ Set.range (wholeProperRows (cellProfile D.diagram).2 D.top)} :=
    Set.ext (fun x => (hHead x).1.symm)
  have hc' : Set.range L.head.cols = {x : Seat |
      strideWindow hh x ∈ Set.range (wholeProperCols (cellProfile D.diagram).2 D.top)} :=
    Set.ext (fun x => (hHead x).2.symm)
  rw [hr', hc'] at hObs
  exact hObs

theorem tts_offset_head_read (D : NoTailRead N) (hw : 0 < w)
    (h₀ : 0 + (w + 1) ≤ N + 1) (hh : a + (w + 1) ≤ N + 1)
    (hc : HasPhysicalSquareCutBefore D.diagram (w + 1))
    (hl : HasPhysicalSquareCutBefore D.diagram a)
    (hr : HasPhysicalSquareCutBefore D.diagram (a + (w + 1)))
    (A : OneTailActualCap D.diagram w) (β : Low) :
    ∃ (P : Matrix Seat Seat PhysicalCoframeField) (V : Matrix Seat Seat Low),
      P.map inc = D.Q.submatrix (strideWindow hh) (strideWindow hh) ∧
      HasClearedLiveMatrix (markedCapRawEval w) β P V ∧
      ((V = 0 ∧ D.Q.submatrix (strideWindow hh) (strideWindow hh) 0 (Fin.last w) ≠
          -(noTailTopEval w (X - C β))⁻¹) ∨
        (V 0 (Fin.last w) = -1 ∧
          D.Q.submatrix (strideWindow hh) (strideWindow hh) 0 (Fin.last w) =
            -(noTailTopEval w (X - C β))⁻¹ ∧
          ∃ (r : ℕ) (E : BetaDiagram (r + 1)),
            (∀ x : Seat, (strideWindow hh x ∈ Set.range
                (wholeProperRows (cellProfile D.diagram).2 D.top) ↔
              (x.val : ℤ) ∈ Set.range E.row) ∧
              (strideWindow hh x ∈ Set.range
                (wholeProperCols (cellProfile D.diagram).2 D.top) ↔
              (x.val : ℤ) ∈ Set.range E.col)) ∧
            Nonempty (ConnectedMarkedPole (w := w) E
              (liveCapGaugeResidue β A.lowerInverse A.no_zero) β P) ∧
            (∀ (hn : SkewCoframeRigidity.IsNorm E) (hc : E.Connected),
              noTailPanelMonic (connectedBetaProfile E hn hc) = noTailTopEval w (X - C β)) ∧
            topQuotientOf physicalCoframeLetters E =
              physicalCoframeLetters w - algebraMap Low PhysicalCoframeField β)) := by
  obtain ⟨P, hP, obs, hfl⟩ :=
    tts_offset_second_pole_window D hw h₀ hh hc hl hr A β
  refine ⟨P, ?_⟩
  cases obs with
  | regular hReg hPhys =>
    exact ⟨0, hP, hPhys, Or.inl ⟨rfl, tts_regular_not_corner hw hReg⟩⟩
  | occupied r l hA hPhys hColOne hRowOne hCorner S =>
    refine ⟨_, hP, hPhys, Or.inr ⟨?_, hCorner, ?_⟩⟩
    · simp [tts_tensor_corner _ _ hColOne hRowOne]
    · obtain ⟨hrows, hcols⟩ := hfl
      obtain ⟨E, hR, hC, ⟨Pole⟩⟩ := ordinary_connected_atlas_of_occupied_window hw S
      refine ⟨S.size, E, fun x => ?_, ⟨Pole⟩, ?_, ?_⟩
      swap
      · intro hn hc
        exact tts_receipt_monic hw S hR hC hc hn
      swap
      · exact tts_receipt_top_quotient hw S hR hC Pole.connected Pole.normalized
      have hrow : x ∈ Set.range S.board.rows ↔ (x.val : ℤ) ∈ Set.range E.row := by
        constructor
        · rintro ⟨i, hi⟩
          refine ⟨i.rev, ?_⟩
          rw [hR, Fin.rev_rev, hi]
        · rintro ⟨i, hi⟩
          exact ⟨i.rev, Fin.ext (by exact_mod_cast (hR i).symm.trans hi)⟩
      have hcol : x ∈ Set.range S.board.cols ↔ (x.val : ℤ) ∈ Set.range E.col := by
        constructor
        · rintro ⟨i, hi⟩
          refine ⟨i.rev, ?_⟩
          rw [hC, Fin.rev_rev, hi]
        · rintro ⟨i, hi⟩
          exact ⟨i.rev, Fin.ext (by exact_mod_cast (hC i).symm.trans hi)⟩
      refine ⟨?_, ?_⟩
      · rw [← hrow]
        exact (Set.ext_iff.mp hrows x).symm
      · rw [← hcol]
        exact (Set.ext_iff.mp hcols x).symm

end OffsetRead

end SkewRestorationBash
