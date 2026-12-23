/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitWindow
import SkewRestorationBash.OrdinaryBalancedSecondPole
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpHeadRead

/-!
# The connected read of a window head at a width below the span of its grid

`tts_head_read_root` states the regular-or-occupied classification of an original window head at
a root, for a window of the width of the whole grid (`N + 1 = M * p + w`).  The classification
reads the window as a local square board with its two cuts and uses the grid equality only for the
bound `j * p + (w + 1) ≤ N + 1`.  `tts_split_head_read` is the same classification under
`M * p ≤ N + 1`, so a window of width `B` below the width of the grid is read at the root of a
prime of span `B`.

Sorry-free.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (CohField)
open SkewAreaInduction (PhysicalCoframeField physicalCoframeLetters connectedBetaProfile)
open SkewCoframeRigidity.Coframe (topQuotientOf)

section HeadRead

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Low" => markedCapLowerField w
local notation "PS" => PowerSeries Low
local notation "Kphys" => PhysicalCoframeField
local notation "Mat" K => Matrix Seat Seat K
local notation "aLow" => livePhysicalLowerLetters w
local notation "incl" => (algebraMap Low Kphys)
local notation "inc" => positiveRawEmbedding

theorem tts_second_pole_window {N M p : ℕ} (D : NoTailRead N)
    (hN : M * p ≤ N + 1) (hw : 0 < w) (hp : w < p)
    {j : ℕ} (hj : 0 < j) (hjM : j < M) (cuts : TtsPinCuts D.diagram p w j)
    (A : OneTailActualCap D.diagram w) (α : Low) (hJ : j * p + (w + 1) ≤ N + 1) :
    ∃ P : Mat Kphys, P.map inc = oneTailBand D p w j ∧
      ∃ obs : SecondPoleHeadObservation α (liveCapGaugeResidue α A.lowerInverse A.no_zero)
        (oneTailBand D p w j) P,
        obs.HasFlagRanges
          {x : Seat | strideWindow hJ x ∈ Set.range
            (wholeProperRows (cellProfile D.diagram).2 D.top)}
          {x : Seat | strideWindow hJ x ∈ Set.range
            (wholeProperCols (cellProfile D.diagram).2 D.top)} := by
  obtain ⟨m, n, L, hCap, hHead, hWhole⟩ :=
    tts_one_tail_local_read D hN hp hj hjM cuts
  let g := liveCapPolynomialGauge aLow A.lowerInverse A.no_zero
  have h0 : 0 + (w + 1) ≤ N + 1 := by
    have hMp : 1 * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
    rw [one_mul] at hMp
    omega
  have hc : HasPhysicalSquareCutBefore D.diagram (w + 1) := by
    exact cuts.1
  have hA := one_tail_original_cap_flag_ranges D A hc h0
  have hr : Set.range L.cap.rows = Set.range (capFlag A.rows) := by
    ext x
    exact ((hCap x).1.symm.trans (hA x).1).trans
      ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.property⟩
  have hcol : Set.range L.cap.cols = Set.range (capFlag A.cols) := by
    ext x
    exact ((hCap x).2.symm.trans (hA x).2).trans
      ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.property⟩
  have hQ : secondPoleHead L.head (noTailTopEval w) g = oneTailBand D p w j :=
    (second_pole_original_head_read A L hr hcol).trans hWhole.symm
  refine ⟨secondPoleHead L.head (markedCapRawEval w) g,
    (second_pole_head_maps L.head g).trans hQ, ?_⟩
  rw [← hQ]
  obtain ⟨obs, hObs⟩ :=
    second_pole_read_flags_with_ranges hw L.head α g (polynomial_cap_gauge_one A)
  refine ⟨obs, ?_⟩
  have hr' : Set.range L.head.rows = {x : Seat |
      strideWindow hJ x ∈ Set.range (wholeProperRows (cellProfile D.diagram).2 D.top)} :=
    Set.ext (fun x => (hHead x).1.symm)
  have hc' : Set.range L.head.cols = {x : Seat |
      strideWindow hJ x ∈ Set.range (wholeProperCols (cellProfile D.diagram).2 D.top)} :=
    Set.ext (fun x => (hHead x).2.symm)
  rw [hr', hc'] at hObs
  exact hObs

theorem tts_split_head_read {N M p : ℕ} (D : NoTailRead N) (hN : M * p ≤ N + 1) (hw : 0 < w)
    (hp : w < p) {j : ℕ} (hj : 0 < j)
    (hjM : j < M) (cuts : TtsPinCuts D.diagram p w j) (A : OneTailActualCap D.diagram w) (β : Low)
    (hJ : j * p + (w + 1) ≤ N + 1) :
    ∃ (P : Matrix Seat Seat PhysicalCoframeField) (V : Matrix Seat Seat Low),
      P.map inc = oneTailBand D p w j ∧
      HasClearedLiveMatrix (markedCapRawEval w) β P V ∧
      ((V = 0 ∧ oneTailBand D p w j 0 (Fin.last w) ≠ -(noTailTopEval w (X - C β))⁻¹) ∨
        (V 0 (Fin.last w) = -1 ∧
          oneTailBand D p w j 0 (Fin.last w) = -(noTailTopEval w (X - C β))⁻¹ ∧
          ∃ (r : ℕ) (E : BetaDiagram (r + 1)),
            (∀ x : Seat, (strideWindow hJ x ∈ Set.range
                (wholeProperRows (cellProfile D.diagram).2 D.top) ↔
              (x.val : ℤ) ∈ Set.range E.row) ∧
              (strideWindow hJ x ∈ Set.range
                (wholeProperCols (cellProfile D.diagram).2 D.top) ↔
              (x.val : ℤ) ∈ Set.range E.col)) ∧
            Nonempty (ConnectedMarkedPole (w := w) E
              (liveCapGaugeResidue β A.lowerInverse A.no_zero) β P) ∧
            (∀ (hn : SkewCoframeRigidity.IsNorm E) (hc : E.Connected),
              noTailPanelMonic (connectedBetaProfile E hn hc) = noTailTopEval w (X - C β)) ∧
            topQuotientOf physicalCoframeLetters E =
              physicalCoframeLetters w - algebraMap Low PhysicalCoframeField β)) := by
  obtain ⟨P, hP, obs, hfl⟩ :=
    tts_second_pole_window D hN hw hp hj hjM cuts A β hJ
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

end HeadRead

end SkewRestorationBash
