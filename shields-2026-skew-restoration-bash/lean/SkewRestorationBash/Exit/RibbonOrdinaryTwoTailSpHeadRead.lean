/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpZPole
import SkewRestorationBash.OrdinaryConnectedWindowAtlas
import SkewRestorationBash.OrdinaryConnectedHeadResidues
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpHeadRoot

/-!
# The connected read of an occupied head at a root

At a root, an actual window of an original read is regular there, or occupied there with the pole of
the root as corner.  An occupied window has a connected board \(E\) whose rows and columns are the
closed words of the window, and a connected pole of \(E\) in the gauge of the actual cap of the read.
The gauge depends on the cap and the root alone, so two windows of one read share it.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (CohField)
open SkewAreaInduction (physicalCoframeLetters connectedBetaProfile)
open SkewCoframeRigidity.Coframe (topQuotientOf)

section HeadRead

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Low" => markedCapLowerField w
local notation "inc" => positiveRawEmbedding

/-- The constant coefficient of the cap gauge of a root is one. -/
theorem tts_cap_gauge_one {D : Diagram} (A : OneTailActualCap D w) (α : Low) :
    PowerSeries.constantCoeff (liveCapGaugeResidue α A.lowerInverse A.no_zero : PowerSeries Low) =
      1 := by
  have h := live_cap_residue_coeff α A.lowerInverse A.no_zero (0 : Seat)
  rw [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  apply (algebraMap Low PhysicalCoframeField).injective
  rw [map_one, h]
  let P := embeddedNegativeInverse (capFlag A.rows) (capFlag A.cols)
    (A.lowerInverse.map (algebraMap Low PhysicalCoframeField))
  have hP (j : Seat) : P 0 j = 0 :=
    embedded_entry_zero _ _ _ _ _ (Or.inl (fun ⟨i, hi⟩ => A.no_zero (hi ▸ i.property)))
  unfold liveCapCreationAtPole
  change creationColumn P _ (Pi.single 0 1) 0 = _
  simp only [creationColumn, Pi.add_apply, Pi.single_eq_same, Matrix.mulVec, dotProduct,
    hP, zero_mul, Finset.sum_const_zero, add_zero]

/-- **The connected read of a head at a root.**  The window of the read at the pin `j` is regular at
the root `β` or occupied there.  In the occupied case its corner is the pole of `β`, and it has a
connected board `E` of width `w` with the closed rows and columns of the window and a connected pole
in the gauge of the actual cap. -/
theorem tts_head_read {N M p : ℕ} (D : NoTailRead N) (hN : N + 1 = M * p + w) (hw : 0 < w)
    (hp : w < p) (cuts : OrdinaryRibbonGridCuts D.diagram M p w) {j : ℕ} (hj : 0 < j)
    (hjM : j < M) (A : OneTailActualCap D.diagram w) (β : Low)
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
              (liveCapGaugeResidue β A.lowerInverse A.no_zero) β P))) := by
  obtain ⟨P, hP, obs, hfl⟩ :=
    ordinary_second_pole_actual_window_with_incidence D hN hw hp cuts hj hjM A β hJ
  refine ⟨P, ?_⟩
  cases obs with
  | regular hReg hPhys =>
    exact ⟨0, hP, hPhys, Or.inl ⟨rfl, tts_regular_not_corner hw hReg⟩⟩
  | occupied r l hA hPhys hColOne hRowOne hCorner S =>
    refine ⟨_, hP, hPhys, Or.inr ⟨?_, hCorner, ?_⟩⟩
    · simp [tts_tensor_corner _ _ hColOne hRowOne]
    · obtain ⟨hrows, hcols⟩ := hfl
      obtain ⟨E, hR, hC, ⟨Pole⟩⟩ := ordinary_connected_atlas_of_occupied_window hw S
      refine ⟨S.size, E, fun x => ?_, ⟨Pole⟩⟩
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

/-- **The connected read of a head at a root, with the monic of its board.**  The window of the read at the pin `j` is regular at
the root `β` or occupied there.  In the occupied case its corner is the pole of `β`, and it has a
connected board `E` of width `w` with the closed rows and columns of the window and a connected pole
in the gauge of the actual cap. -/
theorem tts_head_read_root {N M p : ℕ} (D : NoTailRead N) (hN : N + 1 = M * p + w) (hw : 0 < w)
    (hp : w < p) (cuts : OrdinaryRibbonGridCuts D.diagram M p w) {j : ℕ} (hj : 0 < j)
    (hjM : j < M) (A : OneTailActualCap D.diagram w) (β : Low)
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
    ordinary_second_pole_actual_window_with_incidence D hN hw hp cuts hj hjM A β hJ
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
