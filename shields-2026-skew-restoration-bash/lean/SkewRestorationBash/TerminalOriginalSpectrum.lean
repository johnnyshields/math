/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.TerminalNativeFirstWindows
import SkewRestorationBash.TerminalNativeFrames

/-!
# The original selected terminal spectrum

The actual terminal anchor supplies its monic affine equation in both
physical readings. The two equations have the same connected prime and
same top cofactor, hence one common selected row (`a20local:anchor-end`).
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewCornerDescent.Matrix MvPolynomial
open scoped Matrix

noncomputable section

private abbrev SpectrumK (q w : ℕ) (hq : 0 < q) :=
  TerminalCoefficientField (terminalRawWindow q w hq)

private abbrev spectrumBeta (D : Diagram) := profileBetaDiagram (cellProfile D).2

/-- The actual monic terminal affine equation, before any residue is taken. -/
def terminalCellAnchorAffine (D : Diagram) (q w : ℕ) (hq : 0 < q)
    (hl : HasPhysicalSquareCutBefore D q) (hu : HasPhysicalSquareCutBefore D (q + w + 1)) :
    MvPolynomial (Fin (w + 1)) (SpectrumK q w hq) :=
  let H := terminalWindowRawMatrix q w hq
  let P := terminalCellInverse D q w hq hl hu
  let G := terminalCellToeplitz D q w hq
  let b := terminalIncomingBase q w (terminalRawBase q w hq)
    (terminalActualPreceding (spectrumBeta D) q w hq)
  terminalAffineForm G b (terminalResidual H P (Fin.last w))

/-- The affine equation is the genuine anchor prime divided by its same
actual signed top cofactor, without an assumption on the selected form. -/
theorem terminal_cell_anchor_affine_normal {Y : CornerGluing.Diagram}
    {hY : CornerGluing.IsConnectedSkew Y} (c : SelectedCoordinate Y hY)
    {q w : ℕ} (hq : 0 < q) (hwq : w < q) (ht : (c.top : ℕ) = q + w)
    (hl : HasPhysicalSquareCutBefore Y q) (hu : HasPhysicalSquareCutBefore Y (q + w + 1)) :
    originalMap (CornerGluing.cellSchur Y hY.1) = originalMap c.coefficient *
      terminalOriginalEval (terminalRawWindow q w hq)
        (terminalCellAnchorAffine Y q w hq hl hu) := by
  let B := spectrumBeta Y
  let γ := terminalActualPreceding B q w hq
  let G := terminalCellToeplitz Y q w hq
  let H := terminalWindowRawMatrix q w hq
  let P := terminalCellInverse Y q w hq hl hu
  let b := terminalIncomingBase q w (terminalRawBase q w hq) γ
  let r := terminalResidual H P (Fin.last w)
  let A := terminalCellCoframe Y q w hq hl hu
  have hYg : SkewGluing.IsConnectedSkew Y := hY
  have hs := c.span_eq
  change (c.top : ℕ) = SkewGluing.span Y at hs
  have hSpan : SkewCoframeRigidity.Coframe.span B = q + w := by
    rw [profileBetaDiagram_span, ← ht, hs]
    obtain ⟨v, hv⟩ := hYg.exists_translate_cells
    exact ((congrArg span hv).trans (span_translate v)).symm
  have hform : Shields.convCoeff (selectedTerminalRaws q w (terminalRawBase q w hq)) A.coeff
        (q + w) = C (r ⬝ᵥ b) + terminalLinearForm (r ᵥ* G) :=
    (terminal_actual_anchor_affine_form B q w hq hl hu
      (profileBetaDiagram_connected (cellProfile Y).2) hwq hSpan).1
  obtain ⟨n, P₀, v, hv⟩ := hY.exists_profile_cells
  have hco : cellPhysicalCoframe Y = cellPhysicalCoframe P₀.cells := by
    rw [hv]
    exact cellPhysicalCoframe_translate P₀.isConnectedSkew_cells v
  have hRead (j : ℕ) (hj : j ≤ q + w) : terminalOriginalEval (terminalRawWindow q w hq)
      (A.coeff j) = (cellPhysicalCoframe P₀.cells).coeff j := by
    rw [← hco]
    exact terminal_cell_coframe_coeff_eval Y q w hq hl hu hwq hj
  rw [show terminalCellAnchorAffine Y q w hq hl hu = C (r ⬝ᵥ b) + terminalLinearForm (r ᵥ* G)
    from terminal_affine_form_normal_form G b r]
  exact terminal_anchor_normal_form_of_coframe c P₀ v hv q w hq ht (r ⬝ᵥ b) (r ᵥ* G)
    A.coeff hRead hform

private theorem terminal_original_prime_rotate {Y : CornerGluing.Diagram}
    (hY : CornerGluing.IsConnectedSkew Y) (hY' : CornerGluing.IsConnectedSkew (rotate Y)) :
    CornerGluing.cellSchur (rotate Y) hY'.1 = CornerGluing.cellSchur Y hY.1 := by
  calc
    _ = GluingCore.cellSchur (GluingCore.rotate Y) :=
      CornerGluing.cellSchur_eq_gluing (rotate Y) hY'.1
    _ = GluingCore.cellSchur Y := GluingCore.cellSchur_rotate Y
    _ = _ := (CornerGluing.cellSchur_eq_gluing Y hY.1).symm

/-- Actual forward and turned anchors have the same selected row. The
comparison does not assert equality of their preceding coframes. -/
theorem terminal_cell_anchor_common_selected_row {Y : CornerGluing.Diagram}
    {hY : CornerGluing.IsConnectedSkew Y} (c : SelectedCoordinate Y hY)
    {q w : ℕ} (hq : 0 < q) (hwq : w < q) (ht : (c.top : ℕ) = q + w)
    (hl : HasPhysicalSquareCutBefore Y q) (hu : HasPhysicalSquareCutBefore Y (q + w + 1))
    (hl' : HasPhysicalSquareCutBefore (rotate Y) q)
    (hu' : HasPhysicalSquareCutBefore (rotate Y) (q + w + 1)) :
    let H := terminalWindowRawMatrix q w hq
    let P := terminalCellInverse Y q w hq hl hu
    let P' := terminalCellInverse (rotate Y) q w hq hl' hu'
    terminalResidual H P' (Fin.last w) ᵥ* terminalCellToeplitz (rotate Y) q w hq =
      terminalResidual H P (Fin.last w) ᵥ* terminalCellToeplitz Y q w hq := by
  intro H P P'
  have hY' : CornerGluing.IsConnectedSkew (rotate Y) := CornerGluing.isConnectedSkew_rotate hY
  obtain ⟨c'⟩ := exists_selectedCoordinate hY'
  have hSpan : (c'.top : ℕ) = (c.top : ℕ) := by
    rw [c'.span_eq, c.span_eq]
    exact CornerGluing.span_rotate
  have htop : c'.top = c.top := PNat.coe_injective hSpan
  let G := terminalCellToeplitz Y q w hq
  let U := terminalCellToeplitz (rotate Y) q w hq
  let r := terminalResidual H P (Fin.last w)
  let r' := terminalResidual H P' (Fin.last w)
  let γ := terminalActualPreceding (spectrumBeta Y) q w hq
  let η := terminalActualPreceding (spectrumBeta (rotate Y)) q w hq
  let b := terminalIncomingBase q w (terminalRawBase q w hq) γ
  let e := terminalIncomingBase q w (terminalRawBase q w hq) η
  let p := terminalCellAnchorAffine Y q w hq hl hu
  let p' := terminalCellAnchorAffine (rotate Y) q w hq hl' hu'
  have hPrime := terminal_original_prime_rotate hY hY'
  have hp : originalMap (CornerGluing.cellSchur Y hY.1) =
      originalMap c.coefficient * terminalOriginalEval (terminalRawWindow q w hq) p :=
    terminal_cell_anchor_affine_normal c hq hwq ht hl hu
  have hp' : originalMap (CornerGluing.cellSchur (rotate Y) hY'.1) =
      originalMap c'.coefficient * terminalOriginalEval (terminalRawWindow q w hq) p' :=
    terminal_cell_anchor_affine_normal c' hq hwq (hSpan.trans ht) hl' hu'
  have he := terminal_same_prime_selected_affine c' c hq htop hPrime p' p hp' hp
  change terminalAffineForm U e r' = terminalAffineForm G b r at he
  exact terminal_residual_rows_of_same_affine_whole U G e b r' r he

private theorem terminal_original_coframes_of_translation {D E : CornerGluing.Diagram}
    (hE : CornerGluing.IsConnectedSkew E) (v : ℤ × ℤ)
    (h : D = CornerGluing.translate v E) :
    cellPhysicalCoframe D = cellPhysicalCoframe E ∧
      cellPhysicalCoframe (rotate D) = cellPhysicalCoframe (rotate E) := by
  rw [h]
  change cellPhysicalCoframe (translate v E) = cellPhysicalCoframe E ∧
    cellPhysicalCoframe (rotate (translate v E)) = cellPhysicalCoframe (rotate E)
  rw [rotate_translate_eq]
  exact ⟨cellPhysicalCoframe_translate hE v,
    cellPhysicalCoframe_translate (isConnectedSkew_rotate hE) (-v)⟩

/-- The four original lifts with their exact physical coefficient readings
and one common ordered or crossed cap match. -/
def TerminalOriginalLiftPacket {Y : CornerGluing.Diagram}
    {hY : CornerGluing.IsConnectedSkew Y} (c : SelectedCoordinate Y hY)
    (F H A B : Diagram) : Prop :=
  let f := algebraMap CornerGluing.Lambda c.RegularRing (CornerGluing.cellSchur Y hY.1)
  ∃ ML MU SL SU : Polynomial c.RegularRing,
    (∀ k ≤ (c.top : ℕ),
      (ML.map c.regularEmbedding).coeff k = (terminalPhysicalLowerProduct H B).coeff k ∧
      (MU.map c.regularEmbedding).coeff k = (terminalPhysicalUpperProduct H B).coeff k ∧
      (SL.map c.regularEmbedding).coeff k = (terminalPhysicalLowerProduct F A).coeff k ∧
      (SU.map c.regularEmbedding).coeff k = (terminalPhysicalUpperProduct F A).coeff k) ∧
    ((∀ k ≤ (c.top : ℕ), f ∣ ML.coeff k - SL.coeff k) ∧
      (∀ k ≤ (c.top : ℕ), f ∣ MU.coeff k - SU.coeff k) ∨
     (∀ k ≤ (c.top : ℕ), f ∣ ML.coeff k - SU.coeff k) ∧
      (∀ k ≤ (c.top : ℕ), f ∣ MU.coeff k - SL.coeff k))

private theorem terminal_original_lift_coframe_transfer {Y : CornerGluing.Diagram}
    {hY : CornerGluing.IsConnectedSkew Y} (c : SelectedCoordinate Y hY)
    {F H A B F' H' A' B' : Diagram}
    (hF : cellPhysicalCoframe F = cellPhysicalCoframe F' ∧
      cellPhysicalCoframe (rotate F) = cellPhysicalCoframe (rotate F'))
    (hH : cellPhysicalCoframe H = cellPhysicalCoframe H' ∧
      cellPhysicalCoframe (rotate H) = cellPhysicalCoframe (rotate H'))
    (hA : cellPhysicalCoframe A = cellPhysicalCoframe A' ∧
      cellPhysicalCoframe (rotate A) = cellPhysicalCoframe (rotate A'))
    (hB : cellPhysicalCoframe B = cellPhysicalCoframe B' ∧
      cellPhysicalCoframe (rotate B) = cellPhysicalCoframe (rotate B'))
    (hPacket : TerminalOriginalLiftPacket c F' H' A' B') :
    TerminalOriginalLiftPacket c F H A B := by
  unfold TerminalOriginalLiftPacket at hPacket ⊢
  obtain ⟨ML, MU, SL, SU, hRead, hMatch⟩ := hPacket
  refine ⟨ML, MU, SL, SU, ?_, hMatch⟩
  intro k hk
  simpa only [terminalPhysicalLowerProduct, terminalPhysicalUpperProduct, hF.1, hF.2,
    hH.1, hH.2, hA.1, hA.2, hB.1, hB.2] using hRead k hk

set_option maxHeartbeats 600000 in
-- The four coefficient lifts are checked against dependent selected block profiles.
private theorem terminal_normalized_original_packet {Y : CornerGluing.Diagram}
    {hY : CornerGluing.IsConnectedSkew Y} (c : SelectedCoordinate Y hY)
    {n m : ℕ} (P : CornerGluing.Profile n) (Q : CornerGluing.Profile m)
    (b : SelectedCoordinate.OriginalSelectedBlocks (hD := hY) P)
    (d : SelectedCoordinate.OriginalSelectedBlocks (hD := hY) Q)
    (hP : SelectedCoordinate.originalSelectedCount (hD := hY) P = 1)
    (hQ : SelectedCoordinate.originalSelectedCount (hD := hY) Q = 1)
    (hPmax : ∀ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior P.cells),
      CornerGluing.span A ≤ (c.top : ℕ))
    (hQmax : ∀ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior Q.cells),
      CornerGluing.span A ≤ (c.top : ℕ))
    (he : Q.schur = P.schur)
    (hQl : (c.top : ℤ) < Q.zeta (interiorBlockLast Q d.val.val).castSucc)
    (hQu : (c.top : ℤ) < Q.xi 0 - Q.xi d.val.val.succ)
    (hPl : (c.top : ℤ) < P.zeta (interiorBlockLast P b.val.val).castSucc)
    (hPu : (c.top : ℤ) < P.xi 0 - P.xi b.val.val.succ) :
    let TP := interiorBlockProfile P b.val.val
      (SelectedCoordinate.originalBlockSelected_nonempty P b.val b.property)
    let TQ := interiorBlockProfile Q d.val.val
      (SelectedCoordinate.originalBlockSelected_nonempty Q d.val d.property)
    TerminalOriginalLiftPacket c P.cells Q.cells TP.cells TQ.cells := by
  dsimp only
  unfold TerminalOriginalLiftPacket terminalPhysicalLowerProduct terminalPhysicalUpperProduct
  exact original_terminal_cap_congruence (n := m) (m := n) c Q P d b hQ hP hQmax hPmax
    he hQl hQu hPl hPu

/-- The original whole equality supplies all four local-ring cap lifts,
as coefficients of the unchanged original source, mate, and their actual
selected anchors. Normalized profiles are used only to construct the
lifts; no native cap is substituted in the original packet. -/
theorem terminal_original_actual_cap_packet {Y : CornerGluing.Diagram}
    {hY : CornerGluing.IsConnectedSkew Y} (c : SelectedCoordinate Y hY)
    {F H A : CornerGluing.Diagram} (hF : CornerGluing.IsConnectedSkew F)
    (hH : CornerGluing.IsConnectedSkew H)
    (hWhole : CornerGluing.cellSchur F hF.1 = CornerGluing.cellSchur H hH.1)
    (hA : A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior F))
    (hB : Y ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior H))
    (hAf : CornerGluing.cellSchur Y hY.1 =
      CornerGluing.cellSchur A (CornerGluing.isSkew_component hF.1.interior hA))
    (hlowF : ∀ T ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior F),
      T ≠ A → CornerGluing.span T < (c.top : ℕ))
    (hlowH : ∀ T ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior H),
      T ≠ Y → CornerGluing.span T < (c.top : ℕ))
    (hlF : (c.top : ℤ) < CornerGluing.minContent A - CornerGluing.minContent F)
    (huF : (c.top : ℤ) < (CornerGluing.span F : ℤ) -
      (CornerGluing.minContent A - CornerGluing.minContent F) - (c.top : ℤ))
    (hlH : (c.top : ℤ) < CornerGluing.minContent Y - CornerGluing.minContent H)
    (huH : (c.top : ℤ) < (CornerGluing.span H : ℤ) -
      (CornerGluing.minContent Y - CornerGluing.minContent H) - (c.top : ℤ)) :
    TerminalOriginalLiftPacket c F H A Y := by
  obtain ⟨n, P, b, u, uA, hFP, hAP, hP, hPmax, hlP, huP⟩ :=
    normalized_single_anchor_frame hF c hA hAf hlowF
  obtain ⟨m, Q, d, v, vY, hHQ, hYQ, hQ, hQmax, hlQ, huQ⟩ :=
    normalized_single_anchor_frame hH c hB rfl hlowH
  have he : Q.schur = P.schur := (CornerGluing.cellSchur_eq_profile hH Q v hHQ).symm.trans
    (hWhole.symm.trans (CornerGluing.cellSchur_eq_profile hF P u hFP))
  have hQl : (c.top : ℤ) < Q.zeta (interiorBlockLast Q d.val.val).castSucc := by
    rwa [hlQ]
  have hQu : (c.top : ℤ) < Q.xi 0 - Q.xi d.val.val.succ := by rwa [huQ]
  have hPl : (c.top : ℤ) < P.zeta (interiorBlockLast P b.val.val).castSucc := by
    rwa [hlP]
  have hPu : (c.top : ℤ) < P.xi 0 - P.xi b.val.val.succ := by rwa [huP]
  let TP := interiorBlockProfile P b.val.val
    (SelectedCoordinate.originalBlockSelected_nonempty P b.val b.property)
  let TQ := interiorBlockProfile Q d.val.val
    (SelectedCoordinate.originalBlockSelected_nonempty Q d.val d.property)
  have hPco : cellPhysicalCoframe F = cellPhysicalCoframe P.cells ∧
      cellPhysicalCoframe (SkewGluing.rotate F) = cellPhysicalCoframe (SkewGluing.rotate P.cells) :=
    terminal_original_coframes_of_translation P.isConnectedSkew_cells u hFP
  have hQco : cellPhysicalCoframe H = cellPhysicalCoframe Q.cells ∧
      cellPhysicalCoframe (SkewGluing.rotate H) = cellPhysicalCoframe (SkewGluing.rotate Q.cells) :=
    terminal_original_coframes_of_translation Q.isConnectedSkew_cells v hHQ
  have hAco : cellPhysicalCoframe A = cellPhysicalCoframe TP.cells ∧
      cellPhysicalCoframe (SkewGluing.rotate A) =
        cellPhysicalCoframe (SkewGluing.rotate TP.cells) :=
    terminal_original_coframes_of_translation TP.isConnectedSkew_cells uA hAP
  have hYco : cellPhysicalCoframe Y = cellPhysicalCoframe TQ.cells ∧
      cellPhysicalCoframe (SkewGluing.rotate Y) =
        cellPhysicalCoframe (SkewGluing.rotate TQ.cells) :=
    terminal_original_coframes_of_translation TQ.isConnectedSkew_cells vY hYQ
  have hPacket : TerminalOriginalLiftPacket c P.cells Q.cells TP.cells TQ.cells :=
    terminal_normalized_original_packet c P Q b d hP hQ hPmax hQmax he hQl hQu hPl hPu
  exact terminal_original_lift_coframe_transfer c hPco hQco hAco hYco hPacket


end

end SkewRestorationBash
