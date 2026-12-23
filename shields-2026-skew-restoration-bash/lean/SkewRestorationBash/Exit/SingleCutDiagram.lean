/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED from skew-restoration-bash/lean/SkewRestorationBash/SingleAnchorShortWindow.lean
import SkewRestorationBash.SingleAnchorPartialModule
import SkewRestorationBash.Exit.SingleCutTransfer

/-!
# The cut transfer on actual diagrams

The ratio-form lower cut transfer is read on a source and its specified mate through their
normalized physical frames.  The two actual anchors carry the same whole as the selected anchor,
the two lower cuts agree, and the mate's other margin is strictly longer.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

private theorem short_window_cap_tops {Y : CornerGluing.Diagram}
    {hY : CornerGluing.IsConnectedSkew Y} (c : SelectedCoordinate Y hY)
    {n : ℕ} (P : CornerGluing.Profile n) (b : OriginalSelectedBlocks (hD := hY) P)
    (hP : originalSelectedCount (hD := hY) P = 1) :
    originalHessenbergDistance (hD := hY) P 0 0 =
      P.xi 0 - P.xi b.val.val.succ + (c.top : ℤ) ∧
    originalHessenbergDistance (hD := hY) P (Fin.last _) (Fin.last _) =
      P.zeta (interiorBlockLast P b.val.val).castSucc + (c.top : ℤ) := by
  have hidx (i : Fin (originalSelectedCount (hD := hY) P)) :
      originalSelectedEnumeration (hD := hY) P i = b := by
    obtain ⟨j, hj⟩ := (originalSelectedEnumeration (hD := hY) P).surjective b
    have he : j = i := by
      apply Fin.ext
      have hi := i.isLt
      have hj' := j.isLt
      omega
    exact he ▸ hj
  constructor
  · rw [originalHessenbergDistance_first P (by omega), hidx]
    unfold originalFirstCapDistance
    have h := c.originalSelected_endpoint_distance P b
    omega
  · rw [originalHessenbergDistance_last P (by omega), hidx]
    unfold originalLastCapDistance
    rw [P.zeta_last]
    have h := c.originalSelected_endpoint_distance P b
    omega

set_option maxHeartbeats 550000 in
-- Cap tops and residues have dependent index types in the two normalized originals.
private theorem ordered_lower_residue_of_true_shorter {Y : CornerGluing.Diagram}
    {hY : CornerGluing.IsConnectedSkew Y} (c : SelectedCoordinate Y hY)
    {n m : ℕ} (P : CornerGluing.Profile n) (Q : CornerGluing.Profile m)
    (b : OriginalSelectedBlocks (hD := hY) P) (d : OriginalSelectedBlocks (hD := hY) Q)
    (hP : originalSelectedCount (hD := hY) P = 1)
    (hQ : originalSelectedCount (hD := hY) Q = 1)
    (hPmax : ∀ C ∈ edgeComponents (CornerGluing.diagramInterior P.cells), span C ≤ (c.top : ℕ))
    (hQmax : ∀ C ∈ edgeComponents (CornerGluing.diagramInterior Q.cells), span C ≤ (c.top : ℕ))
    (hwhole : P.schur = Q.schur) {p : ℕ}
    (hloP : P.zeta (interiorBlockLast P b.val.val).castSucc = (p : ℤ))
    (hhiQ : (p : ℤ) < Q.xi 0 - Q.xi d.val.val.succ) :
    c.regularResidue (c.originalLocalResponse P (some b) none) =
      c.regularResidue (c.originalLocalResponse Q (some d) none) := by
  rcases one_anchor_cap_residue_pair c P Q hP hQ hPmax hQmax hwhole with h | h
  · rw [← one_anchor_lower_cap_response c P b hP, ← one_anchor_lower_cap_response c Q d hQ]
    exact congrArg Prod.snd h.2
  · exfalso
    have h' := congrArg Prod.fst h.2
    change originalHessenbergDistance (hD := hY) P (Fin.last _) (Fin.last _) =
      originalHessenbergDistance (hD := hY) Q 0 0 at h'
    rw [(short_window_cap_tops c P b hP).2, (short_window_cap_tops c Q d hQ).1, hloP] at h'
    omega

private theorem short_frame_coframe_eq_of_translate {D E : Diagram}
    (hE : IsConnectedSkew E) {v : ℤ × ℤ} (h : D = CornerGluing.translate v E) :
    cellPhysicalCoframe D = cellPhysicalCoframe E :=
  (congrArg cellPhysicalCoframe h).trans (cellPhysicalCoframe_translate hE v)


private structure ShortOriginalFrame {Y : Diagram} {hY : CornerGluing.IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {F : Diagram} (hF : IsConnectedSkew F) (A : Diagram) where
  rank : ℕ
  profile : CornerGluing.Profile rank
  block : OriginalSelectedBlocks (hD := hY) profile
  count : originalSelectedCount (hD := hY) profile = 1
  bounded : ∀ C ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior profile.cells),
    CornerGluing.span C ≤ (c.top : ℕ)
  whole : CornerGluing.cellSchur F hF.1 = profile.schur
  lower : profile.zeta (interiorBlockLast profile block.val.val).castSucc =
    minContent A - minContent F
  upper : profile.xi 0 - profile.xi block.val.val.succ =
    (span F : ℤ) - (minContent A - minContent F) - (c.top : ℤ)
  wholeCoframe : cellPhysicalCoframe F = cellPhysicalCoframe profile.cells
  anchorCoframe : cellPhysicalCoframe A =
    cellPhysicalCoframe (interiorBlockProfile profile block.val.val
      (originalBlockSelected_nonempty profile block.val block.property)).cells

set_option maxHeartbeats 550000 in
-- Project only the needed coframes and cap geometry from the physical profile.
private theorem short_original_frame {F Y A : Diagram} (hF : IsConnectedSkew F)
    {hY : CornerGluing.IsConnectedSkew Y} (c : SelectedCoordinate Y hY)
    (hA : A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior F))
    (hAf : CornerGluing.cellSchur Y hY.1 = CornerGluing.cellSchur A
      (CornerGluing.isSkew_component (CornerGluing.IsSkew.interior hF.1) hA))
    (hlo : ∀ C ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior F),
      C ≠ A → CornerGluing.span C < (c.top : ℕ)) : Nonempty (ShortOriginalFrame c hF A) := by
  obtain ⟨n, P, b, v, w, hFv, hAw, hc, hb, hl, hu⟩ :=
    @normalized_single_anchor_frame F Y A hF hY c hA hAf hlo
  let T := interiorBlockProfile P b.val.val (originalBlockSelected_nonempty P b.val b.property)
  have hwhole : CornerGluing.cellSchur F hF.1 = P.schur :=
    CornerGluing.cellSchur_eq_profile hF P v hFv
  have hFco : cellPhysicalCoframe F = cellPhysicalCoframe P.cells :=
    short_frame_coframe_eq_of_translate P.isConnectedSkew_cells hFv
  have hAco : cellPhysicalCoframe A = cellPhysicalCoframe T.cells :=
    short_frame_coframe_eq_of_translate T.isConnectedSkew_cells hAw
  exact ⟨⟨n, P, b, hc, hb, hwhole, hl, hu, hFco, hAco⟩⟩


set_option maxHeartbeats 1200000 in
/-- The mate's coframe times the source anchor's coframe agrees with the source's coframe times
the mate anchor's coframe below any window `p` that does not pass the common lower cut `a`. -/
theorem lower_cut_transfer_of_actual_originals {F H A Y : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    {hY : CornerGluing.IsConnectedSkew Y} (c : SelectedCoordinate Y hY)
    (hA : A ∈ edgeComponents (CornerGluing.diagramInterior F))
    (hB : Y ∈ edgeComponents (CornerGluing.diagramInterior H))
    (hAf : CornerGluing.cellSchur Y hY.1 = CornerGluing.cellSchur A
      (CornerGluing.isSkew_component (CornerGluing.IsSkew.interior hF.1) hA))
    (hloF : ∀ C ∈ edgeComponents (CornerGluing.diagramInterior F), C ≠ A → span C < (c.top : ℕ))
    (hloH : ∀ C ∈ edgeComponents (CornerGluing.diagramInterior H), C ≠ Y → span C < (c.top : ℕ))
    (hs : cellSchur F = cellSchur H) {p a : ℕ} (hpa : p ≤ a) (hat : (a : ℤ) ≤ (c.top : ℤ))
    (haF : minContent A - minContent F = (a : ℤ))
    (haH : minContent Y - minContent H = (a : ℤ))
    (hbH : (a : ℤ) < (span H : ℤ) - (minContent Y - minContent H) - (c.top : ℤ)) :
    ∀ i < p, (cellPhysicalCoframe H * cellPhysicalCoframe A).coeff i =
      (cellPhysicalCoframe F * cellPhysicalCoframe Y).coeff i := by
  obtain ⟨P⟩ := short_original_frame hF c hA hAf hloF
  obtain ⟨Q⟩ := short_original_frame hH c hB rfl hloH
  have hWhole : CornerGluing.cellSchur F hF.1 = CornerGluing.cellSchur H hH.1 :=
    (SkewRibbonPeriod.cellSchur_eq_corner hF).symm.trans
      (hs.trans (SkewRibbonPeriod.cellSchur_eq_corner hH))
  have he : P.profile.schur = Q.profile.schur := P.whole.symm.trans (hWhole.trans Q.whole)
  have hloP := P.lower.trans haF
  have hloQ := Q.lower.trans haH
  have hhiQ : (a : ℤ) < Q.profile.xi 0 - Q.profile.xi Q.block.val.val.succ :=
    hbH.trans_le (le_of_eq Q.upper.symm)
  have hcap := ordered_lower_residue_of_true_shorter c P.profile Q.profile P.block Q.block
    P.count Q.count P.bounded Q.bounded he hloP hhiQ
  have h := lower_cut_transfer_of_matched_caps c P.profile Q.profile P.block Q.block
    P.count Q.count hcap hpa hat hloP hloQ
  intro i hi
  have hi' := h i hi
  rw [← Q.wholeCoframe, ← P.anchorCoframe, ← P.wholeCoframe, ← Q.anchorCoframe] at hi'
  exact hi'

end SkewRestorationBash
