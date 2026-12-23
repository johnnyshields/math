/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.SingleAnchorPartialModule
import SkewAreaInduction.SingleAnchorRestorationUpper

/-!
# The actual one-period short margin

A strictly shorter directed endpoint is matched by its physical cap top. The
lower-field lift is used only on that margin, and there is no upper bound on
the other margin. The resulting literal first window is that of the original
specified mate, not that of a diagram reconstructed from the cap product.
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

set_option maxHeartbeats 1200000 in
-- The two coefficients are specialized at the selected normalized block profiles.
private theorem short_coframe_of_normalized_frames {Y : CornerGluing.Diagram}
    {hY : CornerGluing.IsConnectedSkew Y} (c : SelectedCoordinate Y hY)
    {n m : ℕ} (P : CornerGluing.Profile n) (Q : CornerGluing.Profile m)
    (b : OriginalSelectedBlocks (hD := hY) P) (d : OriginalSelectedBlocks (hD := hY) Q)
    (hP : originalSelectedCount (hD := hY) P = 1)
    (hQ : originalSelectedCount (hD := hY) Q = 1)
    (hPmax : ∀ C ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior P.cells),
      CornerGluing.span C ≤ (c.top : ℕ))
    (hQmax : ∀ C ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior Q.cells),
      CornerGluing.span C ≤ (c.top : ℕ))
    (he : P.schur = Q.schur) {p : ℕ} (hp : p ≤ (c.top : ℕ))
    (hloP : P.zeta (interiorBlockLast P b.val.val).castSucc = (p : ℤ))
    (hloQ : Q.zeta (interiorBlockLast Q d.val.val).castSucc = (p : ℤ))
    (hhiQ : (p : ℤ) < Q.xi 0 - Q.xi d.val.val.succ) :
    let AP := interiorBlockProfile P b.val.val (originalBlockSelected_nonempty P b.val b.property)
    let YQ := interiorBlockProfile Q d.val.val (originalBlockSelected_nonempty Q d.val d.property)
    (∀ i < p, (cellPhysicalCoframe P.cells).coeff i = (cellPhysicalCoframe AP.cells).coeff i) →
    ∀ i < p, (cellPhysicalCoframe Q.cells).coeff i = (cellPhysicalCoframe YQ.cells).coeff i := by
  have hcap := ordered_lower_residue_of_true_shorter c P Q b d hP hQ hPmax hQmax he
    hloP hhiQ
  exact @one_anchor_lower_band_of_source_window Y hY c n m P Q b d hP hQ hcap p hp hloP hloQ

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

set_option maxHeartbeats 550000 in
-- Apply the selected cap read to the two pre-normalized physical frames.
/-- The real shorter end returns through its own one-period cut. The only
source-window input is that the actual source and its actual selected anchor
share their first native period; the two opposite margins are not bounded. -/
theorem single_anchor_short_coframe_of_actual_originals {F H A Y : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    {hY : CornerGluing.IsConnectedSkew Y} (c : SelectedCoordinate Y hY)
    (hA : A ∈ edgeComponents (CornerGluing.diagramInterior F))
    (hB : Y ∈ edgeComponents (CornerGluing.diagramInterior H))
    (hAf : CornerGluing.cellSchur Y hY.1 = CornerGluing.cellSchur A
      (CornerGluing.isSkew_component (CornerGluing.IsSkew.interior hF.1) hA))
    (hloF : ∀ C ∈ edgeComponents (CornerGluing.diagramInterior F), C ≠ A → span C < (c.top : ℕ))
    (hloH : ∀ C ∈ edgeComponents (CornerGluing.diagramInterior H), C ≠ Y → span C < (c.top : ℕ))
    (hs : cellSchur F = cellSchur H) {p : ℕ} (hp : p ≤ (c.top : ℕ))
    (haF : minContent A - minContent F = (p : ℤ))
    (haH : minContent Y - minContent H = (p : ℤ))
    (hbH : (p : ℤ) < (span H : ℤ) - (minContent Y - minContent H) - (c.top : ℤ))
    (hSource : ∀ i < p, (cellPhysicalCoframe F).coeff i = (cellPhysicalCoframe A).coeff i) :
    ∀ i < p, (cellPhysicalCoframe H).coeff i = (cellPhysicalCoframe Y).coeff i := by
  obtain ⟨P⟩ := short_original_frame hF c hA hAf hloF
  obtain ⟨Q⟩ := short_original_frame hH c hB rfl hloH
  have hWhole : CornerGluing.cellSchur F hF.1 = CornerGluing.cellSchur H hH.1 :=
    (SkewRibbonPeriod.cellSchur_eq_corner hF).symm.trans
      (hs.trans (SkewRibbonPeriod.cellSchur_eq_corner hH))
  have he : P.profile.schur = Q.profile.schur := P.whole.symm.trans (hWhole.trans Q.whole)
  have hloP := P.lower.trans haF
  have hloQ := Q.lower.trans haH
  have hhiQ : (p : ℤ) < Q.profile.xi 0 - Q.profile.xi Q.block.val.val.succ :=
    hbH.trans_le (le_of_eq Q.upper.symm)
  have hCoeff := @short_coframe_of_normalized_frames Y hY c P.rank Q.rank P.profile Q.profile
    P.block Q.block P.count Q.count P.bounded Q.bounded he p hp hloP hloQ hhiQ
  let coeff (i : ℕ) (R : Polynomial PhysicalCoframeField) := R.coeff i
  have hOut := hCoeff (fun i hi =>
    (congrArg (coeff i) P.wholeCoframe.symm).trans
      ((hSource i hi).trans (congrArg (coeff i) P.anchorCoframe)))
  intro i hi
  exact (congrArg (coeff i) Q.wholeCoframe).trans
    ((hOut i hi).trans (congrArg (coeff i) Q.anchorCoframe.symm))

/-- Read both literal flags before the actual shorter cut. When the source and
mate selected anchors have the same native first window this is literally the
unchanged source's first window, with no assertion about the longer margin. -/
theorem single_anchor_short_literal_words {F H Y : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) {p : ℕ}
    (hFspan : p ≤ span F) (hHspan : p ≤ span H)
    (hHY : ∀ i < p, (cellPhysicalCoframe H).coeff i = (cellPhysicalCoframe Y).coeff i)
    (hYF : ∀ i < p, (cellPhysicalCoframe Y).coeff i = (cellPhysicalCoframe F).coeff i) :
    ∀ i < p, Xw H i = Xw F i ∧ Yw H i = Yw F i :=
  fun _ hi => cell_words_eq_of_coframe_prefix hH hF (hi.trans_le hHspan) (hi.trans_le hFspan)
    (fun k hk => (hHY k (hk.trans_lt hi)).trans (hYF k (hk.trans_lt hi)))

/-- At a genuine one-period short margin, the two actual native lower charts
supply every input of the directed short-cap return. The shorter directed
exterior of the original mate returns in full, at every legal width. -/
theorem single_anchor_one_period_short_of_positioned_native_anchors
    {F H A Y D B₀ B₁ : Diagram} (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    {hY : CornerGluing.IsConnectedSkew Y} (c : SelectedCoordinate Y hY)
    (hA : A ∈ edgeComponents (CornerGluing.diagramInterior F))
    (hB : Y ∈ edgeComponents (CornerGluing.diagramInterior H))
    (hAf : CornerGluing.cellSchur Y hY.1 = CornerGluing.cellSchur A
      (CornerGluing.isSkew_component (CornerGluing.IsSkew.interior hF.1) hA))
    (hloF : ∀ C ∈ edgeComponents (CornerGluing.diagramInterior F), C ≠ A → span C < (c.top : ℕ))
    (hloH : ∀ C ∈ edgeComponents (CornerGluing.diagramInterior H), C ≠ Y → span C < (c.top : ℕ))
    (hs : cellSchur F = cellSchur H) {ω : MarkedInner} (hω : ω.IsLegal) (hp : 2 ≤ ω.period)
    (hD : IsConnectedSkew D) (hB₀ : IsConnectedSkew B₀) (hB₁ : IsConnectedSkew B₁)
    (hFD : (⟨D, ω⟩ : Chart).IsChartOf F)
    (hAB : (⟨B₀, ω⟩ : Chart).IsChartOf A) (hYB : (⟨B₁, ω⟩ : Chart).IsChartOf Y)
    (haF : minContent A - minContent F = ω.period)
    (haH : minContent Y - minContent H = ω.period)
    (hbH : ω.period < (span H : ℤ) - (minContent Y - minContent H) - (c.top : ℤ)) :
    ∀ i < ω.period.toNat, Xw H i = Xw F i ∧ Yw H i = Yw F i := by
  let p := ω.period.toNat
  have hpz : (p : ℤ) = ω.period := Int.toNat_of_nonneg hω.period_pos.le
  have hFpos : minContent A = minContent F + (p : ℤ) := by omega
  have hHpos : minContent Y = minContent H + (p : ℤ) := by omega
  obtain ⟨_, hpF, _⟩ := single_anchor_actual_lower_cut hF hA hFpos
  obtain ⟨_, hpH, _⟩ := single_anchor_actual_lower_cut hH hB hHpos
  have hYspan : (span Y : ℤ) = (span B₁ : ℤ) * ω.period + ω.widthZ := by
    obtain ⟨v, hv⟩ := hYB
    change Y = translate v (ω.compose B₁) at hv
    rw [hv, span_translate]
    exact MarkedInner.span_compose_Z hω hB₁
  have hpS : p ≤ (c.top : ℕ) := by
    have hm := mul_le_mul_of_nonneg_right (span_pos hB₁) hω.period_pos.le
    rw [one_mul] at hm
    have hw : 0 ≤ ω.widthZ := Int.natCast_nonneg _
    rw [c.span_eq]
    have hz : (p : ℤ) ≤ (span Y : ℤ) := by omega
    exact_mod_cast hz
  have hSource (i : ℕ) (hi : i < p) :
      (cellPhysicalCoframe F).coeff i = (cellPhysicalCoframe A).coeff i :=
    (chart_end_coframes_eq hω hp hD hB₀ hFD hAB hi).1
  have hCore := single_anchor_short_coframe_of_actual_originals hF hH c hA hB hAf hloF hloH
    hs hpS (by rwa [hpz]) (by rwa [hpz]) (by rwa [hpz]) hSource
  exact single_anchor_short_literal_words hF hH hpF hpH hCore
    (fun i hi => (chart_end_coframes_eq hω hp hB₁ hD hYB hFD hi).1)

end SkewRestorationBash
