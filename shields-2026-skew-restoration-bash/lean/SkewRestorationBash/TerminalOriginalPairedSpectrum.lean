/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.TerminalOriginalSpectrumConsumer

/-!
# Both terminal spectra of the unchanged original mate

The two directional spectra use the same original cap match. The native
contact lists supply the two rank-one corrections, and the cap packet
supplies the actual mate's initial factors before its full affine rows are
compared (`a20local:terminal-spectrum`).
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewCornerDescent.Matrix
open scoped Matrix

noncomputable section

private abbrev pairedSpectrumBeta (D : Diagram) := profileBetaDiagram (cellProfile D).2

/-- Exact terminal spectrum: the complete matrix identity and the three types
of literal flag choices of the unchanged exterior. -/
def ActualMeasuredTerminalSpectrum (D E : Diagram) (q w : ℕ) (hq : 0 < q)
    (hl : HasPhysicalSquareCutBefore D q) (hu : HasPhysicalSquareCutBefore D (q + w + 1))
    (hlE : HasPhysicalSquareCutBefore E q)
    (huE : HasPhysicalSquareCutBefore E (q + w + 1)) : Prop :=
  let H := terminalWindowRawMatrix q w hq
  let P := terminalCellInverse D q w hq hl hu
  let Q := terminalCellInverse E q w hq hlE huE
  let I := Finset.univ.map (terminalActualRows (pairedSpectrumBeta D) q w hl hu)
  let C := Finset.univ.map (terminalActualCols (pairedSpectrumBeta D) q w hl hu)
  let J := Finset.univ.map (terminalActualRows (pairedSpectrumBeta E) q w hlE huE)
  let L := Finset.univ.map (terminalActualCols (pairedSpectrumBeta E) q w hlE huE)
  Q = P + Matrix.vecMulVec (Q.col (Fin.last w)) (terminalResidual H P (Fin.last w)) ∧
    ((J = I ∧ L = C) ∨
      (∃ i ∈ I, J = insert (Fin.last w) (I.erase i) ∧ L = C) ∨
      ∃ c ∉ C, J = insert (Fin.last w) I ∧ L = insert c C)

private theorem paired_anchor_prime_rotation {D : Diagram} (hD : CornerGluing.IsConnectedSkew D) :
    CornerGluing.cellSchur (rotate D) (CornerGluing.isConnectedSkew_rotate hD).1 =
      CornerGluing.cellSchur D hD.1 := by
  calc
    _ = GluingCore.cellSchur (GluingCore.rotate D) :=
      CornerGluing.cellSchur_eq_gluing (rotate D) (CornerGluing.isConnectedSkew_rotate hD).1
    _ = GluingCore.cellSchur D := GluingCore.cellSchur_rotate D
    _ = _ := (CornerGluing.cellSchur_eq_gluing D hD.1).symm

set_option maxHeartbeats 450000 in
-- Instantiate the two actual measured cut profiles without unfolding their native charts.
private theorem paired_measured_spectrum {F Y₀ Y₁ H : Diagram}
    (hF : IsConnectedSkew F) (hY₀ : IsConnectedSkew Y₀) (hY₁ : IsConnectedSkew Y₁)
    {Y : CornerGluing.Diagram} {hY : CornerGluing.IsConnectedSkew Y} (c : SelectedCoordinate Y hY)
    {q w : ℕ} (hq : 0 < q) (hwq : w < q) (ht : (c.top : ℕ) = q + w)
    (hB₀span : q + w = span Y₀) (hB₁span : q + w = span Y₁) (hFspan : q + w < span F)
    (mCut : TerminalCapCuts H Y₁ q w) (sCut : TerminalCapCuts F Y₀ q w)
    (hPrime : CornerGluing.cellSchur Y₁ hY₁.1 = CornerGluing.cellSchur Y hY.1)
    (hEdit : TerminalClosedEdit Y₁ F q q w)
    (hEdit' : TerminalClosedEdit (rotate Y₁) (rotate F) q q w)
    (hAnchorRows : (terminalClosedRows Y₀ q w).erase w = (terminalClosedRows Y₁ q w).erase w)
    (hAnchorCols : terminalClosedCols Y₀ q w = terminalClosedCols Y₁ q w)
    (hAnchorRows' :
      (terminalClosedRows (rotate Y₀) q w).erase w = (terminalClosedRows (rotate Y₁) q w).erase w)
    (hAnchorCols' : terminalClosedCols (rotate Y₀) q w = terminalClosedCols (rotate Y₁) q w)
    (hFinit : terminalCellToeplitz F q w hq = terminalCellToeplitz Y₁ q w hq)
    (hFinit' : terminalCellToeplitz (rotate F) q w hq = terminalCellToeplitz (rotate Y₁) q w hq)
    (hAinit : terminalCellToeplitz Y₀ q w hq = terminalCellToeplitz Y₁ q w hq)
    (hAinit' : terminalCellToeplitz (rotate Y₀) q w hq = terminalCellToeplitz (rotate Y₁) q w hq)
    (hHinit : terminalCellToeplitz H q w hq = terminalCellToeplitz F q w hq)
    (hHinit' : terminalCellToeplitz (rotate H) q w hq = terminalCellToeplitz (rotate F) q w hq)
    (hPacket : TerminalOriginalLiftPacket c F H Y₀ Y₁) :
    ActualMeasuredTerminalSpectrum Y₁ H q w hq
      mCut.core.1 mCut.core.2 mCut.whole.1 mCut.whole.2 ∧
    ActualMeasuredTerminalSpectrum (rotate Y₁) (rotate H) q w hq
      mCut.coreTurn.1 mCut.coreTurn.2 mCut.wholeTurn.1 mCut.wholeTurn.2 := by
  let K := TerminalCoefficientField (terminalRawWindow q w hq)
  let Mat := Matrix (Fin (w + 1)) (Fin (w + 1)) K
  have hs₀ : q + w = span (rotate Y₀) := by rw [span_rotate]; exact hB₀span
  have hs₁ : q + w = span (rotate Y₁) := by rw [span_rotate]; exact hB₁span
  have hsF : q + w < span (rotate F) := by rw [span_rotate]; exact hFspan
  let T : Mat := terminalCellInverse Y₁ q w hq mCut.core.1 mCut.core.2
  let T' : Mat := terminalCellInverse (rotate Y₁) q w hq mCut.coreTurn.1 mCut.coreTurn.2
  let N : Mat := terminalCellInverse F q w hq sCut.whole.1 sCut.whole.2
  let N' : Mat := terminalCellInverse (rotate F) q w hq sCut.wholeTurn.1 sCut.wholeTurn.2
  let W := terminalWindowRawMatrix q w hq
  let r := terminalResidual W T (Fin.last w)
  let r' := terminalResidual W T' (Fin.last w)
  have hN : N = T + Matrix.vecMulVec (N.col (Fin.last w)) r :=
    terminal_native_rank_one_of_actual_edit hY₁ hF hq hwq hB₁span hFspan
      mCut.core.1 mCut.core.2 sCut.whole.1 sCut.whole.2 hEdit.1 hEdit.2
  have hN' : N' = T' + Matrix.vecMulVec (N'.col (Fin.last w)) r' :=
    terminal_native_rank_one_of_actual_edit (isConnectedSkew_rotate hY₁) (isConnectedSkew_rotate hF)
      hq hwq hs₁ hsF mCut.coreTurn.1 mCut.coreTurn.2 sCut.wholeTurn.1 sCut.wholeTurn.2
      hEdit'.1 hEdit'.2
  have hT : terminalCellInverse Y₀ q w hq sCut.core.1 sCut.core.2 = T :=
    terminal_anchor_inverse_eq_of_closed_flags hY₀ hY₁ hq hwq hB₀span hB₁span
      sCut.core.1 sCut.core.2 mCut.core.1 mCut.core.2 hAnchorRows hAnchorCols
  have hT' : terminalCellInverse (rotate Y₀) q w hq sCut.coreTurn.1 sCut.coreTurn.2 = T' :=
    terminal_anchor_inverse_eq_of_closed_flags (isConnectedSkew_rotate hY₀)
      (isConnectedSkew_rotate hY₁) hq hwq hs₀ hs₁
      sCut.coreTurn.1 sCut.coreTurn.2 mCut.coreTurn.1 mCut.coreTurn.2 hAnchorRows' hAnchorCols'
  obtain ⟨G, hG⟩ := terminal_incoming_unit
    (terminalActualPreceding (pairedSpectrumBeta Y₁) q w hq) w
    (terminal_actual_preceding_unit (pairedSpectrumBeta Y₁) q w hq)
  obtain ⟨U, hU⟩ := terminal_incoming_unit
    (terminalActualPreceding (pairedSpectrumBeta (rotate Y₁)) q w hq) w
    (terminal_actual_preceding_unit (pairedSpectrumBeta (rotate Y₁)) q w hq)
  change (↑G : Mat) = terminalCellToeplitz Y₁ q w hq at hG
  change (↑U : Mat) = terminalCellToeplitz (rotate Y₁) q w hq at hU
  let g : Mat := ↑G
  let v : Mat := ↑U
  have hGF : terminalCellToeplitz F q w hq = g := hFinit.trans hG.symm
  have hUF : terminalCellToeplitz (rotate F) q w hq = v := hFinit'.trans hU.symm
  have hGA : terminalCellToeplitz Y₀ q w hq = g := hAinit.trans hG.symm
  have hUA : terminalCellToeplitz (rotate Y₀) q w hq = v := hAinit'.trans hU.symm
  have hGH : terminalCellToeplitz H q w hq = g := hHinit.trans hGF
  have hUH : terminalCellToeplitz (rotate H) q w hq = v := hHinit'.trans hUF
  obtain ⟨a, a', ha, ha'⟩ := terminal_both_actual_cap_affine_rows hq hwq mCut g v
    hGH hG.symm hUH hU.symm
  obtain ⟨b, b', hb, hb'⟩ := terminal_both_actual_cap_affine_rows hq hwq sCut g v hGF hGA hUF hUA
  rw [hT'] at hb
  rw [hT] at hb'
  have hBc : CornerGluing.IsConnectedSkew Y₁ := hY₁
  obtain ⟨cB⟩ := exists_selectedCoordinate hBc
  have htB : (cB.top : ℕ) = q + w := cB.span_eq.trans hB₁span.symm
  have hRow : r' ᵥ* v = r ᵥ* g := by
    change r' ᵥ* (↑U : Mat) = r ᵥ* (↑G : Mat)
    rw [hU, hG]
    exact terminal_cell_anchor_common_selected_row cB hq hwq htB
      mCut.core.1 mCut.core.2 mCut.coreTurn.1 mCut.coreTurn.2
  obtain ⟨M, S, hMaps, hMatch⟩ := terminal_original_packet_measured_pair c hq hwq ht mCut sCut hPacket
  let f := algebraMap CornerGluing.Lambda c.RegularRing (CornerGluing.cellSchur Y hY.1)
  have hLower : (∀ i : Fin (w + 1), f ∣ (M false).coeff (q + i.val) - (S false).coeff (q + i.val)) ∨
      (∀ i : Fin (w + 1), f ∣ (M false).coeff (q + i.val) - (S true).coeff (q + i.val)) := by
    rcases hMatch with ho | hc
    · exact Or.inl (ho false)
    · exact Or.inr (hc false)
  have hUpper : (∀ i : Fin (w + 1), f ∣ (M true).coeff (q + i.val) - (S true).coeff (q + i.val)) ∨
      (∀ i : Fin (w + 1), f ∣ (M true).coeff (q + i.val) - (S false).coeff (q + i.val)) := by
    rcases hMatch with ho | hc
    · exact Or.inl (ho true)
    · exact Or.inr (hc true)
  let mL := fun i : Fin (w + 1) => (terminalCutProduct mCut hq false).coeff (q + i.val)
  let mU := fun i : Fin (w + 1) => (terminalCutProduct mCut hq true).coeff (q + i.val)
  let sL := fun i : Fin (w + 1) => (terminalCutProduct sCut hq false).coeff (q + i.val)
  let sU := fun i : Fin (w + 1) => (terminalCutProduct sCut hq true).coeff (q + i.val)
  let φ := terminalOriginalEval (terminalRawWindow q w hq)
  have hMapL (i : Fin (w + 1)) :
      c.regularEmbedding ((M false).coeff (q + i.val)) = φ (mL i) ∧
      c.regularEmbedding ((S false).coeff (q + i.val)) = φ (sL i) ∧
      c.regularEmbedding ((S true).coeff (q + i.val)) = φ (sU i) :=
    ⟨(hMaps false i).1, (hMaps false i).2, (hMaps true i).2⟩
  have hMapU (i : Fin (w + 1)) :
      c.regularEmbedding ((M true).coeff (q + i.val)) = φ (mU i) ∧
      c.regularEmbedding ((S true).coeff (q + i.val)) = φ (sU i) ∧
      c.regularEmbedding ((S false).coeff (q + i.val)) = φ (sL i) :=
    ⟨(hMaps true i).1, (hMaps true i).2, (hMaps false i).2⟩
  have hPrime' := (paired_anchor_prime_rotation hBc).trans hPrime
  constructor
  · exact terminal_actual_spectrum_of_original_mapped_rows c hBc hPrime hq hwq ht hB₁span
      mCut.core.1 mCut.core.2 mCut.whole.1 mCut.whole.2 G U T' N N'
      (N.col (Fin.last w)) (N'.col (Fin.last w)) r' a b b'
      (M false) (S false) (S true) mL sL sU
      hMapL hLower
      hG hN hN' hRow ha hb hb'
  · exact terminal_actual_spectrum_of_original_mapped_rows c (CornerGluing.isConnectedSkew_rotate hBc)
      hPrime' hq hwq ht hs₁ mCut.coreTurn.1 mCut.coreTurn.2 mCut.wholeTurn.1 mCut.wholeTurn.2
      U G T N' N (N'.col (Fin.last w)) (N.col (Fin.last w)) r a' b' b
      (M true) (S true) (S false) mU sU sL
      hMapU hUpper
      hU hN' hN hRow.symm ha' hb' hb

set_option maxHeartbeats 450000 in
-- Specialize the first-factor comparisons to four translated native profiles.
/-- The two measured terminal spectra from one actual original cap packet.
The integer comparisons are the literal native contact dictionary, not
assumed matrix identities. `hAnchorRows` and its companion statements are
the proper end lists of the same carried mark. The earlier forests of the
native anchors and of the specified mate may be different. -/
theorem terminal_original_paired_spectrum_of_native_packet {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : 2 ≤ ω.period) {F₀ B₀ B₁ H : Diagram}
    (hF₀ : IsConnectedSkew F₀) (hB₀ : IsConnectedSkew B₀) (hB₁ : IsConnectedSkew B₁)
    {Y : CornerGluing.Diagram} {hY : CornerGluing.IsConnectedSkew Y} (c : SelectedCoordinate Y hY)
    {q : ℕ} (hq : 0 < q) (hwq : ω.width < q) (ht : (c.top : ℕ) = q + ω.width)
    (hB₀span : q + ω.width = span (ω.compose B₀))
    (hB₁span : q + ω.width = span (ω.compose B₁))
    (hFspan : q + ω.width < span (ω.compose F₀))
    (mCut : TerminalCapCuts H (ω.compose B₁) q ω.width)
    (sCut : TerminalCapCuts (ω.compose F₀) (ω.compose B₀) q ω.width)
    (hPrime : CornerGluing.cellSchur (ω.compose B₁) (hω.isConnectedSkew_compose hB₁).1 =
      CornerGluing.cellSchur Y hY.1)
    (hEdit : TerminalClosedEdit (ω.compose B₁) (ω.compose F₀) q q ω.widthZ)
    (hEdit' : TerminalClosedEdit (rotate (ω.compose B₁)) (rotate (ω.compose F₀)) q q ω.widthZ)
    (hAnchorRows : (terminalClosedRows (ω.compose B₀) q ω.widthZ).erase ω.widthZ =
      (terminalClosedRows (ω.compose B₁) q ω.widthZ).erase ω.widthZ)
    (hAnchorCols : terminalClosedCols (ω.compose B₀) q ω.widthZ =
      terminalClosedCols (ω.compose B₁) q ω.widthZ)
    (hAnchorRows' : (terminalClosedRows (rotate (ω.compose B₀)) q ω.widthZ).erase ω.widthZ =
      (terminalClosedRows (rotate (ω.compose B₁)) q ω.widthZ).erase ω.widthZ)
    (hAnchorCols' : terminalClosedCols (rotate (ω.compose B₀)) q ω.widthZ =
      terminalClosedCols (rotate (ω.compose B₁)) q ω.widthZ)
    (hPacket : TerminalOriginalLiftPacket c (ω.compose F₀) H (ω.compose B₀) (ω.compose B₁)) :
    ActualMeasuredTerminalSpectrum (ω.compose B₁) H q ω.width hq
      mCut.core.1 mCut.core.2 mCut.whole.1 mCut.whole.2 ∧
    ActualMeasuredTerminalSpectrum (rotate (ω.compose B₁)) (rotate H) q ω.width hq
      mCut.coreTurn.1 mCut.coreTurn.2 mCut.wholeTurn.1 mCut.wholeTurn.2 := by
  obtain ⟨ML, MU, SL, SU, hRead, hOrder⟩ := hPacket
  have hPacket' : TerminalOriginalLiftPacket c (ω.compose F₀) H (ω.compose B₀) (ω.compose B₁) :=
    ⟨ML, MU, SL, SU, hRead, hOrder⟩
  have hBound {k : ℕ} (hk : k ≤ q + ω.width) : k ≤ (c.top : ℕ) := ht.symm ▸ hk
  have hToe := terminal_mate_toeplitz_of_original_cap_match hω hp hF₀ hB₀ hB₁ c hq hwq ht
    mCut sCut ML MU SL SU (fun k hk => hRead k (hBound hk)) (by
      rcases hOrder with ho | hc
      · exact Or.inl ⟨fun k hk => ho.1 k (hBound hk), fun k hk => ho.2 k (hBound hk)⟩
      · exact Or.inr ⟨fun k hk => hc.1 k (hBound hk), fun k hk => hc.2 k (hBound hk)⟩)
  have hFinit := terminal_native_first_toeplitz_eq hω hp hF₀ hB₁ hq hwq
    sCut.whole.1 sCut.whole.2 mCut.core.1 mCut.core.2
  have hFinit' := terminal_native_turned_toeplitz_eq hω hp hF₀ hB₁ hq hwq
    sCut.wholeTurn.1 sCut.wholeTurn.2 mCut.coreTurn.1 mCut.coreTurn.2
  have hAinit := terminal_native_first_toeplitz_eq hω hp hB₀ hB₁ hq hwq
    sCut.core.1 sCut.core.2 mCut.core.1 mCut.core.2
  have hAinit' := terminal_native_turned_toeplitz_eq hω hp hB₀ hB₁ hq hwq
    sCut.coreTurn.1 sCut.coreTurn.2 mCut.coreTurn.1 mCut.coreTurn.2
  exact paired_measured_spectrum (hω.isConnectedSkew_compose hF₀)
    (hω.isConnectedSkew_compose hB₀) (hω.isConnectedSkew_compose hB₁)
    c hq hwq ht hB₀span hB₁span hFspan mCut sCut hPrime hEdit hEdit'
    hAnchorRows hAnchorCols hAnchorRows' hAnchorCols' hFinit hFinit' hAinit hAinit'
    hToe.1 hToe.2 hPacket'

/-- The coherent normal forms of the carried mark in the native terminal
dictionary. EMPTY has no phase choice. -/
def TerminalCoherentMark (ω : MarkedInner) : Prop :=
  ω.IsLegalEmpty ∨ ∃ s t : ℤ,
    ω.IsLegalNonempty ∧ ω.IsPhases s t ∧ (ω.case = .a ∨ ω.case = .d)

private theorem native_grid_eq_of_anchor_span {ω : MarkedInner} (hω : ω.IsLegal)
    {B : Diagram} (hB : IsConnectedSkew B) {q : ℕ}
    (hN : q + ω.width = span (ω.compose B)) :
    (span B : ℤ) * ω.period = (q : ℤ) := by
  have hS := MarkedInner.span_compose_Z hω hB
  have hN' : (span (ω.compose B) : ℤ) = (q : ℤ) + ω.widthZ := by
    change (span (ω.compose B) : ℤ) = (q : ℤ) + (ω.width : ℤ)
    exact_mod_cast hN.symm
  omega

/-- The native edit inputs of the paired spectrum are consequences of the
long-margin geometry on the original source. The forward and turned
choices are read at their different actual coarse positions. -/
theorem terminal_native_edits_of_actual_long_margins {ω : MarkedInner} (hω : ω.IsLegal)
    (hMode : TerminalCoherentMark ω) (hp : 2 ≤ ω.period)
    {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hI : IsConnectedSkew (SkewRibbonPeriod.interior A))
    {q : ℕ} (hN : q + ω.width = span (ω.compose B))
    (hL : (span B : ℤ) * ω.period + ω.widthZ <
      (minContent (SkewRibbonPeriod.interior A) - minContent A) * ω.period)
    (hU : (span B : ℤ) * ω.period + ω.widthZ <
      (maxContent A - maxContent (SkewRibbonPeriod.interior A)) * ω.period) :
    TerminalClosedEdit (ω.compose B) (ω.compose A) q q ω.widthZ ∧
      TerminalClosedEdit (rotate (ω.compose B)) (rotate (ω.compose A)) q q ω.widthZ := by
  let t : ℤ := span B
  let u := (span A : ℤ) - t
  have hp0 := hω.period_pos
  have hw : 0 ≤ ω.widthZ := Int.natCast_nonneg _
  have ht : 0 < t := by dsimp only [t]; have := span_pos hB; omega
  have hq : (span B : ℤ) * ω.period = (q : ℤ) := native_grid_eq_of_anchor_span hω hB hN
  have hqp : ((span A : ℤ) - u) * ω.period = (q : ℤ) := by
    dsimp only [u]
    rw [sub_sub_cancel]
    exact hq
  rcases hMode with hEmpty | ⟨s, z, hW, hphase, hcase⟩
  · have hm := terminal_empty_actual_closed_edits hEmpty (A := A) hB t
    have hp' := terminal_empty_actual_closed_edits hEmpty (A := A) hB u
    exact ⟨by simpa only [t, hq] using hm.1, by simpa only [hqp, hq] using hp'.2⟩
  change t * ω.period + ω.widthZ < _ at hL hU
  have hL' : t < minContent (SkewRibbonPeriod.interior A) - minContent A := by
    by_contra! h
    have := mul_le_mul_of_nonneg_right h hp0.le
    omega
  have hU' : t < maxContent A - maxContent (SkewRibbonPeriod.interior A) := by
    by_contra! h
    have := mul_le_mul_of_nonneg_right h hp0.le
    omega
  have hSp := span_eq_of_isConnectedSkew hA
  have hImax : minContent A ≤ maxContent (SkewRibbonPeriod.interior A) := by
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (maxContent_mem hI.2.1)
    have he' := minContent_le (content_mem_contents (Finset.mem_filter.mp hx).1)
    omega
  have htN : t < (span A : ℤ) := by omega
  have hu : 0 ≤ u := by dsimp only [u]; omega
  have huN : u ≤ (span A : ℤ) := by dsimp only [u]; omega
  obtain ⟨⟨b, hX, hY⟩, ⟨b', hX', hY'⟩⟩ :=
    terminal_native_bits_of_clear_margins hA ht htN (by omega) (by omega)
  rcases hcase with hc | hc
  · have hm := terminal_ordinary_actual_closed_edits hW hc hphase hp hA hB ht.le htN.le b hX hY
    have hp' := terminal_ordinary_actual_closed_edits hW hc hphase hp hA hB hu huN b' hX' hY'
    exact ⟨by simpa only [t, hq] using hm.1, by simpa only [hqp, hq] using hp'.2⟩
  · have hm := terminal_mixed_actual_closed_edits hW hc hphase hp hA hB ht.le htN.le b hX hY
    have hp' := terminal_mixed_actual_closed_edits hW hc hphase hp hA hB hu huN b' hX' hY'
    exact ⟨by simpa only [t, hq] using hm.1, by simpa only [hqp, hq] using hp'.2⟩

private theorem terminal_zero_width_anchor_flags {D : Diagram} (hD : IsConnectedSkew D) {q : ℤ}
    (hq : q = (span D : ℤ)) :
    (terminalClosedRows D q 0).erase 0 = ∅ ∧ terminalClosedCols D q 0 = ∅ := by
  constructor <;> ext x <;> refine iff_of_false ?_ (Finset.notMem_empty _)
  · intro hx
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hx
    change x ∈ (Finset.Icc (0 : ℤ) 0).filter (fun x => Xw D (q + x) = 1) at hm
    have he := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    exact hne (by omega)
  · intro hx
    change x ∈ (Finset.Icc (0 : ℤ) 0).filter (fun x => Yw D (q + x) = 1) at hx
    obtain ⟨hmem, he⟩ := Finset.mem_filter.mp hx
    have hb := Finset.mem_Icc.mp hmem
    have hz : x = 0 := by omega
    rw [hz, add_zero, hq, Yw_span (span_pos hD)] at he
    omega

/-- The two proper terminal boards depend only on the carried mark, not
on the coarse topology of either actual native anchor. These are the four
literal flag equalities used to identify their field-valued inverses. -/
theorem terminal_native_proper_end_flags_agree {ω : MarkedInner} (hω : ω.IsLegal)
    (hMode : TerminalCoherentMark ω) (hp : 2 ≤ ω.period)
    {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    {q : ℕ} (hNA : q + ω.width = span (ω.compose A))
    (hNB : q + ω.width = span (ω.compose B)) :
    ((terminalClosedRows (ω.compose A) q ω.widthZ).erase ω.widthZ =
      (terminalClosedRows (ω.compose B) q ω.widthZ).erase ω.widthZ) ∧
    (terminalClosedCols (ω.compose A) q ω.widthZ =
      terminalClosedCols (ω.compose B) q ω.widthZ) ∧
    ((terminalClosedRows (rotate (ω.compose A)) q ω.widthZ).erase ω.widthZ =
      (terminalClosedRows (rotate (ω.compose B)) q ω.widthZ).erase ω.widthZ) ∧
    (terminalClosedCols (rotate (ω.compose A)) q ω.widthZ =
      terminalClosedCols (rotate (ω.compose B)) q ω.widthZ) := by
  have hqA := native_grid_eq_of_anchor_span hω hA hNA
  have hqB := native_grid_eq_of_anchor_span hω hB hNB
  rcases hMode with hEmpty | ⟨s, t, hm, hphase, hcase⟩
  · have hsA : (span (ω.compose A) : ℤ) = q := by
      rw [MarkedInner.span_compose_Z hω hA, hEmpty.width_zero, add_zero, hqA]
    have hsB : (span (ω.compose B) : ℤ) = q := by
      rw [MarkedInner.span_compose_Z hω hB, hEmpty.width_zero, add_zero, hqB]
    have hAg := hω.isConnectedSkew_compose hA
    have hBg := hω.isConnectedSkew_compose hB
    have hAn := terminal_zero_width_anchor_flags hAg hsA.symm
    have hBn := terminal_zero_width_anchor_flags hBg hsB.symm
    have hAn' := terminal_zero_width_anchor_flags (isConnectedSkew_rotate hAg)
      (by simpa only [span_rotate] using hsA.symm)
    have hBn' := terminal_zero_width_anchor_flags (isConnectedSkew_rotate hBg)
      (by simpa only [span_rotate] using hsB.symm)
    rw [hEmpty.width_zero]
    exact ⟨hAn.1.trans hBn.1.symm, hAn.2.trans hBn.2.symm,
      hAn'.1.trans hBn'.1.symm, hAn'.2.trans hBn'.2.symm⟩
  · rcases hcase with ha | hd
    · have heA := terminal_ordinary_proper_end_flags hm ha hphase hp hA
      have heB := terminal_ordinary_proper_end_flags hm ha hphase hp hB
      dsimp only at heA heB
      rw [hqA] at heA
      rw [hqB] at heB
      exact ⟨heA.1.trans heB.1.symm, heA.2.1.trans heB.2.1.symm,
        heA.2.2.1.trans heB.2.2.1.symm, heA.2.2.2.trans heB.2.2.2.symm⟩
    · have heA := terminal_mixed_proper_end_flags hm hd hphase hp hA
      have heB := terminal_mixed_proper_end_flags hm hd hphase hp hB
      dsimp only at heA heB
      rw [hqA] at heA
      rw [hqB] at heB
      exact ⟨heA.1.trans heB.1.symm, heA.2.1.trans heB.2.1.symm,
        heA.2.2.1.trans heB.2.2.1.symm, heA.2.2.2.1.trans heB.2.2.2.1.symm⟩

/-- The long-margin terminal spectrum on the unchanged originals. Both cut
packets and all native edit and end-list inputs are derived at the original
physical positions. The original cap packet is the one constructed from
whole equality by `terminal_original_actual_cap_packet`. -/
theorem terminal_original_paired_spectrum_of_actual_long_margins {ω : MarkedInner}
    (hω : ω.IsLegal) (hMode : TerminalCoherentMark ω) (hp : 2 ≤ ω.period)
    {F₀ B₀ B₁ H : Diagram}
    (hF₀ : IsConnectedSkew F₀) (hB₀ : IsConnectedSkew B₀) (hB₁ : IsConnectedSkew B₁)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose F₀) = cellSchur H)
    (hI : IsConnectedSkew (SkewRibbonPeriod.interior F₀))
    {Y : CornerGluing.Diagram} {hY : CornerGluing.IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {q : ℕ} (hq : 0 < q) (ht : (c.top : ℕ) = q + ω.width)
    (hB₀span : q + ω.width = span (ω.compose B₀))
    (hB₁span : q + ω.width = span (ω.compose B₁))
    (hL : (span B₁ : ℤ) * ω.period + ω.widthZ <
      (minContent (SkewRibbonPeriod.interior F₀) - minContent F₀) * ω.period)
    (hU : (span B₁ : ℤ) * ω.period + ω.widthZ <
      (maxContent F₀ - maxContent (SkewRibbonPeriod.interior F₀)) * ω.period)
    (hPrime : CornerGluing.cellSchur (ω.compose B₁) (hω.isConnectedSkew_compose hB₁).1 =
      CornerGluing.cellSchur Y hY.1)
    (hPacket : TerminalOriginalLiftPacket c (ω.compose F₀) H (ω.compose B₀) (ω.compose B₁)) :
    ∃ cuts : TerminalCapCuts H (ω.compose B₁) q ω.width,
      ActualMeasuredTerminalSpectrum (ω.compose B₁) H q ω.width hq
        cuts.core.1 cuts.core.2 cuts.whole.1 cuts.whole.2 ∧
      ActualMeasuredTerminalSpectrum (rotate (ω.compose B₁)) (rotate H) q ω.width hq
        cuts.coreTurn.1 cuts.coreTurn.2 cuts.wholeTurn.1 cuts.wholeTurn.2 := by
  have hq₀ := native_grid_eq_of_anchor_span hω hB₀ hB₀span
  have hq₁ := native_grid_eq_of_anchor_span hω hB₁ hB₁span
  have hp0 := hω.period_pos
  have hwq : ω.width < q := by
    have htB := mul_le_mul_of_nonneg_right (span_pos hB₁) hp0.le
    rw [one_mul, hq₁] at htB
    have he : (ω.width : ℤ) < (q : ℤ) := lt_of_lt_of_le hω.2.2.1.2 htB
    exact_mod_cast he
  have hqn₀ : span B₀ * ω.period.toNat = q := by
    have he : ((span B₀ * ω.period.toNat : ℕ) : ℤ) = q := by
      rw [Nat.cast_mul, Int.toNat_of_nonneg hp0.le, hq₀]
    exact_mod_cast he
  have hqn₁ : span B₁ * ω.period.toNat = q := by
    have he : ((span B₁ * ω.period.toNat : ℕ) : ℤ) = q := by
      rw [Nat.cast_mul, Int.toNat_of_nonneg hp0.le, hq₁]
    exact_mod_cast he
  have hFspan : q + ω.width < span (ω.compose F₀) := by
    have hBound : minContent (SkewRibbonPeriod.interior F₀) ≤ maxContent F₀ := by
      obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (minContent_mem hI.2.1)
      have h := le_maxContent (content_mem_contents (Finset.mem_filter.mp hx).1)
      omega
    have hSp := span_eq_of_isConnectedSkew hF₀
    have hMul := mul_le_mul_of_nonneg_right
      (show minContent (SkewRibbonPeriod.interior F₀) - minContent F₀ ≤ (span F₀ : ℤ)
        by omega) hp0.le
    have hF := MarkedInner.span_compose_Z hω hF₀
    have hw : 0 ≤ ω.widthZ := Int.natCast_nonneg _
    have hZ : (q : ℤ) + (ω.width : ℤ) < (span (ω.compose F₀) : ℤ) := by
      have hBound' : (q : ℤ) + ω.widthZ <
          (minContent (SkewRibbonPeriod.interior F₀) - minContent F₀) * ω.period :=
        by simpa only [hq₁] using hL
      change (q : ℤ) + ω.widthZ < (span (ω.compose F₀) : ℤ)
      refine hBound'.trans_le (hMul.trans ?_)
      rw [hF]
      exact le_add_of_nonneg_right hw
    exact_mod_cast hZ
  have mCut := terminal_mate_native_cap_cuts_of_long_margins hω hp hF₀ hB₁
    hH hWhole hI hL hU
  rw [hqn₁] at mCut
  have hL₀ : (span B₀ : ℤ) * ω.period + ω.widthZ <
      (minContent (SkewRibbonPeriod.interior F₀) - minContent F₀) * ω.period := by
    rwa [hq₀, ← hq₁]
  have hU₀ : (span B₀ : ℤ) * ω.period + ω.widthZ <
      (maxContent F₀ - maxContent (SkewRibbonPeriod.interior F₀)) * ω.period := by
    rwa [hq₀, ← hq₁]
  have sCut := terminal_mate_native_cap_cuts_of_long_margins hω hp hF₀ hB₀
    (hω.isConnectedSkew_compose hF₀) rfl hI hL₀ hU₀
  rw [hqn₀] at sCut
  obtain ⟨hEdit, hEdit'⟩ :=
    terminal_native_edits_of_actual_long_margins hω hMode hp hF₀ hB₁ hI hB₁span hL hU
  obtain ⟨hr, hc, hr', hc'⟩ :=
    terminal_native_proper_end_flags_agree hω hMode hp hB₀ hB₁ hB₀span hB₁span
  exact ⟨mCut, terminal_original_paired_spectrum_of_native_packet hω hp
    hF₀ hB₀ hB₁ c hq hwq ht hB₀span hB₁span hFspan mCut sCut hPrime
    hEdit hEdit' hr hc hr' hc' hPacket⟩

/-- Transport only the anchor normalization in the original packet. The
source and the specified mate are unchanged, and both products retain
the same local lifts and the same actual cap match. -/
theorem terminal_original_packet_of_native_anchor_translations
    {Y : CornerGluing.Diagram} {hY : CornerGluing.IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY)
    {F H A N₀ N₁ : Diagram} (hN₀ : IsConnectedSkew N₀) (hN₁ : IsConnectedSkew N₁)
    (u v : ℤ × ℤ) (hA : A = translate u N₀) (hY₁ : Y = translate v N₁)
    (h : TerminalOriginalLiftPacket c F H A Y) :
    TerminalOriginalLiftPacket c F H N₀ N₁ := by
  have hA₀ : cellPhysicalCoframe A = cellPhysicalCoframe N₀ := by
    rw [hA]
    exact cellPhysicalCoframe_translate hN₀ u
  have hA₁ : cellPhysicalCoframe (rotate A) = cellPhysicalCoframe (rotate N₀) := by
    rw [hA, rotate_translate_eq]
    exact cellPhysicalCoframe_translate (isConnectedSkew_rotate hN₀) (-u)
  have hY₀ : cellPhysicalCoframe Y = cellPhysicalCoframe N₁ := by
    rw [hY₁]
    exact cellPhysicalCoframe_translate hN₁ v
  have hYR : cellPhysicalCoframe (rotate Y) = cellPhysicalCoframe (rotate N₁) := by
    rw [hY₁, rotate_translate_eq]
    exact cellPhysicalCoframe_translate (isConnectedSkew_rotate hN₁) (-v)
  unfold TerminalOriginalLiftPacket at h ⊢
  obtain ⟨ML, MU, SL, SU, hRead, hMatch⟩ := h
  refine ⟨ML, MU, SL, SU, ?_, hMatch⟩
  intro k hk
  simpa only [terminalPhysicalLowerProduct, terminalPhysicalUpperProduct,
    hA₀, hA₁, hY₀, hYR] using hRead k hk

/-- The original long-margin paired spectrum from the actual positioned
native anchors. The only equal-whole inputs are the original source/mate
whole and the selected connected anchor whole; the local cap packet and
both complete spectra are conclusions. -/
theorem terminal_original_paired_spectrum_of_positioned_native_anchors {ω : MarkedInner}
    (hω : ω.IsLegal) (hMode : TerminalCoherentMark ω) (hp : 2 ≤ ω.period)
    {F₀ B₀ B₁ H A Y : Diagram}
    (hF₀ : IsConnectedSkew F₀) (hB₀ : IsConnectedSkew B₀) (hB₁ : IsConnectedSkew B₁)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose F₀) = cellSchur H)
    (hI : IsConnectedSkew (SkewRibbonPeriod.interior F₀))
    {hY : CornerGluing.IsConnectedSkew Y} (c : SelectedCoordinate Y hY)
    (hA : A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior (ω.compose F₀)))
    (hB : Y ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior H))
    (hAf : CornerGluing.cellSchur Y hY.1 =
      CornerGluing.cellSchur A
        (CornerGluing.isSkew_component
          (CornerGluing.IsSkew.interior (hω.isConnectedSkew_compose hF₀).1) hA))
    (u v : ℤ × ℤ) (hA₀ : A = translate u (ω.compose B₀)) (hY₁ : Y = translate v (ω.compose B₁))
    {q : ℕ} (hq : 0 < q) (ht : (c.top : ℕ) = q + ω.width)
    (hlowF : ∀ C ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior (ω.compose F₀)),
      C ≠ A → CornerGluing.span C < (c.top : ℕ))
    (hlowH : ∀ C ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior H),
      C ≠ Y → CornerGluing.span C < (c.top : ℕ))
    (hL : (span B₁ : ℤ) * ω.period + ω.widthZ <
      (minContent (SkewRibbonPeriod.interior F₀) - minContent F₀) * ω.period)
    (hU : (span B₁ : ℤ) * ω.period + ω.widthZ <
      (maxContent F₀ - maxContent (SkewRibbonPeriod.interior F₀)) * ω.period)
    (hlF : (c.top : ℤ) < minContent A - minContent (ω.compose F₀))
    (huF : (c.top : ℤ) < (span (ω.compose F₀) : ℤ) -
      (minContent A - minContent (ω.compose F₀)) - (c.top : ℤ))
    (hlH : (c.top : ℤ) < minContent Y - minContent H)
    (huH : (c.top : ℤ) < (span H : ℤ) - (minContent Y - minContent H) - (c.top : ℤ)) :
    ∃ cuts : TerminalCapCuts H (ω.compose B₁) q ω.width,
      ActualMeasuredTerminalSpectrum (ω.compose B₁) H q ω.width hq
        cuts.core.1 cuts.core.2 cuts.whole.1 cuts.whole.2 ∧
      ActualMeasuredTerminalSpectrum (rotate (ω.compose B₁)) (rotate H) q ω.width hq
        cuts.coreTurn.1 cuts.coreTurn.2 cuts.wholeTurn.1 cuts.wholeTurn.2 := by
  have hF := hω.isConnectedSkew_compose hF₀
  have hN₀ := hω.isConnectedSkew_compose hB₀
  have hN₁ := hω.isConnectedSkew_compose hB₁
  have hAc : IsConnectedSkew A :=
    CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hF.1) hA
  have hYc : IsConnectedSkew Y := hY
  have hWh : CornerGluing.cellSchur (ω.compose F₀) hF.1 = CornerGluing.cellSchur H hH.1 :=
    (SkewRibbonPeriod.cellSchur_eq_corner hF).symm.trans
      (hWhole.trans (SkewRibbonPeriod.cellSchur_eq_corner hH))
  have hEq : cellSchur A = cellSchur Y := (SkewRibbonPeriod.cellSchur_eq_corner hAc).trans
    (hAf.symm.trans (SkewRibbonPeriod.cellSchur_eq_corner hYc).symm)
  have hSpan : span A = span Y := span_eq_of_cellSchur_eq hAc hYc hEq
  have hTop : q + ω.width = span Y := ht.symm.trans c.span_eq
  have hB₀span : q + ω.width = span (ω.compose B₀) := by
    rw [hTop, ← hSpan, hA₀, span_translate]
  have hB₁span : q + ω.width = span (ω.compose B₁) := by
    rw [hTop, hY₁, span_translate]
  have hPrime : CornerGluing.cellSchur (ω.compose B₁) hN₁.1 = CornerGluing.cellSchur Y hY.1 := by
    calc
      _ = CornerGluing.cellSchur (CornerGluing.translate v (ω.compose B₁))
          (CornerGluing.isSkew_translate v hN₁.1) :=
        (CornerGluing.cellSchur_translate (ω.compose B₁) hN₁.1 v).symm
      _ = _ := CornerGluing.cellSchur_congr hY₁.symm _ _
  have hPacket := terminal_original_actual_cap_packet c hF hH hWh hA hB hAf
    hlowF hlowH hlF huF hlH huH
  have hNative := terminal_original_packet_of_native_anchor_translations c
    hN₀ hN₁ u v hA₀ hY₁ hPacket
  exact terminal_original_paired_spectrum_of_actual_long_margins hω hMode hp
    hF₀ hB₀ hB₁ hH hWhole hI c hq ht hB₀span hB₁span hL hU hPrime hNative

end

end SkewRestorationBash
