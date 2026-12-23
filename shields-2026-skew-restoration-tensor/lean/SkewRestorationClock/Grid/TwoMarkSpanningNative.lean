/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/TwoMarkSpanningNative.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.TwoMarkPairSpanning
import SkewRestorationClock.Grid.BoardTransport
import SkewRestorationClock.Grid.FreeActionNativeWords
import SkewRestorationClock.Grid.TwoMarkNativeReflection

/-!
# Native flags at a spanning free pair

In the spanning case of `lem:native-pair`, reflect the companion block back to the other
physical head. Its padded inverse determines its selection, giving the two native heads
with the same marked inner.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Windows SkewRestorationClock.Compensation

private theorem headLists_of_internal_window {n p w j : ℕ} (P : Profile n)
    (hwin : j * p + (w + 1) ≤ Prof.span P + 1) (hpos : 0 < j * p)
    (hlt : j * p + w < Prof.span P) :
    headLists (wordX P.cells) (wordY P.cells) p w j =
      ((winSel (j * p) w hwin (properBoardPair P).I).image Fin.val,
        (winSel (j * p) w hwin (properBoardPair P).C).image Fin.val) := by
  apply Prod.ext
  · simpa only [properBoardPair, Finset.map_eq_image, Fin.valEmbedding_apply] using
      (winSel_rows_map P hwin hlt).symm
  · simpa only [properBoardPair, Finset.map_eq_image, Fin.valEmbedding_apply] using
      (winSel_cols_map P hwin hpos).symm

/-- At an internal cut window, a bare block equality determines both actual head lists. -/
theorem headLists_of_padded_block {n p w j : ℕ} (P : Profile n)
    (hpos : 0 < j * p) (hlt : j * p + w < Prof.span P)
    (c : IsCut (Prof.properPaddedInverse P) (j * p))
    (c' : IsCut (Prof.properPaddedInverse P) (j * p + (w + 1)))
    {Z : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} {CZ IZ : Finset (Fin (w + 1))}
    (hZ : IsPaddedInverse (mulMat w jtSeries) Z CZ IZ)
    (hEq : blk (Prof.properPaddedInverse P) (j * p) (j * p) (w + 1) = Z) :
    headLists (wordX P.cells) (wordY P.cells) p w j = (IZ.image Fin.val, CZ.image Fin.val) := by
  have hwin : j * p + (w + 1) ≤ Prof.span P + 1 := by omega
  have hblock := isPaddedInverse_blk (properBoardPair P).hL hwin c c'
  rw [hEq] at hblock
  obtain ⟨hC, hI⟩ := IsPaddedInverse.sel_unique hblock hZ
  change winSel (j * p) w hwin (properBoardPair P).C = CZ at hC
  change winSel (j * p) w hwin (properBoardPair P).I = IZ at hI
  rw [headLists_of_internal_window P hwin hpos hlt, hC, hI]

private theorem native_flags_of_bit {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ}
    {X : Finset ℕ × Finset ℕ} {e : ℤ} (he : e = 0 ∨ e = 1)
    (hX : X = slotHead cs s t R C e e) :
    X = slotHead cs s t R C 0 0 ∨ X = slotHead cs s t R C 1 1 := by
  rcases he with rfl | rfl
  · exact Or.inl hX
  · exact Or.inr hX

private theorem freeNative_of_spanning_companion {r p w M j : ℕ} (PH : Profile (r + 1))
    {ω : MarkedInner} (hω : ω.IsLegal) (hper : ω.period = p) (hwidth : ω.width = w)
    (hp : 2 ≤ p) (hsp : Prof.span PH = M * p + w) (hwin : WindowsAgree p ω.E PH.cells)
    (hj1 : 1 ≤ j) (hjM : j < M)
    (c' : IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)))
    (cT : IsCut (antiT (Prof.properPaddedInverse PH)) (j * p))
    (cT' : IsCut (antiT (Prof.properPaddedInverse PH)) (j * p + (w + 1)))
    {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ} (hb : IsBase cs s t R C)
    (hI : headLists (wordX PH.cells) (wordY PH.cells) p w 0 = slotHead cs s t R C 0 1)
    (hT : headLists (wordX PH.cells) (wordY PH.cells) p w M = slotHead cs s t R C 1 0)
    (hFirst : headLists (wordX PH.cells) (wordY PH.cells) p w j = slotHead cs s t R C 0 0 ∨
      headLists (wordX PH.cells) (wordY PH.cells) p w j = slotHead cs s t R C 1 1)
    {Z : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} {CZ IZ : Finset (Fin (w + 1))}
    (hZ : IsPaddedInverse (mulMat w jtSeries) Z CZ IZ) {e : ℤ} (he : e = 0 ∨ e = 1)
    (hFlags : (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t R C e e)
    (hComp : blk (antiT (Prof.properPaddedInverse PH)) (j * p) (j * p) (w + 1) = antiT Z) :
    FreeNative PH ω p M j ∧ FreeNative PH.rotate ω.rotate p M j ∧ FreeNative PH ω p M (M - j) := by
  subst w
  have hp0 : 0 < p := by omega
  have hj' : 1 ≤ M - j := by omega
  have hj'M : M - j < M := by omega
  have hgrid : (M - j) * p + j * p = M * p := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hjM.le]
  have cBack : IsCut (Prof.properPaddedInverse PH) ((M - j) * p) := by
    have h := Ribbon.isCut_antiT_of (antiT (Prof.properPaddedInverse PH))
      (d := (M - j) * p) (by omega)
      (by rw [show Prof.span PH + 1 - (M - j) * p = j * p + (ω.width + 1) by omega]; exact cT')
    rwa [antiT_antiT] at h
  have cBack' : IsCut (Prof.properPaddedInverse PH) ((M - j) * p + (ω.width + 1)) := by
    have h := Ribbon.isCut_antiT_of (antiT (Prof.properPaddedInverse PH))
      (d := (M - j) * p + (ω.width + 1)) (by omega)
      (by rw [show Prof.span PH + 1 - ((M - j) * p + (ω.width + 1)) = j * p by omega]; exact cT)
    rwa [antiT_antiT] at h
  have hEq : blk (Prof.properPaddedInverse PH) ((M - j) * p) ((M - j) * p) (ω.width + 1) = Z := by
    rw [blk_antiT _ (a := (M - j) * p) (a' := j * p) (ℓ := ω.width + 1) (by omega)] at hComp
    have h := congrArg antiT hComp
    simpa only [antiT_antiT] using h
  have hlast : (M - j) * p + ω.width < Prof.span PH := by
    have hjp := Nat.mul_pos (show 0 < j by omega) hp0
    omega
  have hHeads := headLists_of_padded_block PH (Nat.mul_pos (by omega) hp0) hlast cBack cBack' hZ hEq
  have hN₁ := freeNative_of_headLists hω hper hp hsp hwin hj1 hjM
    (by simpa only [Nat.add_assoc] using c') ⟨cs, s, t, R, C, hb, hI, hT, hFirst⟩
  have hN₂ := freeNative_of_headLists hω hper hp hsp hwin hj' hj'M
    (by simpa only [Nat.add_assoc] using cBack')
    ⟨cs, s, t, R, C, hb, hI, hT, native_flags_of_bit he (hHeads.trans hFlags)⟩
  have hNR := freeNative_rotate PH hω hper hp0 hsp cBack hN₂
  rw [show M - (M - j) = j by omega] at hNR
  exact ⟨hN₁, hNR, hN₂⟩

/-- **Spanning case of `lem:native-pair`.** At a doubly cut aligned pair with at least one nonzero
bare corner, both physical heads are native for the mate's mark. The second conjunct is the
companion in its own reading; the third is the same head at the reflected physical index. -/
theorem freeNative_pair_spanning_of_chart_twoMark {r p j : ℕ} {χ : Chart}
    {PF PH : Profile (r + 1)} (hχ : IsProperLegalOfPitch χ p) (hch : χ.IsChartOf PF.cells)
    (hS : PF.schur = PH.schur) {ω : MarkedInner} (hω : ω.IsLegal) (hper : ω.period = p)
    (hwin : WindowsAgree p ω.E PH.cells) (hwidth : χ.ω.width = ω.width)
    (hw : 0 < ω.width) (hj1 : 1 ≤ j) (hjM : j < span χ.D)
    (cP : IsCut (Prof.properPaddedInverse PH) (j * p))
    (cP' : IsCut (Prof.properPaddedInverse PH) (j * p + (ω.width + 1)))
    (cT : IsCut (antiT (Prof.properPaddedInverse PH)) (j * p))
    (cT' : IsCut (antiT (Prof.properPaddedInverse PH)) (j * p + (ω.width + 1)))
    (hcorner : blk (Prof.properPaddedInverse PH) (j * p) (j * p) (ω.width + 1) 0 (Fin.last ω.width) ≠ 0 ∨
      blk (antiT (Prof.properPaddedInverse PH)) (j * p) (j * p) (ω.width + 1) 0 (Fin.last ω.width) ≠ 0) :
    FreeNative PH ω p (span χ.D) j ∧ FreeNative PH.rotate ω.rotate p (span χ.D) j ∧
      FreeNative PH ω p (span χ.D) (span χ.D - j) := by
  obtain ⟨hspanF, _, _, hp, _⟩ := IsProperLegalOfPitch.span_data hχ hch
  have hsp : Prof.span PH = span χ.D * p + ω.width :=
    (span_eq_of_schur_eq' PH PF hS.symm).trans
      ((Prof.span_cells (P := PF)).symm.trans (by simpa only [hwidth] using hspanF))
  have hpos : 0 < j * p := Nat.mul_pos (by omega) (by omega)
  have hlt : j * p + ω.width < Prof.span PH := by
    have h := Nat.mul_lt_mul_of_pos_right hjM (show 0 < p by omega)
    omega
  have hwinJ : j * p + (ω.width + 1) ≤ Prof.span PH + 1 := by omega
  have hFeq : PF.cells = translate 0 PF.cells := by rw [translate_zero]
  rcases hcorner with hcorner | hcorner
  · obtain ⟨cs, s, t, R, C, hb, hI, hT, hBoth, hSpanning, _⟩ :=
      lem_native_pair_chart_twoMark hχ hch PF PH hS 0 hFeq hω hper hwin hwidth rfl rfl
        hj1 hjM hw cP cP' cT cT'
    obtain ⟨⟨e, he, hFlags, _⟩, e', he', hComp⟩ := hSpanning hcorner
    obtain ⟨Z, CZ, IZ, hZ, hZflags⟩ := hBoth e' he'
    have hHead := (headLists_of_internal_window PH hwinJ hpos hlt).trans hFlags
    exact freeNative_of_spanning_companion PH hω hper rfl hp hsp hwin hj1 hjM cP' cT cT'
      hb hI hT (native_flags_of_bit he hHead) hZ he' hZflags (hComp Z CZ IZ hZ hZflags).1
  · obtain ⟨cs, s, t, R, C, hb, hI, hT, hBoth, hSpanning⟩ :=
      lem_native_pair_chart_turned_twoMark hχ hch PF PH hS 0 hFeq hω hper hwin hwidth rfl rfl
        hj1 hjM hw cP cP' cT cT'
    obtain ⟨⟨e, he, hFlags⟩, e', he', hComp⟩ := hSpanning hcorner
    obtain ⟨Z, CZ, IZ, hZ, hZflags⟩ := hBoth e' he'
    have hspR : Prof.span PH.rotate = span χ.D * p + ω.width := (Domino.span_rotate_eq PH).trans hsp
    have hltR : j * p + ω.width < Prof.span PH.rotate := by rwa [Domino.span_rotate_eq]
    have hwR : j * p + (ω.width + 1) ≤ Prof.span PH.rotate + 1 := by omega
    have hspanD : span χ.rotate.D = span χ.D := SkewGluing.span_rotate
    rw [hspanD] at hT
    have hHead := (headLists_of_internal_window PH.rotate hwR hpos hltR).trans (hFlags hwR).1
    have hωR := MarkedInner.isLegal_rotate hω
    have hpR := (MarkedInner.period_rotate ω).trans hper
    have hwidthR := MarkedInner.width_rotate ω
    have hwinR : WindowsAgree p ω.rotate.E PH.rotate.cells := by
      have h := windowsAgree_rotate hω.1.1 PH.isConnectedSkew_cells hwin
      obtain ⟨u, hu⟩ := rotate_mate_cells PH (H := PH.cells) (v := 0)
        (by rw [SkewGluing.translate_zero])
      have h' := Domino.windowsAgree_translate_right (isConnectedSkew_rotate PH.isConnectedSkew_cells).2.1
        (-u) h
      rwa [hu, translate_translate_eq, neg_add_cancel, SkewGluing.translate_zero] at h'
    have hCompR := (blk_antiT_rotate PH (j * p) ω.width).trans (hComp Z CZ IZ hZ hZflags).1
    obtain ⟨hR, hP, _⟩ := freeNative_of_spanning_companion PH.rotate hωR hpR hwidthR hp hspR hwinR
      hj1 hjM ((isCut_antiT_iff_rotate PH).mp cT') ((isCut_antiT_rotate PH _).mpr cP)
      ((isCut_antiT_rotate PH _).mpr cP') hb hI hT (native_flags_of_bit he hHead) hZ he' hZflags hCompR
    have hMirror := freeNative_rotate PH.rotate hωR hpR (show 0 < p by omega)
      (by rw [hwidthR]; exact hspR) ((isCut_antiT_iff_rotate PH).mp cT) hR
    exact ⟨by simpa only [Profile.rotate_rotate, MarkedInner.rotate_rotate] using hP,
      hR, by simpa only [Profile.rotate_rotate, MarkedInner.rotate_rotate] using hMirror⟩

end SkewRestorationClock.Grid
