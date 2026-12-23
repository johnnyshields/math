/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedSourceLiveDiff
import SkewRestorationBash.Exit.MixedMateHeadsTurnedLive
import SkewRestorationBash.Exit.MixedMateHeadsLive
import SkewRestorationBash.Exit.MixedMateHeads
import SkewRestorationBash.Exit.MixedSourceCapFlags
import SkewRestorationBash.Exit.MixedCapCuts
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpPair
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpCapWords
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpCandidateGap

/-!
# A live and a non-live interior window of the mixed (c) source differ in the same first row in
# both readings

For a source with a live pin `kL` and a non-live pin `kN` whose mirrors have the same bits, the
difference of the bands at `kN` and `kL` is the same in the forward and in the turned reading
(`mixed_c_source_live_diff_eq`).  Each difference is that of two heads read against the first cap of
its reading (`same_cap_diff_entries`), a first-row matrix whose first row is the logarithmic gradient
of the ratio of the two head determinants; the heads of the turned reading have the reflected flags
of those of the forward reading, so the determinants agree.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

/-- Reflected integer images of flags give reflected seats. -/
theorem reflect_mem_of_img {w : ℕ} (A B : Finset (Fin (w + 1)))
    (h : B.image (fun i : Fin (w + 1) => (i.val : ℤ)) =
      mixedReflectFlags (w : ℤ) (A.image fun i : Fin (w + 1) => (i.val : ℤ))) (i : Fin (w + 1)) :
    i ∈ B ↔ i.rev ∈ A := by
  rw [← fin_mem_img (S := B), ← fin_mem_img (S := A) (i := i.rev), h, mem_mixedReflectFlags,
    fin_rev_val]

theorem mixed_c_source_live_diff_eq {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    {kL kN : ℕ} (hkL : 0 < kL) (hkLM : kL < span χ.D) (hkN : 0 < kN) (hkNM : kN < span χ.D)
    (hbL : ordinarySourceLiveBit χ.D (kL : ℤ) = true)
    (hbN : ordinarySourceLiveBit χ.D (kN : ℤ) = false)
    (hbL' : ordinarySourceLiveBit χ.D ((span χ.D - kL : ℕ) : ℤ) = true)
    (hbN' : ordinarySourceLiveBit χ.D ((span χ.D - kN : ℕ) : ℤ) = false) :
    oneTailBand ⟨χ.ω.compose χ.D, hFTop⟩ χ.ω.period.toNat χ.ω.width kN -
        oneTailBand ⟨χ.ω.compose χ.D, hFTop⟩ χ.ω.period.toNat χ.ω.width kL =
      oneTailBand ⟨rotate (χ.ω.compose χ.D), hGr⟩ χ.ω.period.toNat χ.ω.width kN -
        oneTailBand ⟨rotate (χ.ω.compose χ.D), hGr⟩ χ.ω.period.toNat χ.ω.width kL := by
  classical
  obtain ⟨hM, hw, hwp, hFspan, -, cF, cFr, -, -⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hF (H := χ.ω.compose χ.D) rfl
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hM0 : 0 < span χ.D := by omega
  have hMp : 0 < span χ.D * χ.ω.period.toNat := Nat.mul_pos hM0 (by omega)
  have hwN : χ.ω.width < N + 1 := by omega
  have hrF : IsConnectedSkew (rotate (χ.ω.compose χ.D)) := isConnectedSkew_rotate hF
  have hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1) := by
    simpa [add_assoc] using cF.2 0 hM0
  have hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1) := by
    simpa [add_assoc] using cFr.2 0 hM0
  obtain ⟨cr1, cc1, cr2, cc2⟩ := mixed_c_source_cap_flags hχ hW hc hph hF hNF hFTop hwN hcut hcutr
  -- forward boards
  obtain ⟨hgL, BL, hBL, hQL⟩ := tts_read_band_board hF hFTop hN hwp cF hkL hkLM
  obtain ⟨hgN, BN, hBN, hQN⟩ := tts_read_band_board hF hFTop hN hwp cF hkN hkNM
  obtain ⟨hg', C, hC, -, hcr⟩ := tts_cap_board_words hF hFTop hN hwp hM0 cF
  obtain ⟨g, hgG, -⟩ := tts_gauge_series χ.ω.width
    (wholeCreationCoefficients (cellProfile (χ.ω.compose χ.D)).2 hFTop) hg'
  -- turned boards
  obtain ⟨hgL2, BL2, hBL2, hQL2⟩ := tts_read_band_board hrF hGr hN hwp cFr hkL hkLM
  obtain ⟨hgN2, BN2, hBN2, hQN2⟩ := tts_read_band_board hrF hGr hN hwp cFr hkN hkNM
  obtain ⟨hg2', C2, hC2, -, hcr2⟩ := tts_cap_board_words hrF hGr hN hwp hM0 cFr
  obtain ⟨g2, hgG2, -⟩ := tts_gauge_series χ.ω.width
    (wholeCreationCoefficients (cellProfile (rotate (χ.ω.compose χ.D))).2 hGr) hg2'
  -- flags of the heads
  obtain ⟨fLr, fLc⟩ := mixed_c_interior_flags_live hχ hW hc hI hph hkL hkLM hbL BL hBL
  obtain ⟨fNr, fNc⟩ := mixed_c_interior_flags hχ hW hc hI hph hkN hkNM hbN BN hBN
  obtain ⟨fLr2, fLc2⟩ := mixed_c_interior_flags_turned_live hχ hW hc hI hph hF hkL hkLM hbL' BL2 hBL2
  obtain ⟨fNr2, fNc2⟩ := mixed_c_interior_flags_turned hχ hW hc hI hph hF hkN hkNM hbN' BN2 hBN2
  -- flags of the caps
  have eCr : C.rows = (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut).rows := by
    ext x; rw [(hC x).1, (cap_flags_of_words hF hFTop hwN hcut x).1]
  have eCc : C.cols = (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut).cols := by
    ext x; rw [(hC x).2, (cap_flags_of_words hF hFTop hwN hcut x).2]
  have eCr2 : C2.rows = (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr).rows := by
    ext x; rw [(hC2 x).1, (cap_flags_of_words hrF hGr hwN hcutr x).1]
  have eCc2 : C2.cols = (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr).cols := by
    ext x; rw [(hC2 x).2, (cap_flags_of_words hrF hGr hwN hcutr x).2]
  have hCr_img : C.rows.image (fun i : Fin (χ.ω.width + 1) => (i.val : ℤ)) =
      (betaX χ.ω.W).erase s := by rw [eCr]; exact cr1
  have hCc_img : C.cols.image (fun i : Fin (χ.ω.width + 1) => (i.val : ℤ)) =
      (betaY χ.ω.W).erase 0 := by rw [eCc]; exact cc1
  have hCr2_img : C2.rows.image (fun i : Fin (χ.ω.width + 1) => (i.val : ℤ)) =
      mixedReflectFlags (χ.ω.width : ℤ) (betaY χ.ω.W) := by rw [eCr2]; exact cr2
  have hCc2_img : C2.cols.image (fun i : Fin (χ.ω.width + 1) => (i.val : ℤ)) =
      mixedReflectFlags (χ.ω.width : ℤ) ((insert t (betaX χ.ω.W)).erase (χ.ω.width : ℤ)) := by
    rw [eCc2]; exact cc2
  -- the caps are included in the heads
  have incL := incl_of_img C BL
    (by rw [hCr_img, fLr]; exact Finset.erase_subset _ _)
    (fun z hz hz0 => by
      rw [fLc] at hz
      rw [hCc_img]
      exact Finset.mem_erase.mpr ⟨hz0, hz⟩)
  have incN := incl_of_img C BN
    (by rw [hCr_img, fNr]; exact Finset.subset_insert _ _)
    (fun z hz hz0 => by
      rw [fNc] at hz
      rw [hCc_img]
      exact Finset.mem_erase.mpr ⟨hz0, hz⟩)
  have incL2 := incl_of_img C2 BL2
    (by rw [hCr2_img, fLr2])
    (fun z hz hz0 => by
      rw [fLc2, mem_mixedReflectFlags] at hz
      rw [hCc2_img, mem_mixedReflectFlags]
      exact Finset.mem_erase.mpr ⟨fun h => hz0 (by omega), Finset.mem_insert_of_mem hz⟩)
  have incN2 := incl_of_img C2 BN2
    (by rw [hCr2_img, fNr2])
    (fun z hz hz0 => by
      rw [fNc2, mem_mixedReflectFlags] at hz
      rw [hCc2_img, mem_mixedReflectFlags]
      refine Finset.mem_erase.mpr ⟨fun h => hz0 (by omega), ?_⟩
      rcases Finset.mem_insert.mp hz with h | h
      · exact Finset.mem_insert.mpr (Or.inl h)
      · exact Finset.mem_insert_of_mem (Finset.mem_of_mem_erase h))
  -- the bands in the gauge series of the cap
  have eL : oneTailBand ⟨χ.ω.compose χ.D, hFTop⟩ χ.ω.period.toNat χ.ω.width kL =
      normalizedInverse (capSeriesGauge χ.ω.width g) BL.physicalInverse := by rw [hQL, hgG]
  have eN : oneTailBand ⟨χ.ω.compose χ.D, hFTop⟩ χ.ω.period.toNat χ.ω.width kN =
      normalizedInverse (capSeriesGauge χ.ω.width g) BN.physicalInverse := by rw [hQN, hgG]
  have eL2 : oneTailBand ⟨rotate (χ.ω.compose χ.D), hGr⟩ χ.ω.period.toNat χ.ω.width kL =
      normalizedInverse (capSeriesGauge χ.ω.width g2) BL2.physicalInverse := by rw [hQL2, hgG2]
  have eN2 : oneTailBand ⟨rotate (χ.ω.compose χ.D), hGr⟩ χ.ω.period.toNat χ.ω.width kN =
      normalizedInverse (capSeriesGauge χ.ω.width g2) BN2.physicalInverse := by rw [hQN2, hgG2]
  have hcr' : (capSeriesGauge χ.ω.width g : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1))
      CohField) *ᵥ (Pi.single 0 1 : Fin (χ.ω.width + 1) → CohField) =
      creationColumn C.physicalInverse (physicalRawMatrix (χ.ω.width + 1)) (Pi.single 0 1) := by
    rw [hgG]; exact hcr
  have hcr2' : (capSeriesGauge χ.ω.width g2 : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1))
      CohField) *ᵥ (Pi.single 0 1 : Fin (χ.ω.width + 1) → CohField) =
      creationColumn C2.physicalInverse (physicalRawMatrix (χ.ω.width + 1)) (Pi.single 0 1) := by
    rw [hgG2]; exact hcr2
  have h0C : (0 : Fin (χ.ω.width + 1)) ∉ C.cols := fun h => by
    have := ((hC 0).2.mp h).1; simp at this
  have h0C2 : (0 : Fin (χ.ω.width + 1)) ∉ C2.cols := fun h => by
    have := ((hC2 0).2.mp h).1; simp at this
  -- the heads of the turned reading have the reflected flags
  have hdetL : BL2.toBias.coherentDet = BL.toBias.coherentDet :=
    reflected_det_eq BL BL2 (reflect_mem_of_img BL.cols BL2.rows (by rw [fLr2, fLc]))
      (reflect_mem_of_img BL.rows BL2.cols (by rw [fLc2, fLr]))
  have hdetN : BN2.toBias.coherentDet = BN.toBias.coherentDet :=
    reflected_det_eq BN BN2 (reflect_mem_of_img BN.cols BN2.rows (by rw [fNr2, fNc]))
      (reflect_mem_of_img BN.rows BN2.cols (by rw [fNc2, fNr]))
  ext i q
  rw [Matrix.sub_apply, Matrix.sub_apply, eN, eL, eN2, eL2]
  have e1 := same_cap_diff_entries g C BN BL hcr' h0C incN.1 incN.2 incL.1 incL.2 i q
  have e2 := same_cap_diff_entries g2 C2 BN2 BL2 hcr2' h0C2 incN2.1 incN2.2 incL2.1 incL2.2 i q
  rw [Matrix.sub_apply] at e1 e2
  rw [e1, e2, hdetL, hdetN]

end SkewRestorationBash
