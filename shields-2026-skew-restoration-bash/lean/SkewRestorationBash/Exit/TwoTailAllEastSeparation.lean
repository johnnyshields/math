/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailAllEastWeights
import SkewRestorationBash.Exit.TwoTailAllEastPinWords
import SkewRestorationBash.Exit.RibbonOrdinaryAsymOpposite

/-!
# The separation invariant of the all-east mate

The paired true caps of the mate carry the same total flag weight as the paired source caps.  The
mate caps have the full rows and proper columns of heads of area \(|Z|\) and one extra column
each, \(u_-\) and \(u_+\); the source caps are the closed flags of the mark \(W\) with one row
deleted.  Since \(|Z| = |W| - s + t\), the extra columns satisfy
\[
 u_- + u_+ = t + (w - s).
\]

The paper (`rs:spanning-zero`): "Consequently \(u_-+u_+=t+(w-s)\), i.e. the displayed separation
invariant."

Sorry-free.
-/

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (rowSet colSet)
open SkewRibbonPeriod (betaX betaY)

/-- The area of a connected diagram is the sum of its row labels minus the sum of its column
labels. -/
theorem zsep_area {D : Diagram} {w : ℕ} (hD : IsConnectedSkew D) (hw : span D = w) :
    (∑ i ∈ betaX D, i) - ∑ i ∈ betaY D, i = (D.card : ℤ) := by
  let I := OneTailClosedFlags.ofSpan D hD hw
  have h := I.weight_eq_area hD
  have hR : (∑ i ∈ I.rows, (i.val : ℤ)) = ∑ i ∈ betaX D, i := by
    rw [← I.row_labels, Finset.sum_image (fun a _ b _ h => Fin.ext (Int.ofNat_inj.mp h))]
  have hC : (∑ i ∈ I.cols, (i.val : ℤ)) = ∑ i ∈ betaY D, i := by
    rw [← I.col_labels, Finset.sum_image (fun a _ b _ h => Fin.ext (Int.ofNat_inj.mp h))]
  rw [oneTailFlagWeight, hR, hC] at h
  exact h

/-- **The area of a spanning zero board.**  Deleting the row `s` and the column `t` from the full
flags of the mark changes the area by `t - s`. -/
theorem zsep_zero_board_area {W Z : Diagram} {w : ℕ} (hW : IsConnectedSkew W)
    (hZ : IsConnectedSkew Z) (hWw : span W = w) (hZw : span Z = w) {s t : ℤ}
    (hr : ordinaryFullRows Z = (ordinaryFullRows W).erase s)
    (hc : ordinaryFullCols Z = (ordinaryFullCols W).erase t)
    (hs : s ∈ betaX W) (ht : t ∈ betaY W) :
    (Z.card : ℤ) = (W.card : ℤ) - s + t := by
  have eX : betaX Z = (betaX W).erase s := by
    rw [asym_betaX_eq_fullRows hZ, hr, asym_betaX_eq_fullRows hW]
  have eY : betaY Z = (betaY W).erase t := by
    rw [asym_betaY_eq_fullCols hZ, hc, asym_betaY_eq_fullCols hW]
  have hAZ := zsep_area hZ hZw
  have hAW := zsep_area hW hWw
  rw [eX, eY, Finset.sum_erase_eq_sub hs, Finset.sum_erase_eq_sub ht] at hAZ
  omega

/-- The weight of a cap that omits one row of the closed flags of a connected diagram. -/
theorem zsep_omits_weight {D : Diagram} {w : ℕ} {A : OneTailClosedFlags D w}
    {C : OrdinaryGapBoard (rawBeforePole w)} {a : Fin (w + 1)} (h : A.OmitsRow C a)
    (hD : IsConnectedSkew D) : oneTailFlagWeight C.rows C.cols = (D.card : ℤ) - a.val := by
  have h0 : (0 : Fin (w + 1)) ∈ A.cols := by
    have hz : (0 : ℤ) ∈ betaY D := by
      change (0 : ℤ) ∈ Finset.univ.image (cellProfile D).2.zeta
      exact Finset.mem_image.mpr ⟨Fin.last (cellProfile D).1, Finset.mem_univ _,
        (cellProfile D).2.zeta_last⟩
    rw [← A.col_labels] at hz
    obtain ⟨i, hi, e⟩ := Finset.mem_image.mp hz
    have hi₀ : i = 0 := Fin.ext (Int.ofNat_inj.mp e)
    exact hi₀ ▸ hi
  have hr := Finset.sum_erase_add A.rows (fun i : Fin (w + 1) => (i.val : ℤ)) h.1
  have hc := Finset.sum_erase_add A.cols (fun i : Fin (w + 1) => (i.val : ℤ)) h0
  have hA := A.weight_eq_area hD
  rw [h.2.1, h.2.2]
  unfold oneTailFlagWeight at *
  simp only [Fin.val_zero, Nat.cast_zero, add_zero] at hc
  omega

set_option maxHeartbeats 800000 in
-- The assembly runs through the exported cap and window data.
/-- **The separation invariant of the all-east mate.**  At a pin that is zero in both readings of
the source, the first true cap and the turned true cap each have one extra column, and the two
extra columns sum to `t + (w - s)`. -/
theorem tts_allEast_extra_columns {H : Diagram} {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1))
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hlf : ordinarySourceLiveBit χ.D j = false)
    (hlt : ordinarySourceLiveBit (rotate χ.D) j = false) :
    ∃ uF uT : ℕ,
      uF ∈ (OneTailActualCap.ofCut H χ.ω.width hd₀).cols.map Fin.valEmbedding ∧
      uT ∈ (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).cols.map Fin.valEmbedding ∧
      (uF : ℤ) + uT = t + ((χ.ω.width : ℤ) - s) := by
  classical
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hp : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  obtain ⟨hZc, hZs, hZr, hZcol⟩ := spZ_spec χ.ω s t hTT.2.2
  have hZw : span (spZ χ.ω s t hTT.2.2) = χ.ω.width := hZs
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by rw [← hNF]; exact hSF
  have hMpos : 0 < span χ.D := by omega
  let αZ := ttAlpha (spZ χ.ω s t hTT.2.2) χ.ω.width
  have hαZ : noTailTopEval χ.ω.width (X - C αZ) =
      noTailPanelMonic (cellProfile (spZ χ.ω s t hTT.2.2)).2 :=
    ttAlpha_spec hZc hw0 (hZs.trans rfl)
  obtain ⟨m₀, m₁, U₀, U₁, hm, ⟨hshF, hshT⟩,
      ⟨hU₀, hU₁, -, -, hsp₀, hsp₁, hsch₀, hsch₁, -, -⟩, -⟩ :=
    tts_allEast_mate_pin_flags hχ hW hHH hI hH hs hph hTT hNF hNH αZ hαZ hj hjM hlf hlt hd₀ hd₁
  have hshF0 := hshF
  have hshT0 := hshT
  obtain ⟨-, -, -, uF, huF, -, hcolF⟩ := hshF
  obtain ⟨-, -, -, uT, huT, -, hcolT⟩ := hshT
  have hUs₀ : SkewCoframeRigidity.Coframe.span U₀ = χ.ω.width :=
    (betaRealize_span U₀ hU₀).symm.trans hsp₀
  have hUs₁ : SkewCoframeRigidity.Coframe.span U₁ = χ.ω.width :=
    (betaRealize_span U₁ hU₁).symm.trans hsp₁
  refine ⟨uF, uT, huF, huT, ?_⟩
  have wF := zero_cap_weight U₀ hU₀ hUs₀ hsp₀ (OneTailActualCap.ofCut H χ.ω.width hd₀) hshF0 uF huF
    hcolF
  have wT := zero_cap_weight U₁ hU₁ hUs₁ hsp₁ (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁)
    hshT0 uT huT hcolT
  -- the source caps
  have hc₀ : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cF.2 0 hMpos
  have hc₁ : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cFr.2 0 hMpos
  let A := OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hc₀
  let B := OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hc₁
  obtain ⟨a, b₀, ha, hb, h₀, h₁, -, -⟩ := two_tail_source_cap_flags hω hHH hp hD hph hTT.2.1 hNF A B
  have sA := zsep_omits_weight h₀ hWc
  have sB := zsep_omits_weight h₁ (isConnectedSkew_rotate hWc)
  rw [SkewGluing.Chart.card_rotate] at sB
  -- the pair of caps
  have hpair := ordinary_one_tail_original_true_cap_pair hF hH hs hNF hNH hN hpw hM cF cFr cH cHr
    A B (OneTailActualCap.ofCut H χ.ω.width hd₀) (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁)
  have hwt := ordinary_one_tail_paired_cap_weights A.physicalBoard B.physicalBoard
    (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
    (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard A.no_zero B.no_zero
    (OneTailActualCap.ofCut H χ.ω.width hd₀).no_zero
    (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).no_zero hpair
  -- the areas
  have cZ₀ := card_eq_of_cellSchur_eq (betaRealize_connected U₀ hU₀) hZc hsch₀
  have cZ₁ := card_eq_of_cellSchur_eq (betaRealize_connected U₁ hU₁) hZc hsch₁
  have hsW : s ∈ betaX χ.ω.W := by
    have hContacts := ordinary_source_hh_live_contacts hω hD hHH hp hph
    rw [SkewRibbonPeriod.mem_betaX_iff_Xw hWc]
    exact ⟨hph.1, by change s ≤ (χ.ω.width : ℤ); exact hph.2.1, hContacts.1⟩
  have htW : t ∈ betaY χ.ω.W := by
    have hContacts := ordinary_source_hh_live_contacts hω hD hHH hp hph
    rw [SkewRibbonPeriod.mem_betaY_iff_Yw hWc]
    exact ⟨hph.2.2.1, hph.2.2.2.1, hContacts.2⟩
  have hzb := zsep_zero_board_area hWc hZc rfl hZw hZr hZcol hsW htW
  have wF' : oneTailFlagWeight (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard.rows
      (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard.cols =
      ((betaRealize U₀ hU₀).card : ℤ) - uF := wF
  have wT' : oneTailFlagWeight (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard.rows
      (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard.cols =
      ((betaRealize U₁ hU₁).card : ℤ) - uT := wT
  have sA' : oneTailFlagWeight A.physicalBoard.rows A.physicalBoard.cols =
      (χ.ω.W.card : ℤ) - a.val := sA
  have sB' : oneTailFlagWeight B.physicalBoard.rows B.physicalBoard.cols =
      (χ.ω.W.card : ℤ) - b₀.val := sB
  rw [wF', wT', sA', sB'] at hwt
  omega

end SkewRestorationBash
