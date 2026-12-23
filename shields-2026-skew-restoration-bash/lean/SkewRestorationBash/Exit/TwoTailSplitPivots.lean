/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedPivotsFinal
import SkewRestorationBash.Exit.TwoTailSplitOwnerData
import SkewRestorationBash.Exit.TwoTailSplitOwnerSpec
import SkewRestorationBash.Exit.TwoTailSplitOwnerSpecTurned
import SkewRestorationBash.Exit.TwoTailSplitCapBitSum
import SkewRestorationBash.Exit.TwoTailSplitCapBitSumTurned
import SkewRestorationBash.Exit.TwoTailSplitRowZero
/-!
# The three pivots of the split-zero short commutant test

Split-zero analog of `mixed_pivot_cap_corner` and `mixed_c_pivots_forward`, for either owner order.  At
the terminal offset `d` the first-row corner of `D = Z_f - Z_t` is nonzero (`MixedOwnerSpec`), row 0
of `D` vanishes above `d`, and the cap corner of `D` is nonzero; with the ceiling `hceil`, the last
entry of `D` in the row of the owner start of the first band is nonzero.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
  SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

local notation "inc" => positiveRawEmbedding

set_option maxHeartbeats 1600000 in
/-- **The cap-corner pivot of the split-zero mate, forward owner.**  At the corner `(c_f, w)` of the
pin-0 windows the two readings of the mate differ: the corners are raw entries whose residues are
minus the placed-prime indicators, which sum to one. -/
theorem tts_split_pivot_cap_corner {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf ct : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hct : BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct)
    (hlt : cf.val < ct.val)
    (hcuts : TtsSplitCuts χ cf ct)
    (U : Diagram) (hU : IsConnectedSkew U) (hcN : cf.val < N + 1) (hwN : χ.ω.width < N + 1)
    (hspanU : span U = χ.ω.width - cf.val)
    (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
      ⟨cf.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U)) :
    (noTailWindow (oneTailOriginalRead H hH hNH false) 0 (χ.ω.width + 1) -
        noTailWindow (oneTailOriginalRead H hH hNH true) 0 (χ.ω.width + 1)) cf
        (Fin.last χ.ω.width) ≠ 0 := by
  classical
  revert hcut hcutr cf ct hcf hct hlt hcuts hcN hwN hspanU hprime
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  set F₀ := χ.ω.compose χ.D with hF₀
  intro hcut hcutr cf ct hcf hct hlt hcuts hcN hwN hspanU hprime
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = M * p + w := hNF.symm.trans hFspan
  have hcf1 := cf.isLt
  have hcf0 := hcf.pos
  have hcw : cf.val < w := hcf.lt
  have hcutF : HasPhysicalSquareCutBefore F₀ (w + 1) := hcut
  have hcutFr : HasPhysicalSquareCutBefore (rotate F₀) (w + 1) := hcutr
  have hcutH : HasPhysicalSquareCutBefore H (w + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 (by omega)
  have hcutHr : HasPhysicalSquareCutBefore (rotate H) (w + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cHr.2 0 (by omega)
  have hωL : χ.ω.IsLegal := hχ.1.2.2.2
  have hω : χ.ω.IsLegalNonempty := ⟨hωL, hW⟩
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]; exact_mod_cast hχ.1.two_le_period
  have hfit : ∀ i, i < M → i * p + (w + 1) ≤ N + 1 := by
    intro i hi
    have := Nat.mul_le_mul_right p (show i + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hfit0' : 0 + (w + 1) ≤ N + 1 := by omega
  have hSchur : (cellProfile F₀).2.schur = (cellProfile H).2.schur :=
    (cellSchur_of_isConnectedSkew hF).symm.trans (hs.trans (cellSchur_of_isConnectedSkew hH))
  let Rmf := oneTailOriginalRead H hH hNH false
  let Rmt := oneTailOriginalRead H hH hNH true
  let Rsf := oneTailOriginalRead F₀ hF hNF false
  let Rst := oneTailOriginalRead F₀ hF hNF true
  let Qm := padSource (cellProfile H).2 hHTop
  let Qs := padSource (cellProfile F₀).2 hFTop
  have hNode : padWin (Qm false) (0 * p) w + padWin (Qm true) (0 * p) w =
      padWin (Qs false) (0 * p) w + padWin (Qs true) (0 * p) w :=
    padWin_add_eq (padded_whole_normalized_pair _ _ hFTop hHTop hSchur)
  have hbMf : noTailWindow Rmf (0 * p) (w + 1) = padWin (Qm false) (0 * p) w :=
    (padWin_eq_band_false hH hNH hHTop (hfit 0 (by omega))).symm
  have hbMt : noTailWindow Rmt (0 * p) (w + 1) = padWin (Qm true) (0 * p) w :=
    (padWin_eq_band_true hH hNH hHTop (hfit 0 (by omega))).symm
  have hbSf : noTailWindow Rsf (0 * p) (w + 1) = padWin (Qs false) (0 * p) w :=
    (padWin_eq_band_false hF hNF hFTop (hfit 0 (by omega))).symm
  have hbSt : noTailWindow Rst (0 * p) (w + 1) = padWin (Qs true) (0 * p) w :=
    (padWin_eq_band_true hF hNF hFTop (hfit 0 (by omega))).symm
  have hz0 : ∀ R : NoTailRead N, noTailWindow R 0 (w + 1) = noTailWindow R (0 * p) (w + 1) :=
    fun R => by rw [Nat.zero_mul]
  -- the mate caps' last columns vanish below the start of the forward cap
  have hPair := ordinary_one_tail_original_true_cap_pair hF hH hs hNF hNH hN hwp hM cF cFr cH cHr
    (OneTailActualCap.ofCut F₀ w hcutF) (OneTailActualCap.ofCut (rotate F₀) w hcutFr)
    (OneTailActualCap.ofCut H w hcutH) (OneTailActualCap.ofCut (rotate H) w hcutHr)
  have hvan := BlockCorner.pair_support_below_of_vanish hw _ _ _ _ hPair hcf
    (fun a ha => (hct.column hw).1 a (by omega))
  -- the corner entry of a window is the raw corner entry
  have cornerRaw : ∀ (R : NoTailRead N) (cap : OneTailActualCap R.diagram w),
      HasPhysicalSquareCutBefore R.diagram (0 + (w + 1)) →
      (∀ a : Fin (w + 1), a.val < cf.val →
        liveCapNormalized cap.physicalBoard.inverse cap.no_zero a (Fin.last w) = 0) →
      (hcm : (liveCapNormalized cap.physicalBoard.inverse cap.no_zero).map inc =
        oneTailBand R p w 0) →
      noTailWindow R 0 (w + 1) cf (Fin.last w) = ordinaryPrivateRaw R ⟨cf.val, hcN⟩ ⟨w, hwN⟩ := by
    intro R cap hcut hvanR hcm
    have hXc : ∀ a : Fin (w + 1), a.val < cf.val →
        noTailWindow R 0 (w + 1) a (Fin.last w) = 0 := by
      intro a ha
      have h1 := congrFun (congrFun hcm a) (Fin.last w)
      rw [hz0 R]
      refine Eq.trans h1.symm ?_
      exact (congrArg positiveRawEmbedding (hvanR a ha)).trans (map_zero _)
    have h0cut : HasPhysicalSquareCutBefore R.diagram 0 := fun i =>
      ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩
    obtain ⟨hg, hwin⟩ := ordinary_private_raw_window R hfit0' h0cut hcut
    have h1 := normalizedInverse_toeplitzGaugeUnit_last_inv hg
      ((ordinaryPrivateRaw R).submatrix (strideWindow hfit0') (strideWindow hfit0')) cf
      (fun b hb => by rw [← hwin]; exact hXc b hb)
    rw [hwin, h1]
    simp only [Matrix.submatrix_apply]
    congr 1 <;> exact Fin.ext (by simp [strideWindow])
  have hmf := cornerRaw Rmf (OneTailActualCap.ofCut H w hcutH)
    (by simpa [Rmf, oneTailOriginalRead] using hcutH)
    (fun a ha => (hvan a ha).1)
    (ordinary_one_tail_actual_cap_window_map Rmf hN hwp hM cH (OneTailActualCap.ofCut H w hcutH))
  have hmt := cornerRaw Rmt (OneTailActualCap.ofCut (rotate H) w hcutHr)
    (by simpa [Rmt, oneTailOriginalRead] using hcutHr)
    (fun a ha => (hvan a ha).2)
    (ordinary_one_tail_actual_cap_window_map Rmt hN hwp hM cHr
      (OneTailActualCap.ofCut (rotate H) w hcutHr))
  -- the local elements of the raw corner entries
  let cU : SelectedCoordinate U hU := (exists_selectedCoordinate hU).some
  have hspanU' : CornerGluing.span U = w - cf.val := hspanU
  have hc0 : 0 < cf.val := hcf0
  have hinj := private_physical_local_injective cU
  obtain ⟨zcf, hzcf, hrcf⟩ := ordinary_private_raw_span_residue cU Rmf hH ⟨cf.val, hcN⟩ ⟨w, hwN⟩
    hc0 (by change w = cf.val + CornerGluing.span U; rw [hspanU']; omega)
  obtain ⟨zct, hzct, hrct⟩ := ordinary_private_raw_span_residue cU Rmt (isConnectedSkew_rotate hH)
    ⟨cf.val, hcN⟩ ⟨w, hwN⟩ hc0
    (by change w = cf.val + CornerGluing.span U; rw [hspanU']; omega)
  have hbitsum := tts_split_cap_bit_sum hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop hcut hcutr
    hcf hct hlt hcuts U hU hcN hwN hspanU hprime
  intro h0
  rw [Matrix.sub_apply, sub_eq_zero] at h0
  have e : zcf = zct := hinj (by rw [hzcf, hzct, ← hmf, ← hmt, h0])
  have h2 := congrArg cU.regularResidue e
  rw [hrcf, hrct] at h2
  unfold placedBit at hbitsum
  exact bit_neg_contra _ _ hbitsum h2

set_option maxHeartbeats 1600000 in
/-- **The cap-corner pivot of the split-zero mate, turned owner.** -/
theorem tts_split_pivot_cap_corner_turned {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf ct : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hct : BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct)
    (hlt : ct.val < cf.val)
    (hcuts : TtsSplitCuts χ cf ct)
    (U : Diagram) (hU : IsConnectedSkew U) (hcN : ct.val < N + 1) (hwN : χ.ω.width < N + 1)
    (hspanU : span U = χ.ω.width - ct.val)
    (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
      ⟨ct.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U)) :
    (noTailWindow (oneTailOriginalRead H hH hNH false) 0 (χ.ω.width + 1) -
        noTailWindow (oneTailOriginalRead H hH hNH true) 0 (χ.ω.width + 1)) ct
        (Fin.last χ.ω.width) ≠ 0 := by
  classical
  revert hcut hcutr cf ct hcf hct hlt hcuts hcN hwN hspanU hprime
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  set F₀ := χ.ω.compose χ.D with hF₀
  intro hcut hcutr cf ct hcf hct hlt hcuts hcN hwN hspanU hprime
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = M * p + w := hNF.symm.trans hFspan
  have hct1 := ct.isLt
  have hct0 := hct.pos
  have hcw : ct.val < w := hct.lt
  have hcutF : HasPhysicalSquareCutBefore F₀ (w + 1) := hcut
  have hcutFr : HasPhysicalSquareCutBefore (rotate F₀) (w + 1) := hcutr
  have hcutH : HasPhysicalSquareCutBefore H (w + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 (by omega)
  have hcutHr : HasPhysicalSquareCutBefore (rotate H) (w + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cHr.2 0 (by omega)
  have hωL : χ.ω.IsLegal := hχ.1.2.2.2
  have hω : χ.ω.IsLegalNonempty := ⟨hωL, hW⟩
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]; exact_mod_cast hχ.1.two_le_period
  have hfit : ∀ i, i < M → i * p + (w + 1) ≤ N + 1 := by
    intro i hi
    have := Nat.mul_le_mul_right p (show i + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hfit0' : 0 + (w + 1) ≤ N + 1 := by omega
  have hSchur : (cellProfile F₀).2.schur = (cellProfile H).2.schur :=
    (cellSchur_of_isConnectedSkew hF).symm.trans (hs.trans (cellSchur_of_isConnectedSkew hH))
  let Rmf := oneTailOriginalRead H hH hNH false
  let Rmt := oneTailOriginalRead H hH hNH true
  let Rsf := oneTailOriginalRead F₀ hF hNF false
  let Rst := oneTailOriginalRead F₀ hF hNF true
  let Qm := padSource (cellProfile H).2 hHTop
  let Qs := padSource (cellProfile F₀).2 hFTop
  have hNode : padWin (Qm false) (0 * p) w + padWin (Qm true) (0 * p) w =
      padWin (Qs false) (0 * p) w + padWin (Qs true) (0 * p) w :=
    padWin_add_eq (padded_whole_normalized_pair _ _ hFTop hHTop hSchur)
  have hbMf : noTailWindow Rmf (0 * p) (w + 1) = padWin (Qm false) (0 * p) w :=
    (padWin_eq_band_false hH hNH hHTop (hfit 0 (by omega))).symm
  have hbMt : noTailWindow Rmt (0 * p) (w + 1) = padWin (Qm true) (0 * p) w :=
    (padWin_eq_band_true hH hNH hHTop (hfit 0 (by omega))).symm
  have hbSf : noTailWindow Rsf (0 * p) (w + 1) = padWin (Qs false) (0 * p) w :=
    (padWin_eq_band_false hF hNF hFTop (hfit 0 (by omega))).symm
  have hbSt : noTailWindow Rst (0 * p) (w + 1) = padWin (Qs true) (0 * p) w :=
    (padWin_eq_band_true hF hNF hFTop (hfit 0 (by omega))).symm
  have hz0 : ∀ R : NoTailRead N, noTailWindow R 0 (w + 1) = noTailWindow R (0 * p) (w + 1) :=
    fun R => by rw [Nat.zero_mul]
  -- the mate caps' last columns vanish below the start of the turned cap
  have hPair := ordinary_one_tail_original_true_cap_pair hF hH hs hNF hNH hN hwp hM cF cFr cH cHr
    (OneTailActualCap.ofCut F₀ w hcutF) (OneTailActualCap.ofCut (rotate F₀) w hcutFr)
    (OneTailActualCap.ofCut H w hcutH) (OneTailActualCap.ofCut (rotate H) w hcutHr)
  have hvan0 := fun a (ha : a.val < ct.val) => BlockCorner.pair_support_below_of_vanish hw _ _ _ _
    ((add_comm _ _).trans (hPair.trans (add_comm _ _))) hct
    (fun a' ha' => (hcf.column hw).1 a' (by omega)) a ha
  have hvan := fun a (ha : a.val < ct.val) => (⟨(hvan0 a ha).2, (hvan0 a ha).1⟩ :
    _ ∧ _)
  -- the corner entry of a window is the raw corner entry
  have cornerRaw : ∀ (R : NoTailRead N) (cap : OneTailActualCap R.diagram w),
      HasPhysicalSquareCutBefore R.diagram (0 + (w + 1)) →
      (∀ a : Fin (w + 1), a.val < ct.val →
        liveCapNormalized cap.physicalBoard.inverse cap.no_zero a (Fin.last w) = 0) →
      (hcm : (liveCapNormalized cap.physicalBoard.inverse cap.no_zero).map inc =
        oneTailBand R p w 0) →
      noTailWindow R 0 (w + 1) ct (Fin.last w) = ordinaryPrivateRaw R ⟨ct.val, hcN⟩ ⟨w, hwN⟩ := by
    intro R cap hcut hvanR hcm
    have hXc : ∀ a : Fin (w + 1), a.val < ct.val →
        noTailWindow R 0 (w + 1) a (Fin.last w) = 0 := by
      intro a ha
      have h1 := congrFun (congrFun hcm a) (Fin.last w)
      rw [hz0 R]
      refine Eq.trans h1.symm ?_
      exact (congrArg positiveRawEmbedding (hvanR a ha)).trans (map_zero _)
    have h0cut : HasPhysicalSquareCutBefore R.diagram 0 := fun i =>
      ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩
    obtain ⟨hg, hwin⟩ := ordinary_private_raw_window R hfit0' h0cut hcut
    have h1 := normalizedInverse_toeplitzGaugeUnit_last_inv hg
      ((ordinaryPrivateRaw R).submatrix (strideWindow hfit0') (strideWindow hfit0')) ct
      (fun b hb => by rw [← hwin]; exact hXc b hb)
    rw [hwin, h1]
    simp only [Matrix.submatrix_apply]
    congr 1 <;> exact Fin.ext (by simp [strideWindow])
  have hmf := cornerRaw Rmf (OneTailActualCap.ofCut H w hcutH)
    (by simpa [Rmf, oneTailOriginalRead] using hcutH)
    (fun a ha => (hvan a ha).1)
    (ordinary_one_tail_actual_cap_window_map Rmf hN hwp hM cH (OneTailActualCap.ofCut H w hcutH))
  have hmt := cornerRaw Rmt (OneTailActualCap.ofCut (rotate H) w hcutHr)
    (by simpa [Rmt, oneTailOriginalRead] using hcutHr)
    (fun a ha => (hvan a ha).2)
    (ordinary_one_tail_actual_cap_window_map Rmt hN hwp hM cHr
      (OneTailActualCap.ofCut (rotate H) w hcutHr))
  -- the local elements of the raw corner entries
  let cU : SelectedCoordinate U hU := (exists_selectedCoordinate hU).some
  have hspanU' : CornerGluing.span U = w - ct.val := hspanU
  have hc0 : 0 < ct.val := hct0
  have hinj := private_physical_local_injective cU
  obtain ⟨zcf, hzcf, hrcf⟩ := ordinary_private_raw_span_residue cU Rmf hH ⟨ct.val, hcN⟩ ⟨w, hwN⟩
    hc0 (by change w = ct.val + CornerGluing.span U; rw [hspanU']; omega)
  obtain ⟨zct, hzct, hrct⟩ := ordinary_private_raw_span_residue cU Rmt (isConnectedSkew_rotate hH)
    ⟨ct.val, hcN⟩ ⟨w, hwN⟩ hc0
    (by change w = ct.val + CornerGluing.span U; rw [hspanU']; omega)
  have hbitsum := tts_split_cap_bit_sum_turned hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop hcut
    hcutr hcf hct hlt hcuts U hU hcN hwN hspanU hprime
  intro h0
  rw [Matrix.sub_apply, sub_eq_zero] at h0
  have e : zcf = zct := hinj (by rw [hzcf, hzct, ← hmf, ← hmt, h0])
  have h2 := congrArg cU.regularResidue e
  rw [hrcf, hrct] at h2
  unfold placedBit at hbitsum
  exact bit_neg_contra _ _ hbitsum h2

set_option maxHeartbeats 3200000 in
/-- **The three pivots of the split-zero short commutant test, forward owner.**  At the terminal
offset `d = w - c_f` the first-row corner of `D = Z_f - Z_t` is nonzero (`MixedOwnerSpec`), row 0
of `D` vanishes above `d`, and the cap corner `(c_f, w)` of `D` is nonzero; with the ceiling `hceil`
(the first band agrees with the cap window at the corner `(c_f, w)`), the last entry of `D` in row
`c_f` of the first band is nonzero. -/
theorem tts_split_c_pivots_forward {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf ct : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hct : BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct)
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) (hlt : cf.val < ct.val)
    (hcuts : TtsSplitCuts χ cf ct)
    (U : Diagram) (hU : IsConnectedSkew U) (hcN : cf.val < N + 1) (hwN : χ.ω.width < N + 1)
    (hspanU : span U = χ.ω.width - cf.val)
    (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
      ⟨cf.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U))
    (hceil : ∀ σ : Bool,
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 1 cf
          (Fin.last χ.ω.width) =
        noTailWindow (oneTailOriginalRead H hH hNH σ) 0 (χ.ω.width + 1) cf (Fin.last χ.ω.width)) :
    (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1) 0
        ⟨χ.ω.width - cf.val, by omega⟩ ≠ 0 ∧
      (∀ b : Fin (χ.ω.width + 1), χ.ω.width - cf.val < b.val →
        (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
          oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1) 0 b = 0) ∧
      (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1)
        cf (Fin.last χ.ω.width) ≠ 0 := by
  classical
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hcf1 := cf.isLt
  have hct1 := ct.isLt
  have hcfw : cf.val < χ.ω.width := hcf.lt
  have hMp : 2 * χ.ω.period.toNat ≤ span χ.D * χ.ω.period.toNat := Nat.mul_le_mul_right _ hM
  obtain ⟨r, y, -, -, -, -, -, -, hspec⟩ := tts_split_owner_spec hχ hW hHH hI hph ht0 hF hNF hFTop hH hs
    hNH hHTop hAE hcut hcutr hcf hct htf hst hlt hcuts U hU hcN hwN hspanU hprime
  refine ⟨?_, ?_, ?_⟩
  · exact mixed_pivot_D0d hNH hH hHTop hspec (by omega) (by omega) (by omega)
  · intro b hb
    exact tts_split_pivot_D0hi hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE hcut hcutr hcf hct
      htf hst hcuts.1 hcuts.2 b (by omega)
  · have hp := tts_split_pivot_cap_corner hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop hcut hcutr hcf
      hct hlt hcuts U hU hcN hwN hspanU hprime
    rw [Matrix.sub_apply, hceil false, hceil true, ← Matrix.sub_apply]
    exact hp


set_option maxHeartbeats 3200000 in
/-- **The three pivots of the split-zero short commutant test, turned owner.**  At the terminal
offset `d = w - c_f` the first-row corner of `D = Z_f - Z_t` is nonzero (`MixedOwnerSpec`), row 0
of `D` vanishes above `d`, and the cap corner `(c_f, w)` of `D` is nonzero; with the ceiling `hceil`
(the first band agrees with the cap window at the corner `(c_f, w)`), the last entry of `D` in row
`c_f` of the first band is nonzero. -/
theorem tts_split_c_pivots_turned {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf ct : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hct : BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct)
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) (hlt : ct.val < cf.val)
    (hcuts : TtsSplitCuts χ cf ct)
    (U : Diagram) (hU : IsConnectedSkew U) (hcN : ct.val < N + 1) (hwN : χ.ω.width < N + 1)
    (hspanU : span U = χ.ω.width - ct.val)
    (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
      ⟨ct.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U))
    (hceil : ∀ σ : Bool,
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 1 ct
          (Fin.last χ.ω.width) =
        noTailWindow (oneTailOriginalRead H hH hNH σ) 0 (χ.ω.width + 1) ct (Fin.last χ.ω.width)) :
    (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1) 0
        ⟨χ.ω.width - ct.val, by omega⟩ ≠ 0 ∧
      (∀ b : Fin (χ.ω.width + 1), χ.ω.width - ct.val < b.val →
        (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
          oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1) 0 b = 0) ∧
      (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1)
        ct (Fin.last χ.ω.width) ≠ 0 := by
  classical
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hcf1 := cf.isLt
  have hct1 := ct.isLt
  have hctw : ct.val < χ.ω.width := hct.lt
  have hMp : 2 * χ.ω.period.toNat ≤ span χ.D * χ.ω.period.toNat := Nat.mul_le_mul_right _ hM
  obtain ⟨r, y, -, -, -, -, -, -, hspec⟩ := tts_split_owner_spec_turned hχ hW hHH hI hph ht0 hF hNF hFTop hH hs
    hNH hHTop hAE hcut hcutr hcf hct htf hst hlt hcuts U hU hcN hwN hspanU hprime
  refine ⟨?_, ?_, ?_⟩
  · exact mixed_pivot_D0d hNH hH hHTop hspec (by omega) (by omega) (by omega)
  · intro b hb
    exact tts_split_pivot_D0hi hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE hcut hcutr hcf hct
      htf hst hcuts.1 hcuts.2 b (by omega)
  · have hp := tts_split_pivot_cap_corner_turned hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop hcut hcutr hcf
      hct hlt hcuts U hU hcN hwN hspanU hprime
    rw [Matrix.sub_apply, hceil false, hceil true, ← Matrix.sub_apply]
    exact hp


end SkewRestorationBash
