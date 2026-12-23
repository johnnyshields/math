/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitEqCapBitSum
import SkewRestorationBash.Exit.TwoTailSplitCapBitSumTurned

/-!
# The cap bit sum of the split-zero source at equal reader starts, turned owner

`tts_eq_cap_bit_sum_turned` is `tts_split_cap_bit_sum_turned` at equal reader starts: the forward cap
corner is not a placed copy of the owner prime.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
open SkewCoframeRigidity.Coframe (CohField)

local notation "inc" => positiveRawEmbedding

set_option maxHeartbeats 1600000 in
-- the proof assembles four caps, their windows and the private residues in one context
/-- **The cap corner bits of the mixed mate sum to one.** -/
theorem tts_eq_cap_bit_sum_turned {χ : Chart} {H : Diagram} {N : ℕ}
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
    (hcq : cf.val = ct.val)
    (hcuts : TtsSplitCuts χ cf ct)
    (U : Diagram) (hU : IsConnectedSkew U) (hcN : ct.val < N + 1) (hwN : χ.ω.width < N + 1)
    (hspanU : span U = χ.ω.width - ct.val)
    (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
      ⟨ct.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U))
    (hdist : ¬ OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
      ⟨ct.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U)) :
    placedBit (oneTailOriginalRead H hH hNH false) ⟨ct.val, hcN⟩ ⟨χ.ω.width, hwN⟩
        (CornerGluing.cellSchur U hU.1) +
      placedBit (oneTailOriginalRead H hH hNH true) ⟨ct.val, hcN⟩ ⟨χ.ω.width, hwN⟩
        (CornerGluing.cellSchur U hU.1) = 1 := by
  classical
  revert hcut hcutr cf ct hcf hct hcq hcuts hcN hwN hspanU hprime hdist
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  set F₀ := χ.ω.compose χ.D with hF₀
  intro hcut hcutr cf ct hcf hct hcq hcuts hcN hwN hspanU hprime hdist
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
  have hst := cornerRaw Rst (OneTailActualCap.ofCut (rotate F₀) w hcutFr)
    (by simpa [Rst, oneTailOriginalRead] using hcutFr)
    (fun a ha => ((hct).column hw).1 a ha)
    (ordinary_one_tail_actual_cap_window_map Rst hN hwp hM cFr
      (OneTailActualCap.ofCut (rotate F₀) w hcutFr))
  have hsf := cornerRaw Rsf (OneTailActualCap.ofCut F₀ w hcutF)
    (by simpa [Rsf, oneTailOriginalRead] using hcutF)
    (fun a ha => (hcf.column hw).1 a (by omega))
    (ordinary_one_tail_actual_cap_window_map Rsf hN hwp hM cF (OneTailActualCap.ofCut F₀ w hcutF))
  -- the pair identity at the corner
  have hnode := congrFun (congrFun hNode ct) (Fin.last w)
  simp only [Matrix.add_apply] at hnode
  have key : noTailWindow Rmf 0 (w + 1) ct (Fin.last w) +
      noTailWindow Rmt 0 (w + 1) ct (Fin.last w) =
      noTailWindow Rst 0 (w + 1) ct (Fin.last w) + noTailWindow Rsf 0 (w + 1) ct (Fin.last w) := by
    rw [hz0 Rmf, hz0 Rmt, hz0 Rst, hz0 Rsf, hbMf, hbMt, hbSt, hbSf]
    linear_combination hnode
  -- the local elements of the raw corner entries
  let cU : SelectedCoordinate U hU := (exists_selectedCoordinate hU).some
  have hspanU' : CornerGluing.span U = w - ct.val := hspanU
  have hc0 : 0 < ct.val := hct0
  have hinj := private_physical_local_injective cU
  obtain ⟨zc, hzc, hrc⟩ := ordinary_private_raw_span_residue cU Rst (isConnectedSkew_rotate hF)
    ⟨ct.val, hcN⟩ ⟨w, hwN⟩
    hc0 (by change w = ct.val + CornerGluing.span U; rw [hspanU']; omega)
  have hπ : CornerGluing.cellSchur U hU.1 = cellSchur U :=
    (SkewRibbonPeriod.cellSchur_eq_corner hU).symm
  rw [if_pos (by rw [hπ]; exact hprime)] at hrc
  obtain ⟨zc', hzc', hrc'⟩ := ordinary_private_raw_span_residue cU Rsf hF ⟨ct.val, hcN⟩ ⟨w, hwN⟩
    hc0 (by change w = ct.val + CornerGluing.span U; rw [hspanU']; omega)
  have hdist' : ¬ OrdinaryPlacedPrivatePrime Rsf ⟨ct.val, hcN⟩ ⟨w, hwN⟩
      (CornerGluing.cellSchur U hU.1) := by
    rw [hπ]; exact hdist
  rw [if_neg hdist'] at hrc'
  obtain ⟨zcf, hzcf, hrcf⟩ := ordinary_private_raw_span_residue cU Rmf hH ⟨ct.val, hcN⟩ ⟨w, hwN⟩
    hc0 (by change w = ct.val + CornerGluing.span U; rw [hspanU']; omega)
  obtain ⟨zct, hzct, hrct⟩ := ordinary_private_raw_span_residue cU Rmt (isConnectedSkew_rotate hH)
    ⟨ct.val, hcN⟩ ⟨w, hwN⟩ hc0
    (by change w = ct.val + CornerGluing.span U; rw [hspanU']; omega)
  have hsum : zcf + zct = zc + zc' := by
    apply hinj
    rw [map_add, map_add, hzcf, hzct, hzc, hzc', ← hmf, ← hmt, ← hst, ← hsf, ← mul_add, ← mul_add, key]
  have hres := congrArg cU.regularResidue hsum
  rw [map_add, map_add, hrcf, hrct, hrc, hrc'] at hres
  unfold placedBit
  have hq : ∀ (P : Prop) [Decidable P],
      ((if P then -1 else 0 : OtherField cU.top)) =
        -(((if P then 1 else 0 : ℤ)) : OtherField cU.top) := by
    intro P _
    split_ifs <;> simp
  rw [hq, hq] at hres
  have hcast : ((((if OrdinaryPlacedPrivatePrime Rmf ⟨ct.val, hcN⟩ ⟨w, hwN⟩
        (CornerGluing.cellSchur U hU.1) then 1 else 0 : ℤ) +
      (if OrdinaryPlacedPrivatePrime Rmt ⟨ct.val, hcN⟩ ⟨w, hwN⟩
        (CornerGluing.cellSchur U hU.1) then 1 else 0 : ℤ) : ℤ)) : OtherField cU.top) =
      ((1 : ℤ) : OtherField cU.top) := by
    rw [Int.cast_add, Int.cast_one]
    linear_combination -hres
  exact_mod_cast hcast


end SkewRestorationBash
