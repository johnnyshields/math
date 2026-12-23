/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitEqOwnerData
import SkewRestorationBash.Exit.TwoTailSplitOwnerSpec

/-!
# The owner data of the first edge of the split-zero source at equal reader starts

`tts_eq_owner_spec` is `tts_split_owner_spec` at equal reader starts, with the owner the terminal
prime of the forward cap and the hypothesis `hdist` that the turned cap corner is not a placed copy
of it.  The forward first-row entry at `d` is then the turned cap corner, which has no residue at the
owner prime, so `MixedOwnerSpec` holds with the same residues as in the strict case.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
open SkewCoframeRigidity.Coframe (CohField)

set_option maxHeartbeats 1600000 in
-- the proof assembles four reads, their residues and the cap corner in one context
/-- **The owner data from the mark, equal reader starts, owner the terminal prime of the forward
cap.**  The prime of the turned cap corner is a different prime. -/
theorem tts_eq_owner_spec {χ : Chart} {H : Diagram} {N : ℕ}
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
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) (hq : cf.val = ct.val)
    (hcuts : TtsSplitCuts χ cf ct)
    (U : Diagram) (hU : IsConnectedSkew U) (hcN : cf.val < N + 1) (hwN : χ.ω.width < N + 1)
    (hspanU : span U = χ.ω.width - cf.val)
    (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
      ⟨cf.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U))
    (hdist : ¬ OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
      ⟨cf.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U)) :
    ∃ r y : Fin (χ.ω.width + 1) → CohField,
      (padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
          (1 * χ.ω.period.toNat) χ.ω.width -
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
          (0 * χ.ω.period.toNat) χ.ω.width =
      Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) r) ∧
      (padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
          (1 * χ.ω.period.toNat) χ.ω.width -
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
          (0 * χ.ω.period.toNat) χ.ω.width =
      Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) y) ∧
      (∀ b, padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
        (0 * χ.ω.period.toNat) χ.ω.width 0 b = 0) ∧
      (∀ b, padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
        (0 * χ.ω.period.toNat) χ.ω.width 0 b = 0) ∧
      (∀ b : Fin (χ.ω.width + 1), χ.ω.width - cf.val < b.val → r b = 0) ∧
      (∀ b : Fin (χ.ω.width + 1), χ.ω.width - cf.val < b.val → y b = 0) ∧
      MixedOwnerSpec (χ := χ) hNH hH hHTop (χ.ω.width - cf.val) U hU
          (r ⟨χ.ω.width - cf.val, by omega⟩) (y ⟨χ.ω.width - cf.val, by omega⟩) := by
  classical
  obtain ⟨r, y, hrS, hyS, hr0, hy0, hrs, hys, hrc, hcorner⟩ := tts_eq_source_owner_data hχ hW hHH
    hI hph ht0 hF hNF hFTop (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top hAE hcut hcutr
    hcf hct htf hst hq hcuts
  have hstat := tts_split_mate_stationary_above_offset hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH
    hHTop
    hAE hcut hcutr hcf hct htf hst hcuts.1 hcuts.2
  have hinc := tts_split_source_window_increments_of_caps hχ hW hHH hI hph ht0 hF hNF hFTop hAE
    hcuts.1 hcuts.2
  revert hcut hcutr cf ct hcf hct htf hst hq hcuts hcN hwN hspanU hprime hdist hr0 hy0 hrs hys hrc
    hcorner hstat hinc hrS hyS r y
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  set F₀ := χ.ω.compose χ.D with hF₀
  intro hcut hcutr cf ct hcf hct htf hst hq hcuts hcN hwN hspanU hprime hdist r y hrS hyS hr0 hy0 hrs
    hys hrc hcorner hstat hinc
  refine ⟨r, y, hrS, hyS, hr0, hy0, hrs, hys, ?_⟩
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = M * p + w := hNF.symm.trans hFspan
  have hcf1 := cf.isLt
  have hct1 := ct.isLt
  have hcf0 := hcf.pos
  have hcfw := hcf.lt
  have hcutF : HasPhysicalSquareCutBefore F₀ (w + 1) := hcut
  have hdw : w - cf.val < w := by omega
  have hmax : max (w - cf.val) (w - ct.val) = w - cf.val := by omega
  rw [hmax] at hstat hinc
  have hGr : (cellProfile (rotate F₀)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead F₀ hF hNF true).top
  unfold MixedOwnerSpec
  refine ⟨fun j hj a b hab => hstat j hj a b hab, by omega, hdw, hspanU, ?_⟩
  have hd0 : 0 < p := by omega
  have hfit : ∀ i, i < M → i * p + (w + 1) ≤ N + 1 := by
    intro i hi
    have := Nat.mul_le_mul_right p (show i + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hfit1 : 1 * p + (w + 1) ≤ N + 1 := hfit 1 (by omega)
  have hfit0' : 0 + (w + 1) ≤ N + 1 := by omega
  let G := (cellProfile H).2
  let Gs := (cellProfile F₀).2
  let Rmf := oneTailOriginalRead H hH hNH false
  let Rmt := oneTailOriginalRead H hH hNH true
  let Rsf := oneTailOriginalRead F₀ hF hNF false
  let Rst := oneTailOriginalRead F₀ hF hNF true
  have cutsOf : ∀ (D : Diagram) (g : OrdinaryRibbonGridCuts D M p w),
      HasPhysicalSquareCutBefore D (0 + (w + 1)) ∧ HasPhysicalSquareCutBefore D (1 * p) ∧
        HasPhysicalSquareCutBefore D (1 * p + (w + 1)) := by
    intro D g
    refine ⟨?_, g.1 1 (by omega) (by omega), ?_⟩
    · simpa [Nat.add_assoc] using g.2 0 (by omega)
    · simpa only [Nat.add_assoc] using g.2 1 (by omega)
  let cU : SelectedCoordinate U hU := (exists_selectedCoordinate hU).some
  refine ⟨cU, fun h1 h2 => ?_⟩
  have hspanU' : CornerGluing.span U = w - cf.val := hspanU
  let j₀ : Fin (w + 1) := ⟨w - cf.val, by omega⟩
  have hj₀ : j₀.val = CornerGluing.span U := hspanU'.symm
  have hSchur : Gs.schur = G.schur :=
    (cellSchur_of_isConnectedSkew hF).symm.trans (hs.trans (cellSchur_of_isConnectedSkew hH))
  let Qm := padSource G hHTop
  let Qs := padSource Gs hFTop
  have hNode : ∀ j, padWin (Qm false) (j * p) w + padWin (Qm true) (j * p) w =
      padWin (Qs false) (j * p) w + padWin (Qs true) (j * p) w := fun j =>
    padWin_add_eq (padded_whole_normalized_pair Gs G hFTop hHTop hSchur)
  have hbMf : ∀ j, j < M → noTailWindow Rmf (j * p) (w + 1) = padWin (Qm false) (j * p) w :=
    fun j hj => (padWin_eq_band_false hH hNH hHTop (hfit j hj)).symm
  have hbMt : ∀ j, j < M → noTailWindow Rmt (j * p) (w + 1) = padWin (Qm true) (j * p) w :=
    fun j hj => (padWin_eq_band_true hH hNH hHTop (hfit j hj)).symm
  have hbSf : ∀ j, j < M → noTailWindow Rsf (j * p) (w + 1) = padWin (Qs false) (j * p) w :=
    fun j hj => (padWin_eq_band_false hF hNF hFTop (hfit j hj)).symm
  have hbSt : ∀ j, j < M → noTailWindow Rst (j * p) (w + 1) = padWin (Qs true) (j * p) w :=
    fun j hj => (padWin_eq_band_true hF hNF hFTop (hfit j hj)).symm
  obtain ⟨-, -, hSrc⟩ := hinc
  have dmf : ∀ i k : Fin (w + 1), i.val + (w - cf.val) < k.val →
      (padWin (Qm false) (1 * p) w - padWin (Qm false) (0 * p) w) i k = 0 := by
    intro i k h
    rw [Matrix.sub_apply, hstat 1 (by omega) i k h, sub_self]
  have dsf : ∀ i k : Fin (w + 1), i.val + (w - cf.val) < k.val →
      (padWin (Qs false) (1 * p) w - padWin (Qs false) (0 * p) w) i k = 0 := by
    intro i k h
    have := hSrc false 0 1 (by omega) i k h
    simpa using this
  have dst : ∀ i k : Fin (w + 1), i.val + (w - cf.val) < k.val →
      (padWin (Qs true) (1 * p) w - padWin (Qs true) (0 * p) w) i k = 0 := by
    intro i k h
    have := hSrc true 0 1 (by omega) i k h
    simpa using this
  have dmt : ∀ i k : Fin (w + 1), i.val + (w - cf.val) < k.val →
      (padWin (Qm true) (1 * p) w - padWin (Qm true) (0 * p) w) i k = 0 := by
    intro i k h
    have h1 := congrFun (congrFun (hNode 1) i) k
    have h0 := congrFun (congrFun (hNode 0) i) k
    have e1 := dmf i k h
    have e2 := dsf i k h
    have e3 := dst i k h
    simp only [Matrix.add_apply, Matrix.sub_apply] at h1 h0 e1 e2 e3 ⊢
    linear_combination h1 - h0 - e1 + e2 + e3
  have hz0 : ∀ R : NoTailRead N, noTailWindow R 0 (w + 1) = noTailWindow R (0 * p) (w + 1) :=
    fun R => by rw [Nat.zero_mul]
  have hcutR : ∀ (R : NoTailRead N) (Wb Wa : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField),
      noTailWindow R (1 * p) (w + 1) = Wb → noTailWindow R 0 (w + 1) = Wa →
      (∀ i k : Fin (w + 1), i.val + (w - cf.val) < k.val → (Wb - Wa) i k = 0) →
      BalancedPrivateUpperCut (CornerGluing.span U)
        (noTailWindow R (1 * p) (w + 1) - noTailWindow R 0 (w + 1)) := by
    intro R Wb Wa h1 h2 h i k hik
    rw [h1, h2]
    exact h i k (by rw [hspanU'] at hik; exact hik)
  have cH' := cutsOf H cH
  have cHr' := cutsOf (rotate H) cHr
  have cF' := cutsOf F₀ cF
  have cFr' := cutsOf (rotate F₀) cFr
  obtain ⟨zmf, hzmf, hrmf⟩ := first_row_corner_residue cU Rmf hH hfit1 (by omega)
    cH'.1 cH'.2.1 cH'.2.2
    (hcutR Rmf _ _ (hbMf 1 (by omega)) ((hz0 Rmf).trans (hbMf 0 (by omega))) dmf) j₀ hj₀
  obtain ⟨zmt, hzmt, hrmt⟩ := first_row_corner_residue cU Rmt (isConnectedSkew_rotate hH)
    hfit1 (by omega) cHr'.1 cHr'.2.1 cHr'.2.2
    (hcutR Rmt _ _ (hbMt 1 (by omega)) ((hz0 Rmt).trans (hbMt 0 (by omega))) dmt) j₀ hj₀
  obtain ⟨zsf, hzsf, hrsf⟩ := first_row_corner_residue cU Rsf hF hfit1 (by omega)
    cF'.1 cF'.2.1 cF'.2.2
    (hcutR Rsf _ _ (hbSf 1 (by omega)) ((hz0 Rsf).trans (hbSf 0 (by omega))) dsf) j₀ hj₀
  obtain ⟨zst, hzst, hrst⟩ := first_row_corner_residue cU Rst (isConnectedSkew_rotate hF)
    hfit1 (by omega) cFr'.1 cFr'.2.1 cFr'.2.2
    (hcutR Rst _ _ (hbSt 1 (by omega)) ((hz0 Rst).trans (hbSt 0 (by omega))) dst) j₀ hj₀
  have hinj := private_physical_local_injective cU
  have hnode1 := congrFun (congrFun (hNode 1) 0) j₀
  simp only [Matrix.add_apply] at hnode1
  have key : noTailWindow Rmf (1 * p) (w + 1) 0 j₀ + noTailWindow Rmt (1 * p) (w + 1) 0 j₀ =
      noTailWindow Rsf (1 * p) (w + 1) 0 j₀ + noTailWindow Rst (1 * p) (w + 1) 0 j₀ := by
    rw [hbMf 1 (by omega), hbMt 1 (by omega), hbSf 1 (by omega), hbSt 1 (by omega)]
    exact hnode1
  have hsum : zmf + zmt = zsf + zst := by
    apply hinj
    calc privatePhysicalLocal cU (zmf + zmt) =
          privatePhysicalLocal cU (selectedBirthMonic cU) *
            (noTailWindow Rmf (1 * p) (w + 1) 0 j₀ + noTailWindow Rmt (1 * p) (w + 1) 0 j₀) := by
          rw [map_add, hzmf, hzmt, mul_add]
      _ = privatePhysicalLocal cU (selectedBirthMonic cU) *
            (noTailWindow Rsf (1 * p) (w + 1) 0 j₀ + noTailWindow Rst (1 * p) (w + 1) 0 j₀) := by
          rw [key]
      _ = privatePhysicalLocal cU (zsf + zst) := by
          rw [map_add, hzsf, hzst, mul_add]
  have hres := congrArg cU.regularResidue hsum
  rw [map_add, map_add, hrmf, hrmt] at hres
  -- the source first-row entries
  have hrow : ∀ (σ : Bool) (v : Fin (w + 1) → CohField),
      padWin (Qs σ) (1 * p) w - padWin (Qs σ) (0 * p) w =
        Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField)) v →
      (∀ b, padWin (Qs σ) (0 * p) w 0 b = 0) →
      ∀ b, padWin (Qs σ) (1 * p) w 0 b = v b := by
    intro σ v hv h0 b
    have h1 := congrFun (congrFun hv 0) b
    rw [Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.single_eq_same, one_mul (v b)] at h1
    rw [h0 b, sub_zero] at h1
    exact h1
  have hsf0 : noTailWindow Rsf (1 * p) (w + 1) 0 j₀ = r j₀ := by
    rw [hbSf 1 (by omega)]; exact hrow false r hrS hr0 j₀
  have hst0 : noTailWindow Rst (1 * p) (w + 1) 0 j₀ = y j₀ := by
    rw [hbSt 1 (by omega)]; exact hrow true y hyS hy0 j₀
  -- the forward first-row entry at `d` is the corner of the turned cap
  have hct0 := hct.pos
  have hcutFr : HasPhysicalSquareCutBefore (rotate F₀) (w + 1) := hcutr
  have h0cut' : HasPhysicalSquareCutBefore Rst.diagram 0 := fun i =>
    ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩
  have hctN : ct.val < N + 1 := by omega
  have hsf1 : noTailWindow Rsf (1 * p) (w + 1) 0 j₀ =
      noTailWindow Rst 0 (w + 1) ct (Fin.last w) := by
    rw [hbSf 1 (by omega), hz0 Rst, hbSt 0 (by omega)]
    exact hrc j₀ ct (by change w - cf.val = w - ct.val; omega) rfl
  have hXc' : ∀ a : Fin (w + 1), a.val < ct.val →
      noTailWindow Rst 0 (w + 1) a (Fin.last w) = 0 := by
    intro a ha
    have hcapmap' := ordinary_one_tail_actual_cap_window_map Rst hN hwp hM cFr
      (OneTailActualCap.ofCut (rotate F₀) w hcutFr)
    have h1 := congrFun (congrFun hcapmap' a) (Fin.last w)
    rw [hz0 Rst]
    refine Eq.trans h1.symm ?_
    exact (congrArg positiveRawEmbedding ((hct.column hw).1 a ha)).trans (map_zero _)
  obtain ⟨hg', hwin'⟩ := ordinary_private_raw_window Rst hfit0' h0cut' cFr'.1
  have hcorner_raw' : noTailWindow Rst 0 (w + 1) ct (Fin.last w) =
      ordinaryPrivateRaw Rst ⟨ct.val, hctN⟩ ⟨w, hwN⟩ := by
    have h1 := normalizedInverse_toeplitzGaugeUnit_last_inv hg'
      ((ordinaryPrivateRaw Rst).submatrix (strideWindow hfit0') (strideWindow hfit0')) ct
      (fun b hb => by rw [← hwin']; exact hXc' b hb)
    rw [hwin', h1]
    simp only [Matrix.submatrix_apply]
    have e1 : strideWindow hfit0' ct = ⟨ct.val, hctN⟩ := Fin.ext (by simp [strideWindow])
    have e2 : strideWindow hfit0' (Fin.last w) = ⟨w, hwN⟩ := Fin.ext (by simp [strideWindow])
    rw [e1, e2]
  obtain ⟨zc', hzc', hrc'⟩ := ordinary_private_raw_span_residue cU Rst (isConnectedSkew_rotate hF)
    ⟨ct.val, hctN⟩ ⟨w, hwN⟩ hct0
    (by change w = ct.val + CornerGluing.span U; rw [hspanU']; omega)
  have hdist' : ¬ OrdinaryPlacedPrivatePrime Rst ⟨ct.val, hctN⟩ ⟨w, hwN⟩
      (CornerGluing.cellSchur U hU.1) := by
    have e : (⟨ct.val, hctN⟩ : Fin (N + 1)) = ⟨cf.val, hcN⟩ := Fin.ext hq.symm
    rw [e, (SkewRibbonPeriod.cellSchur_eq_corner hU).symm]
    exact hdist
  rw [if_neg hdist'] at hrc'
  have hzsf_eq : zsf = zc' := by
    apply hinj
    rw [hzsf, hzc', hsf1, hcorner_raw']
  have hzsf_res : cU.regularResidue zsf = 0 := by rw [hzsf_eq]; exact hrc'
  -- the cap corner
  have hst1 : noTailWindow Rst (1 * p) (w + 1) 0 j₀ =
      noTailWindow Rsf 0 (w + 1) cf (Fin.last w) := by
    rw [hbSt 1 (by omega), hz0 Rsf, hbSf 0 (by omega)]
    exact hcorner j₀ cf rfl rfl
  have hcapmap := ordinary_one_tail_actual_cap_window_map Rsf hN hwp hM cF
    (OneTailActualCap.ofCut F₀ w hcutF)
  have hXc : ∀ a : Fin (w + 1), a.val < cf.val →
      noTailWindow Rsf 0 (w + 1) a (Fin.last w) = 0 := by
    intro a ha
    have h1 := congrFun (congrFun hcapmap a) (Fin.last w)
    rw [hz0 Rsf]
    refine Eq.trans h1.symm ?_
    exact (congrArg positiveRawEmbedding ((hcf.column hw).1 a ha)).trans (map_zero _)
  have h0cut : HasPhysicalSquareCutBefore Rsf.diagram 0 := fun i =>
    ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩
  obtain ⟨hg, hwin⟩ := ordinary_private_raw_window Rsf hfit0' h0cut cF'.1
  have hcorner_raw : noTailWindow Rsf 0 (w + 1) cf (Fin.last w) =
      ordinaryPrivateRaw Rsf ⟨cf.val, hcN⟩ ⟨w, hwN⟩ := by
    have h1 := normalizedInverse_toeplitzGaugeUnit_last_inv hg
      ((ordinaryPrivateRaw Rsf).submatrix (strideWindow hfit0') (strideWindow hfit0')) cf
      (fun b hb => by rw [← hwin]; exact hXc b hb)
    rw [hwin, h1]
    simp only [Matrix.submatrix_apply]
    have e1 : strideWindow hfit0' cf = ⟨cf.val, hcN⟩ := Fin.ext (by simp [strideWindow])
    have e2 : strideWindow hfit0' (Fin.last w) = ⟨w, hwN⟩ := Fin.ext (by simp [strideWindow])
    rw [e1, e2]
  obtain ⟨zc, hzc, hrc⟩ := ordinary_private_raw_span_residue cU Rsf hF ⟨cf.val, hcN⟩ ⟨w, hwN⟩
    hcf0 (by change w = cf.val + CornerGluing.span U; rw [hspanU']; omega)
  have hπ : CornerGluing.cellSchur U hU.1 = cellSchur U :=
    (SkewRibbonPeriod.cellSchur_eq_corner hU).symm
  have hzst_eq : zst = zc := by
    apply hinj
    rw [hzst, hzc, hst1, hcorner_raw]
  rw [if_pos (by rw [hπ]; exact hprime)] at hrc
  have hzst_res : cU.regularResidue zst = -1 := by rw [hzst_eq]; exact hrc
  rw [hzsf_res, hzst_res] at hres
  have hπ' : CornerGluing.cellSchur U hU.1 = cellSchur U := hπ
  have e3 : (((placedBit Rmf (strideWindow hfit1 0) (strideWindow hfit1 j₀)
      (CornerGluing.cellSchur U hU.1) + placedBit Rmt (strideWindow hfit1 0)
      (strideWindow hfit1 j₀) (CornerGluing.cellSchur U hU.1) : ℤ)) : OtherField cU.top) = 1 := by
    push_cast
    linear_combination -hres
  refine ⟨by rw [← hπ']; exact_mod_cast e3, fun j₀' hj₀' => ?_⟩
  have hjj : j₀' = j₀ := Fin.ext hj₀'
  subst hjj
  rw [hπ] at hrmf hrmt
  refine ⟨zmf, zmt, zsf, zst, hzmf, hzmt, ?_, ?_, hrmf, hrmt, ?_, ?_⟩
  · rw [hzsf, hsf0]
  · rw [hzst, hst0]
  · rw [hzsf_res, hzst_res]; ring
  · rw [hzsf_res, zero_mul]

end SkewRestorationBash
