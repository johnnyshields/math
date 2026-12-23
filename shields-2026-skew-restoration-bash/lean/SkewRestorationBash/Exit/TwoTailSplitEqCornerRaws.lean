/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitEqOwnerSpec
import SkewRestorationBash.Exit.TwoTailSplitEqOwnerSpecTurned

/-!
# The source corners at the offset `d` are the raw corners of the opposite caps, equal starts

At equal reader starts, the first-row entry of the forward source at the first pin and the offset
`d = w - cf` is the corner `(ct, w)` of the turned cap window, which is the raw private entry of the
turned source read at the positions `(ct, w)`; symmetrically, the turned source entry is the raw
entry of the forward source read at `(cf, w)`.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
open SkewCoframeRigidity.Coframe (CohField)

set_option maxHeartbeats 3200000 in
-- Both cap corners and both first-pin corners are identified in one context.
/-- **The source corners at the offset `d` are raw corners of the opposite caps.** -/
theorem tts_eq_source_corner_raws {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf ct : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hct : BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct)
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) (hq : cf.val = ct.val)
    (hcuts : TtsSplitCuts χ cf ct) (hcN : cf.val < N + 1) (hctN : ct.val < N + 1)
    (hwN : χ.ω.width < N + 1) (hdw : χ.ω.width - cf.val < χ.ω.width + 1) :
    noTailWindow (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
        (χ.ω.width + 1) 0 ⟨χ.ω.width - cf.val, hdw⟩ =
      ordinaryPrivateRaw (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) ⟨ct.val, hctN⟩
        ⟨χ.ω.width, hwN⟩ ∧
    noTailWindow (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
        (χ.ω.width + 1) 0 ⟨χ.ω.width - cf.val, hdw⟩ =
      ordinaryPrivateRaw (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) ⟨cf.val, hcN⟩
        ⟨χ.ω.width, hwN⟩ := by
  classical
  revert hcut hcutr cf ct hcf hct htf hst hq hcuts hcN hctN hdw
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  set F₀ := χ.ω.compose χ.D with hF₀
  intro hcut hcutr cf ct hcf hct htf hst hq hcuts hcN hctN hdw
  obtain ⟨r, y, hrS, hyS, hr0, hy0, hrs, hys, hrc, hcorner⟩ := tts_eq_source_owner_data hχ hW hHH
    hI hph ht0 hF hNF hFTop (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top hAE hcut hcutr
    hcf hct htf hst hq hcuts
  obtain ⟨hM, hw, hwp, hFspan, -, cF, cFr, -, -⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hF rfl
  have hN : N + 1 = M * p + w := hNF.symm.trans hFspan
  have hcf1 := cf.isLt
  have hct1 := ct.isLt
  have hcf0 := hcf.pos
  have hct0 := hct.pos
  have hcutF : HasPhysicalSquareCutBefore F₀ (w + 1) := hcut
  have hcutFr : HasPhysicalSquareCutBefore (rotate F₀) (w + 1) := hcutr
  have hfit : ∀ i, i < M → i * p + (w + 1) ≤ N + 1 := by
    intro i hi
    have := Nat.mul_le_mul_right p (show i + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hfit0' : 0 + (w + 1) ≤ N + 1 := by omega
  let Qs := padSource (cellProfile F₀).2 hFTop
  let Rsf := oneTailOriginalRead F₀ hF hNF false
  let Rst := oneTailOriginalRead F₀ hF hNF true
  have cutsOf : ∀ (D : Diagram) (g : OrdinaryRibbonGridCuts D M p w),
      HasPhysicalSquareCutBefore D (0 + (w + 1)) := by
    intro D g
    simpa [Nat.add_assoc] using g.2 0 (by omega)
  have cF' := cutsOf F₀ cF
  have cFr' := cutsOf (rotate F₀) cFr
  have hz0 : ∀ R : NoTailRead N, noTailWindow R 0 (w + 1) = noTailWindow R (0 * p) (w + 1) :=
    fun R => by rw [Nat.zero_mul]
  have hbSf : ∀ j, j < M → noTailWindow Rsf (j * p) (w + 1) = padWin (Qs false) (j * p) w :=
    fun j hj => (padWin_eq_band_false hF hNF hFTop (hfit j hj)).symm
  have hbSt : ∀ j, j < M → noTailWindow Rst (j * p) (w + 1) = padWin (Qs true) (j * p) w :=
    fun j hj => (padWin_eq_band_true hF hNF hFTop (hfit j hj)).symm
  have h0cut : HasPhysicalSquareCutBefore Rsf.diagram 0 := fun i =>
    ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩
  have h0cut' : HasPhysicalSquareCutBefore Rst.diagram 0 := fun i =>
    ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩
  let j₀ : Fin (w + 1) := ⟨w - cf.val, hdw⟩
  -- the turned cap corner is a raw entry of the turned read
  have hXc' : ∀ a : Fin (w + 1), a.val < ct.val →
      noTailWindow Rst 0 (w + 1) a (Fin.last w) = 0 := by
    intro a ha
    have hcapmap' := ordinary_one_tail_actual_cap_window_map Rst hN hwp hM cFr
      (OneTailActualCap.ofCut (rotate F₀) w hcutFr)
    have h1 := congrFun (congrFun hcapmap' a) (Fin.last w)
    rw [hz0 Rst]
    refine Eq.trans h1.symm ?_
    exact (congrArg positiveRawEmbedding ((hct.column hw).1 a ha)).trans (map_zero _)
  obtain ⟨hg', hwin'⟩ := ordinary_private_raw_window Rst hfit0' h0cut' cFr'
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
  have hXc : ∀ a : Fin (w + 1), a.val < cf.val →
      noTailWindow Rsf 0 (w + 1) a (Fin.last w) = 0 := by
    intro a ha
    have hcapmap := ordinary_one_tail_actual_cap_window_map Rsf hN hwp hM cF
      (OneTailActualCap.ofCut F₀ w hcutF)
    have h1 := congrFun (congrFun hcapmap a) (Fin.last w)
    rw [hz0 Rsf]
    refine Eq.trans h1.symm ?_
    exact (congrArg positiveRawEmbedding ((hcf.column hw).1 a ha)).trans (map_zero _)
  obtain ⟨hg, hwin⟩ := ordinary_private_raw_window Rsf hfit0' h0cut cF'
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
  refine ⟨?_, ?_⟩
  · have hsf1 : noTailWindow Rsf (1 * p) (w + 1) 0 j₀ =
        noTailWindow Rst 0 (w + 1) ct (Fin.last w) := by
      rw [hbSf 1 (by omega), hz0 Rst, hbSt 0 (by omega)]
      exact hrc j₀ ct (by change w - cf.val = w - ct.val; omega) rfl
    rw [Nat.one_mul] at hsf1
    rw [hsf1, hcorner_raw']
  · have hst1 : noTailWindow Rst (1 * p) (w + 1) 0 j₀ =
        noTailWindow Rsf 0 (w + 1) cf (Fin.last w) := by
      rw [hbSt 1 (by omega), hz0 Rsf, hbSf 0 (by omega)]
      exact hcorner j₀ cf rfl rfl
    rw [Nat.one_mul] at hst1
    rw [hst1, hcorner_raw]

end SkewRestorationBash
