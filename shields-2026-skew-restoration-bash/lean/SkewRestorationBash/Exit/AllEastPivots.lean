/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailCapBits
import SkewRestorationBash.Exit.MateRowZero

/-!
# The two pivots of the all-east short commutant test

For the all-east one-tail source and its specified mate, at the terminal start `c` and span
`d = w - c`, the two readings of the mate differ at the first-row corner `(0, d)` of the first
interior band, and at the cap corner `(c, w)` of the first window.  Each corner entry, cleared by
the monic of the terminal prime, is regular with residue the negative placed-prime indicator; the
indicators of the two readings sum to one, so the residues of the two entries differ, and the
local embedding is injective.

The paper (`rs:interior-cap-separation`): "By \cref{subsec:private-suffix-e30} the actual row-zero
of \(D\) has highest nonzero input \(d\), of value \(1/\chi_T\), and its last column has
earliest nonzero output \(c\), of value \(-1/\chi_T\)".  The first pivot is `D_{0,d} ≠ 0` at the
first band.  The second is the cap-window corner; `D_{c,w} ≠ 0` at the first band follows when the
non-first rows of the change from the cap window to the first band vanish at the `d`-diagonal.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
open SkewCoframeRigidity.Coframe (CohField)

local notation "inc" => positiveRawEmbedding

theorem bit_cast_contra {K : Type*} [Field K] (P Q : Prop) [Decidable P] [Decidable Q]
    (hsum : (if P then (1 : ℤ) else 0) + (if Q then 1 else 0) = 1)
    (h : (((if P then 1 else 0 : ℤ)) : K) = (((if Q then 1 else 0 : ℤ)) : K)) : False := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ] at hsum h

theorem bit_neg_contra {K : Type*} [Field K] (P Q : Prop) [Decidable P] [Decidable Q]
    (hsum : (if P then (1 : ℤ) else 0) + (if Q then 1 else 0) = 1)
    (h : (if P then (-1 : K) else 0) = if Q then -1 else 0) : False := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ] at hsum h

set_option maxHeartbeats 800000 in
theorem mate_corner_pivots {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : OneTailAllEast χ) :
    ∃ c : Fin (χ.ω.width + 1),
      (∀ hcF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1),
        BlockCorner.ReaderStart (OneTailActualCap.ofCut _ χ.ω.width hcF) c) ∧
      0 < c.val ∧ c.val < χ.ω.width ∧
      (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1) 0
          ⟨χ.ω.width - c.val, by omega⟩ ≠ 0 ∧
      (noTailWindow (oneTailOriginalRead H hH hNH false) 0 (χ.ω.width + 1) -
        noTailWindow (oneTailOriginalRead H hH hNH true) 0 (χ.ω.width + 1))
          c (Fin.last χ.ω.width) ≠ 0 ∧
      (∀ (σ : Bool) (a : Fin (χ.ω.width + 1)), a.val < c.val →
        noTailWindow (oneTailOriginalRead H hH hNH σ) 0 (χ.ω.width + 1) a
          (Fin.last χ.ω.width) = 0) := by
  classical
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  set F₀ := χ.ω.compose χ.D with hF₀
  obtain ⟨c, U, hU, hspec⟩ := mate_first_row_bit_sum hχ hW hHH hI hph hshort hF hNF hFTop hH hs
    hNH hHTop hAE
  have hspec' := hspec
  obtain ⟨hcR, hstat, hc0, hcw, hspanU, cU, hbits⟩ := hspec
  obtain ⟨c', hcR', -, -, hXint, hcorner, hYeq, -, -, -, hSrc⟩ :=
    source_window_increments hχ hW hHH hI hph hshort hF hNF hFTop hAE
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = M * p + w := hNF.symm.trans hFspan
  have hMp : 0 < M * p := Nat.mul_pos (by omega) (by omega)
  have hcN : c.val < N + 1 := by omega
  have hwN : w < N + 1 := by omega
  have hcutF : HasPhysicalSquareCutBefore F₀ (w + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cF.2 0 (by omega)
  have hcutFr : HasPhysicalSquareCutBefore (rotate F₀) (w + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cFr.2 0 (by omega)
  have hcutH : HasPhysicalSquareCutBefore H (w + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 (by omega)
  have hcutHr : HasPhysicalSquareCutBefore (rotate H) (w + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cHr.2 0 (by omega)
  have hcc : c' = c := BlockCorner.ReaderStart.unique (hcR' hcutF) (hcR hcutF)
  subst hcc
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
  -- the supports of the last columns of the four caps
  obtain ⟨⟨c₀, hs₁'⟩, hs₂⟩ := BlockCorner.source_support_data hω hHH hp2 hχ.1.1 hph hshort hNF hw
    (OneTailActualCap.ofCut F₀ w hcutF) (OneTailActualCap.ofCut (rotate F₀) w hcutFr)
  have hPair := ordinary_one_tail_original_true_cap_pair hF hH hs hNF hNH hN hwp hM cF cFr cH cHr
    (OneTailActualCap.ofCut F₀ w hcutF) (OneTailActualCap.ofCut (rotate F₀) w hcutFr)
    (OneTailActualCap.ofCut H w hcutH) (OneTailActualCap.ofCut (rotate H) w hcutHr)
  have hvan := BlockCorner.pair_support_below hw _ _ _ _ hPair (hcR hcutF) hs₂
  -- the corner entry of a window is the raw corner entry
  have cornerRaw : ∀ (R : NoTailRead N) (cap : OneTailActualCap R.diagram w),
      HasPhysicalSquareCutBefore R.diagram (0 + (w + 1)) →
      (∀ a : Fin (w + 1), a.val < c'.val →
        liveCapNormalized cap.physicalBoard.inverse cap.no_zero a (Fin.last w) = 0) →
      (hcm : (liveCapNormalized cap.physicalBoard.inverse cap.no_zero).map inc =
        oneTailBand R p w 0) →
      noTailWindow R 0 (w + 1) c' (Fin.last w) = ordinaryPrivateRaw R ⟨c'.val, hcN⟩ ⟨w, hwN⟩ := by
    intro R cap hcut hvanR hcm
    have hXc : ∀ a : Fin (w + 1), a.val < c'.val →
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
      ((ordinaryPrivateRaw R).submatrix (strideWindow hfit0') (strideWindow hfit0')) c'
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
  have hsf := cornerRaw Rsf (OneTailActualCap.ofCut F₀ w hcutF)
    (by simpa [Rsf, oneTailOriginalRead] using hcutF)
    (fun a ha => ((hcR hcutF).column hw).1 a ha)
    (ordinary_one_tail_actual_cap_window_map Rsf hN hwp hM cF (OneTailActualCap.ofCut F₀ w hcutF))
  have hst : noTailWindow Rst 0 (w + 1) c' (Fin.last w) = 0 := by
    have hcm := ordinary_one_tail_actual_cap_window_map Rst hN hwp hM cFr
      (OneTailActualCap.ofCut (rotate F₀) w hcutFr)
    have h1 := congrFun (congrFun hcm c') (Fin.last w)
    rw [hz0 Rst]
    refine Eq.trans h1.symm ?_
    exact (congrArg positiveRawEmbedding (hs₂ c' hcw)).trans (map_zero _)
  -- the pair identity at the corner
  have hnode := congrFun (congrFun hNode c') (Fin.last w)
  simp only [Matrix.add_apply] at hnode
  have key : noTailWindow Rmf 0 (w + 1) c' (Fin.last w) +
      noTailWindow Rmt 0 (w + 1) c' (Fin.last w) =
      noTailWindow Rsf 0 (w + 1) c' (Fin.last w) := by
    rw [hz0 Rmf, hz0 Rmt, hz0 Rsf, hbMf, hbMt, hbSf, hnode, ← hbSt, ← hz0 Rst, hst, add_zero]
  -- the source corner at the first interior site is the cap corner
  have hspanU' : CornerGluing.span U = w - c'.val := hspanU
  let j₀ : Fin (w + 1) := ⟨w - c'.val, by omega⟩
  obtain ⟨hb1, hrest⟩ := hbits (by
      have := Nat.mul_le_mul_right p (show 1 ≤ M by omega)
      omega) (by
      have := Nat.mul_le_mul_right p (show 1 ≤ M by omega)
      omega)
  obtain ⟨zmf, zmt, zst, hzmf, hzmt, hrmf, hrmt, hzst, hzst_res⟩ := hrest j₀ rfl
  have hst0 : noTailWindow (oneTailOriginalRead F₀ hF hNF true) (1 * p) (w + 1) 0 j₀ =
      noTailWindow Rsf 0 (w + 1) c' (Fin.last w) := by
    have hbSt1 : noTailWindow Rst (1 * p) (w + 1) = padWin (Qs true) (1 * p) w :=
      (padWin_eq_band_true hF hNF hFTop (hfit 1 (by omega))).symm
    rw [hbSt1, hz0 Rsf, hbSf]
    exact hcorner j₀ c' rfl rfl
  -- the local elements of the raw corner entries
  have hinj := private_physical_local_injective cU
  obtain ⟨zcf, hzcf, hrcf⟩ := ordinary_private_raw_span_residue cU Rmf hH ⟨c'.val, hcN⟩ ⟨w, hwN⟩
    hc0 (by change w = c'.val + CornerGluing.span U; rw [hspanU']; omega)
  obtain ⟨zct, hzct, hrct⟩ := ordinary_private_raw_span_residue cU Rmt (isConnectedSkew_rotate hH)
    ⟨c'.val, hcN⟩ ⟨w, hwN⟩ hc0
    (by change w = c'.val + CornerGluing.span U; rw [hspanU']; omega)
  have hbitsum := mate_cap_bit_sum hχ hW hHH hI hph hshort hF hNF hFTop hH hs hNH hHTop hAE c' U hU
    hspec' hcN hwN
  have hlast : ∀ (σ : Bool) (a : Fin (w + 1)), a.val < c'.val →
      noTailWindow (oneTailOriginalRead H hH hNH σ) 0 (w + 1) a (Fin.last w) = 0 := by
    intro σ a ha
    cases σ
    · have hcm := ordinary_one_tail_actual_cap_window_map Rmf hN hwp hM cH
        (OneTailActualCap.ofCut H w hcutH)
      have h1 := congrFun (congrFun hcm a) (Fin.last w)
      rw [hz0 Rmf]
      refine Eq.trans h1.symm ?_
      exact (congrArg positiveRawEmbedding ((hvan a ha).1)).trans (map_zero _)
    · have hcm := ordinary_one_tail_actual_cap_window_map Rmt hN hwp hM cHr
        (OneTailActualCap.ofCut (rotate H) w hcutHr)
      have h1 := congrFun (congrFun hcm a) (Fin.last w)
      rw [hz0 Rmt]
      refine Eq.trans h1.symm ?_
      exact (congrArg positiveRawEmbedding ((hvan a ha).2)).trans (map_zero _)
  refine ⟨c', hcR, hc0, hcw, ?_, ?_, hlast⟩
  · intro h0
    rw [Matrix.sub_apply, sub_eq_zero] at h0
    have h0' : noTailWindow Rmf (1 * p) (w + 1) 0 j₀ = noTailWindow Rmt (1 * p) (w + 1) 0 j₀ := h0
    have e : zmf = zmt := hinj (by rw [hzmf, hzmt, h0'])
    have h2 := congrArg cU.regularResidue e
    rw [hrmf, hrmt, neg_inj] at h2
    unfold placedBit at hb1 h2
    exact bit_cast_contra _ _ hb1 h2
  · intro h0
    rw [Matrix.sub_apply, sub_eq_zero] at h0
    have e : zcf = zct := hinj (by rw [hzcf, hzct, ← hmf, ← hmt, h0])
    have h2 := congrArg cU.regularResidue e
    rw [hrcf, hrct] at h2
    unfold placedBit at hbitsum
    exact bit_neg_contra _ _ hbitsum h2

end SkewRestorationBash
