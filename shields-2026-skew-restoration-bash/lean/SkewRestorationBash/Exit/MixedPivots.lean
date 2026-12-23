/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedFirstEdgePair
import SkewRestorationBash.Exit.AllEastPivots
import SkewRestorationBash.Exit.MixedMateStationary
import SkewRestorationBash.Exit.MixedMateHeads
import SkewRestorationBash.Exit.MixedCapMoveInputs

/-!
# The pivots of the mixed (c) short commutant test

`D_{0,d} \ne 0`: the two readings' first-row corner entries of the first interior band are local
elements with residues minus their placed-prime indicators, which sum to one
(`mixed_pivot_D0d`, from `MixedOwnerSpec`).  Row 0 of each interior band, and so of
\(D=Z_f-Z_t\), vanishes above the terminal offset (`mixed_pivot_row0_above`,
`mixed_pivot_D0hi`): the forward window is stationary above the offset, the source windows are
stationary above it in both readings, the paired window sums are conserved, and the first rows of
the pin-0 windows vanish (`cap_band_row_zero`).

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
open SkewCoframeRigidity.Coframe (CohField)

/-- **The pivot `D_{0,d} ≠ 0` of the mixed (c) mate.**  The two readings' first-row corner entries
of the first interior band at the terminal offset `d` are local elements whose residues are minus
their placed-prime indicators; the indicators sum to one, so the residues differ and the entries
differ. -/
theorem mixed_pivot_D0d {χ : Chart} {H : Diagram} {N : ℕ}
    (hNH : span H = N + 1) (hH : IsConnectedSkew H)
    (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    {d : ℕ} {U : Diagram} {hU : IsConnectedSkew U} {ρ σ : CohField}
    (hspec : MixedOwnerSpec (χ := χ) hNH hH hHTop d U hU ρ σ) (hdw : d < χ.ω.width + 1)
    (h1 : 1 * χ.ω.period.toNat < N + 1) (h2 : 1 * χ.ω.period.toNat + d < N + 1) :
    (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1) 0
        ⟨d, hdw⟩ ≠ 0 := by
  classical
  obtain ⟨-, hd0, hdw', hspanU, cU, hbits⟩ := hspec
  obtain ⟨hsum, hz⟩ := hbits h1 h2
  obtain ⟨zmf, zmt, zsf, zst, hzmf, hzmt, -, -, hrmf, hrmt, -, -⟩ := hz ⟨d, hdw⟩ rfl
  have hinj := private_physical_local_injective cU
  intro h0
  rw [Matrix.sub_apply, sub_eq_zero] at h0
  have h0' : noTailWindow (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat)
      (χ.ω.width + 1) 0 ⟨d, hdw⟩ =
      noTailWindow (oneTailOriginalRead H hH hNH true) (1 * χ.ω.period.toNat)
      (χ.ω.width + 1) 0 ⟨d, hdw⟩ := h0
  have e : zmf = zmt := hinj (by rw [hzmf, hzmt, h0'])
  have h3 := congrArg cU.regularResidue e
  rw [hrmf, hrmt, neg_inj] at h3
  unfold placedBit at hsum h3
  exact bit_cast_contra _ _ hsum h3

/-- A matrix whose first row vanishes keeps it under own normalization. -/
theorem normalizedInverse_row_zero {w : ℕ} (P : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hP : ∀ j, P 0 j = 0) (g : (PowerSeries CohField)ˣ) (b : Fin (w + 1)) :
    normalizedInverse (capSeriesGauge w g) P 0 b = 0 := by
  unfold normalizedInverse
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h : ((↑((capSeriesGauge w g)⁻¹) : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) * P) 0 k = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hm : m = 0
    · subst hm; rw [hP k, mul_zero]
    · have : (0 : Fin (w + 1)) < m := Fin.pos_iff_ne_zero.mpr hm
      rw [show (↑((capSeriesGauge w g)⁻¹) : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) 0 m = 0 from
        gauge_inv_lower g this, zero_mul]
  rw [h, zero_mul]

/-- **The first row of the pin-0 window of a ribbon-grid read vanishes.** -/
theorem cap_band_row_zero {D : Diagram} (hD : IsConnectedSkew D) {N M p w : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((N + 1 : ℕ) : ℤ)) (hN : N + 1 = M * p + w) (hw : w < p)
    (hM : 0 < M) (cD : OrdinaryRibbonGridCuts D M p w) (b : Fin (w + 1)) :
    oneTailBand (⟨D, hT⟩ : NoTailRead N) p w 0 0 b = 0 := by
  obtain ⟨g, -, hg⟩ := gauge_series hT hN hw hM
  obtain ⟨C, hC, -, hcb⟩ := mate_cap_board hD hT hN hw hM cD g hg
  rw [hcb]
  apply normalizedInverse_row_zero
  intro j
  apply C.output_absent
  intro h0
  have := ((hC 0).2.mp h0).1
  simp at this

set_option maxHeartbeats 1600000 in
/-- **Row 0 of `D = Z_f - Z_t` vanishes above the terminal offset.**  The forward window is
stationary above the offset (`mixed_mate_stationary_above_offset`), the source windows are
stationary above it in both readings, the paired window sums are conserved, and the first rows of
the pin-0 windows vanish. -/
theorem mixed_pivot_row0_above {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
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
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) :
    ∀ b : Fin (χ.ω.width + 1), max (χ.ω.width - cf.val) (χ.ω.width - ct.val) < b.val →
      oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 0 b = 0 ∧
      oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1 0 b = 0 := by
  classical
  have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  have hstat := mixed_mate_stationary_above_offset hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop
    hAE hcut hcutr hcf hct htf hst
  obtain ⟨-, -, hinc⟩ := mixed_c_source_window_increments_of_caps hχ hW hc hI hph ht0 hF hNF hFTop
    hGr hAE hcut hcutr hcf hct htf hst
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hM0 : 0 < span χ.D := by omega
  have hHT := hHTop
  have hSchur : (cellProfile (χ.ω.compose χ.D)).2.schur = (cellProfile H).2.schur :=
    (cellSchur_of_isConnectedSkew hF).symm.trans (hs.trans (cellSchur_of_isConnectedSkew hH))
  have hfit : ∀ i, i < span χ.D → i * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    intro i hi
    have := Nat.mul_le_mul_right χ.ω.period.toNat (show i + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hHrT' : (cellProfile (rotate H)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead H hH hNH true).top
  have hn0 := padWin_add_eq (a := 0 * χ.ω.period.toNat) (w := χ.ω.width)
    (padded_whole_normalized_pair _ _ hFTop hHTop hSchur)
  have hn1 := padWin_add_eq (a := 1 * χ.ω.period.toNat) (w := χ.ω.width)
    (padded_whole_normalized_pair _ _ hFTop hHTop hSchur)
  have hbf : ∀ j, j < span χ.D →
      padWin (padSource (cellProfile H).2 hHTop false) (j * χ.ω.period.toNat) χ.ω.width =
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j :=
    fun j hj => padWin_eq_band_false hH hNH hHTop (hfit j hj)
  have hbt : ∀ j, j < span χ.D →
      padWin (padSource (cellProfile H).2 hHTop true) (j * χ.ω.period.toNat) χ.ω.width =
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width j :=
    fun j hj => padWin_eq_band_true hH hNH hHTop (hfit j hj)
  have r0f := cap_band_row_zero hH hHTop hN hwp hM0 cH
  have r0t := cap_band_row_zero (isConnectedSkew_rotate hH) hHrT' hN hwp hM0 cHr
  intro b hb
  have hb' : max (χ.ω.width - cf.val) (χ.ω.width - ct.val) < b.val := hb
  have a1 := hstat 1 (by omega) 0 b (by simpa using hb')
  have e1 : padWin (padSource (cellProfile H).2 hHTop false) (1 * χ.ω.period.toNat) χ.ω.width 0 b +
      padWin (padSource (cellProfile H).2 hHTop true) (1 * χ.ω.period.toNat) χ.ω.width 0 b =
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
        (1 * χ.ω.period.toNat) χ.ω.width 0 b +
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
        (1 * χ.ω.period.toNat) χ.ω.width 0 b := by
    have := congrFun (congrFun hn1 0) b
    rw [Matrix.add_apply, Matrix.add_apply] at this
    exact this
  have e0 : padWin (padSource (cellProfile H).2 hHTop false) (0 * χ.ω.period.toNat) χ.ω.width 0 b +
      padWin (padSource (cellProfile H).2 hHTop true) (0 * χ.ω.period.toNat) χ.ω.width 0 b =
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
        (0 * χ.ω.period.toNat) χ.ω.width 0 b +
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
        (0 * χ.ω.period.toNat) χ.ω.width 0 b := by
    have := congrFun (congrFun hn0 0) b
    rw [Matrix.add_apply, Matrix.add_apply] at this
    exact this
  have f := hinc false 0 1 (by omega) 0 b (by simpa using hb')
  have ft := hinc true 0 1 (by omega) 0 b (by simpa using hb')
  have r0f' := r0f b
  have r0t' := r0t b
  have bf0 := hbf 0 hM0
  have bt0 := hbt 0 hM0
  have bf1 := hbf 1 (by omega)
  have bt1 := hbt 1 (by omega)
  have hf0 : padWin (padSource (cellProfile H).2 hHTop false) (0 * χ.ω.period.toNat) χ.ω.width 0 b = 0 := by
    rw [bf0]; exact r0f'
  have ht0' : padWin (padSource (cellProfile H).2 hHTop true) (0 * χ.ω.period.toNat) χ.ω.width 0 b = 0 := by
    rw [bt0]; exact r0t'
  simp only [Matrix.sub_apply, zero_add] at f ft
  rw [← bf1, ← bt1]
  constructor
  · rw [a1]; exact hf0
  · linear_combination e1 - a1 + f + ft + ht0' - e0

/-- Row 0 of `D = Z_f - Z_t` at the first interior band vanishes above the terminal offset. -/
theorem mixed_pivot_D0hi {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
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
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) :
    ∀ b : Fin (χ.ω.width + 1), max (χ.ω.width - cf.val) (χ.ω.width - ct.val) < b.val →
      (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1) 0 b = 0 := by
  intro b hb
  obtain ⟨h1, h2⟩ := mixed_pivot_row0_above hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE
    hcut hcutr hcf hct htf hst b hb
  rw [Matrix.sub_apply, h1, h2, sub_zero]

end SkewRestorationBash
