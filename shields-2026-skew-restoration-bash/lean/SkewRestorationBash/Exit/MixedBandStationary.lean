/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedFirstEdgeUnchanged

/-!
# The first band of the mixed (c) mate agrees with the cap window above the owner offset

Both readings of the mate have the same entries in the first marked band and in the cap window
above the offset `d = w - c_f`: the false reading by `mixed_mate_stationary_above_offset`, and the
true reading by the pair sums of the mate and of the source, whose increments have no entry above
`d`.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
open SkewCoframeRigidity.Coframe (CohField)

/-- **The first band and the cap window agree above the owner offset, in both readings.** -/
theorem mixed_band_stationary_above {χ : Chart} {H : Diagram} {N : ℕ}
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
    ∀ (τ : Bool) (a b : Fin (χ.ω.width + 1)),
      a.val + max (χ.ω.width - cf.val) (χ.ω.width - ct.val) < b.val →
      oneTailBand (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat χ.ω.width 1 a b =
        oneTailBand (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat χ.ω.width 0 a b := by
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
  have hSchur : (cellProfile (χ.ω.compose χ.D)).2.schur = (cellProfile H).2.schur :=
    (cellSchur_of_isConnectedSkew hF).symm.trans (hs.trans (cellSchur_of_isConnectedSkew hH))
  have hfit : ∀ i, i < span χ.D → i * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    intro i hi
    have := Nat.mul_le_mul_right χ.ω.period.toNat (show i + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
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
  have sf : ∀ j, j < span χ.D →
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false) (j * χ.ω.period.toNat)
          χ.ω.width =
        oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
          χ.ω.width j :=
    fun j hj => padWin_eq_band_false hF hNF hFTop (hfit j hj)
  have st' : ∀ j, j < span χ.D →
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true) (j * χ.ω.period.toNat)
          χ.ω.width =
        oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
          χ.ω.width j :=
    fun j hj => padWin_eq_band_true hF hNF hFTop (hfit j hj)
  intro τ a b hab
  have hab' : a.val + (χ.ω.width - cf.val) < b.val := by
    have : max (χ.ω.width - cf.val) (χ.ω.width - ct.val) ≥ χ.ω.width - cf.val := le_max_left _ _
    omega
  have hs1 := hstat 1 (by omega) a b hab
  have f1 := hinc false 0 1 (by omega) a b hab
  have t1 := hinc true 0 1 (by omega) a b hab
  simp only [zero_add, Matrix.sub_apply] at f1 t1
  have e1 : padWin (padSource (cellProfile H).2 hHTop false) (1 * χ.ω.period.toNat) χ.ω.width a b +
      padWin (padSource (cellProfile H).2 hHTop true) (1 * χ.ω.period.toNat) χ.ω.width a b =
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false) (1 * χ.ω.period.toNat)
        χ.ω.width a b +
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true) (1 * χ.ω.period.toNat)
        χ.ω.width a b := by
    have := congrFun (congrFun hn1 a) b
    rw [Matrix.add_apply, Matrix.add_apply] at this
    exact this
  have e0 : padWin (padSource (cellProfile H).2 hHTop false) (0 * χ.ω.period.toNat) χ.ω.width a b +
      padWin (padSource (cellProfile H).2 hHTop true) (0 * χ.ω.period.toNat) χ.ω.width a b =
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false) (0 * χ.ω.period.toNat)
        χ.ω.width a b +
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true) (0 * χ.ω.period.toNat)
        χ.ω.width a b := by
    have := congrFun (congrFun hn0 a) b
    rw [Matrix.add_apply, Matrix.add_apply] at this
    exact this
  rw [hbf 1 (by omega), hbf 0 (by omega)] at hs1
  rw [hbf 1 (by omega), hbt 1 (by omega), sf 1 (by omega), st' 1 (by omega)] at e1
  rw [hbf 0 (by omega), hbt 0 (by omega), sf 0 (by omega), st' 0 (by omega)] at e0
  rw [sf 1 (by omega), sf 0 (by omega)] at f1
  rw [st' 1 (by omega), st' 0 (by omega)] at t1
  cases τ
  · exact hs1
  · linear_combination e1 - e0 - hs1 + f1 + t1

end SkewRestorationBash
