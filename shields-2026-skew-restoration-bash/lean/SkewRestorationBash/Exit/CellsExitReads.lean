/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsTangentNative
import SkewRestorationBash.Exit.CellsExitAlgebra

/-!
# The exit matrix equation from the four half-turned reads

`cells_exit_matrix_of_reads` is `cells_exit_matrix` with the cut and window-row inputs of the four
half-turned reads replaced by `ReadExc` (`free_read_readExc`, `ending_read_readExc`) and the last-column
input by the terminal kill of the node, as `cells_entering_matrix_of_reads` does for the entering
equation.  The predecessor statements `hpredN`, `hpredO`, `hFt`, `hFrt` of the half-turned reads are the
tangent-native identities of `tangent_native_read` for the reads `rotate F`, `rotate H`, `F`, `H`.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **The exit matrix equation at the right bounding grid, from the four half-turned reads.**  The
exit equation is the reflection of the entering equation of the half-turned chart `F' = rotate F`,
`H' = rotate H`; each of the four half-turned reads at the grid `t` has the cut and the window row
(`ReadExc`: free, or holding the end of the child that started at `(t - 1) p`, which is a child of the
original read starting at the mirrored grid), the predecessor statements on the tangents, and the
terminal kill of the node. -/
theorem cells_exit_matrix_of_reads {F H F' H' : Diagram} {n p w t M r : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (hF'e : F' = rotate F) (hH'e : H' = rotate H)
    (hwhole' : cellSchur F' = cellSchur H')
    (hSpan : n + 1 = M * p + w) (hr : 1 ≤ r) (hrt : 1 + t + r = M)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFT' : (cellProfile F').2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT' : (cellProfile (rotate F')).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT' : (cellProfile H').2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT' : (cellProfile (rotate H')).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hF₁ : IsConnectedSkew F') (hH₁ : IsConnectedSkew H')
    (hp : 0 < p) (ht : 2 ≤ t) (hs : 1 * p + 0 + (w + 1) ≤ n + 1)
    (htw : t * p + 0 + (w + 1) ≤ n + 1) (hm : (1 + t) * p + 0 + (w + 1) ≤ n + 1)
    (hq : (t - 1) * p < n + 1) (T : PowerSeries CohField) (hT0 : PowerSeries.coeff 0 T = 1)
    (eH : ReadExc T hHT' p w t htw hq) (eHr : ReadExc T hHrT' p w t htw hq)
    (eF : ReadExc T hFT' p w t htw hq) (eFr : ReadExc T hFrT' p w t htw hq)
    (hpredN : ∀ d' (hd' : d' < w + 1), d' < w →
      headWin hHT' p w t *ᵥ tdVec w d' hd' (gapRow w T) =
        headWin hFT' p w t *ᵥ tdVec w d' hd' (gapRow w T))
    (hpredO : ∀ d' (hd' : d' < w + 1), d' < w →
      headWin hHrT' p w t *ᵥ tdVec w d' hd' (gapRow w T) =
        headWin hFrT' p w t *ᵥ tdVec w d' hd' (gapRow w T))
    (d : ℕ) (hd : d < w + 1) (S L : ℕ) (N O N' O' : H8NativeRead w)
    (hρK : ∀ j, gapRow w T j ∈ centralOtherRaws S)
    (hXK : ∀ i j, (headWin hHT' p w (1 + t) - headWin hFT' p w (1 + t)) i j ∈
      centralOtherRaws S)
    (hD0K : ∀ i j, (N'.zeroModel - O'.zeroModel) i j ∈ centralOtherRaws S)
    (hFt : ∀ d' (hd' : d' < w + 1), d' < w →
      headWin hFT' p w t *ᵥ tdVec w d' hd' (gapRow w T) =
        N'.zeroModel *ᵥ tdVec w d' hd' (gapRow w T))
    (hFrt : ∀ d' (hd' : d' < w + 1), d' < w →
      headWin hFrT' p w t *ᵥ tdVec w d' hd' (gapRow w T) =
        O'.zeroModel *ᵥ tdVec w d' hd' (gapRow w T))
    (hFm : headWin hFT' p w (1 + t) = N'.zeroModel)
    (hFrm : headWin hFrT' p w (1 + t) = O'.zeroModel)
    (hcal : ∀ i, centralInfinity S ((((N'.zeroModel - O'.zeroModel) -
      (headWin hFT' p w 1 - headWin hFrT' p w 1)) *ᵥ tdVec w d hd (gapRow w T)) i) < 1)
    (hΔ : ∀ i, centralInfinity S (((headWin hHT' p w 1 - headWin hFT' p w 1) *ᵥ
      tdVec w d hd (gapRow w T)) i) < 1)
    (h0w : (N'.zeroModel - O'.zeroModel) 0 (Fin.last w) = 0)
    (hsupp : ∀ a : Fin (w + 1), a.val + L < w → (N'.zeroModel - O'.zeroModel) a (Fin.last w) = 0)
    (hkill : TerminalKill L (headWin hHT' p w (1 + t) - headWin hFT' p w (1 + t)))
    (cHa : HasPhysicalSquareCutBefore H (r * p)) (cHb : HasPhysicalSquareCutBefore H (r * p + (w + 1)))
    (cHa' : HasPhysicalSquareCutBefore (rotate H) ((M - r) * p))
    (cHb' : HasPhysicalSquareCutBefore (rotate H) ((M - r) * p + (w + 1)))
    (cFa : HasPhysicalSquareCutBefore F (r * p)) (cFb : HasPhysicalSquareCutBefore F (r * p + (w + 1)))
    (cFa' : HasPhysicalSquareCutBefore (rotate F) ((M - r) * p))
    (cFb' : HasPhysicalSquareCutBefore (rotate F) ((M - r) * p + (w + 1)))
    (g g' : (PowerSeries CohField)ˣ)
    (hgH : ∀ i ≤ w, (paddedWholeCoframeCap (cellProfile H).2 hHT).coefficients i =
      PowerSeries.coeff i (g : PowerSeries CohField))
    (hhH : ∀ i ≤ w, (paddedWholeCoframeCap (cellProfile H).2.rotate
      ((profile_rotate_top (cellProfile H).2).trans hHT)).coefficients i =
      PowerSeries.coeff i (g' : PowerSeries CohField))
    (hgF : ∀ i ≤ w, (paddedWholeCoframeCap (cellProfile F).2 hFT).coefficients i =
      PowerSeries.coeff i (g : PowerSeries CohField))
    (hhF : ∀ i ≤ w, (paddedWholeCoframeCap (cellProfile F).2.rotate
      ((profile_rotate_top (cellProfile F).2).trans hFT)).coefficients i =
      PowerSeries.coeff i (g' : PowerSeries CohField))
    (hΨ : ordinaryCapFrameTurn g' g (N.zeroModel - O.zeroModel) = -(N.zeroModel - O.zeroModel))
    (hD0' : N'.zeroModel - O'.zeroModel = -(N.zeroModel - O.zeroModel)) :
    ((N.zeroModel - O.zeroModel) *
          (ordinaryStrideShift CohField (w + 1) d -
            gapRow w T ⟨d, hd⟩ • ordinaryStrideShift CohField (w + 1) w) -
        connMat ((N.zeroModel - O.zeroModel) *ᵥ tdVec w d hd (gapRow w T))) *
      (headWin hHT p w r - headWin hFT p w r) = 0 := by
  obtain ⟨cH, κH, rH⟩ := eH
  obtain ⟨cHr, κHr, rHr⟩ := eHr
  obtain ⟨cF, κF, rF⟩ := eF
  obtain ⟨cFr, κFr, rFr⟩ := eFr
  exact cells_exit_matrix hF hH hF'e hH'e hwhole' hSpan hr hrt hFT hFrT hHT hHrT hFT' hFrT' hHT' hHrT'
    hF₁ hH₁ hp ht (pred_mul_lt (by omega) hp) hs htw hm cH cHr cF cFr (gapRow w T)
    (gapRow_last T hT0) κH κHr κF κFr rH rHr rF rFr hpredN hpredO d hd S N O N' O' hρK hXK hD0K
    hFt hFrt hFm hFrm hcal hΔ
    (kill_Kd_last_col _ _ hkill h0w hsupp (gapRow w T) d hd) cHa cHb cHa' cHb' cFa cFb cFa' cFb'
    g g' hgH hhH hgF hhF hΨ hD0'

end SkewRestorationBash
