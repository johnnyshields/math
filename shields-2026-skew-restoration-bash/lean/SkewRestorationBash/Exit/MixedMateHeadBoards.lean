/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedMateCapPair
import SkewRestorationBash.Exit.CellsThreeBandStatement
import SkewRestorationBash.Exit.CellsWindowTurn
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpPair
import SkewRestorationBash.Exit.LiveSiteLast
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpCandidateGap

/-!
# The interior head windows of a read as boards

`subsec:two-mixed-tails-e51`: for a connected diagram with the ordinary grid cuts, the band at an
interior pin is the normalization, in the cap gauge of the whole, of the physical inverse of a board
whose flags are the closed words of the window (`pin_board`, from `tts_read_band_board`), with the
gauge given as a series that agrees with the creation coefficients of the padded whole
(`gauge_series`), which is what the frame turn of the head windows is stated against.  The band at
pin \(j\) of a diagram and the band at pin \(M-j\) of its half-turn are frame turns of one another
(`pin_boards_reflect`), so the two boards have reflected flags (`head_flags_reflect_int`).

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

theorem headWin_eq_band {D : Diagram} {N p w j : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((N + 1 : ℕ) : ℤ)) (h : j * p + (w + 1) ≤ N + 1) :
    headWin hT p w j = oneTailBand (⟨D, hT⟩ : NoTailRead N) p w j := by
  unfold headWin
  rw [cellsWin_pos hT (by omega : j * p + 0 + (w + 1) ≤ N + 1), oneTailBand_eq_window _ j h,
    ← wholeCap_normalized_eq_Q]

theorem gauge_series {D : Diagram} {N M p w : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((N + 1 : ℕ) : ℤ)) (hN : N + 1 = M * p + w) (hw : w < p)
    (hM : 0 < M) :
    ∃ g : (PowerSeries CohField)ˣ,
      (∀ i ≤ w, (paddedWholeCoframeCap (cellProfile D).2 hT).coefficients i =
        PowerSeries.coeff i (g : PowerSeries CohField)) ∧
      ∀ hg : wholeCreationCoefficients (cellProfile D).2 hT 0 = 1,
        capSeriesGauge w g = toeplitzGaugeUnit (w + 1) hg := by
  have hg0 : wholeCreationCoefficients (cellProfile D).2 hT 0 = 1 :=
    embedded_creation_coefficient_zero _ _ _ (whole_proper_cols_ne_zero _ hT)
  obtain ⟨g, hgg, hgc⟩ := tts_gauge_series w _ hg0
  have hpM : p ≤ M * p := Nat.le_mul_of_pos_left p hM
  refine ⟨g, fun i hi => ?_, fun hg => ?_⟩
  · rw [padded_whole_coeff _ hT i (by omega)]
    exact (hgc i).symm
  · rw [hgg]

theorem pin_board {D : Diagram} (hD : IsConnectedSkew D) {N M p w : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((N + 1 : ℕ) : ℤ)) (hN : N + 1 = M * p + w) (hw : w < p)
    (cD : OrdinaryRibbonGridCuts D M p w) {j : ℕ} (hj : 0 < j) (hjM : j < M)
    (g : (PowerSeries CohField)ˣ)
    (hg : ∀ hg' : wholeCreationCoefficients (cellProfile D).2 hT 0 = 1,
      capSeriesGauge w g = toeplitzGaugeUnit (w + 1) hg') :
    ∃ B : OrdinaryGapBoard (physicalRawMatrix (w + 1)),
      (∀ x : Fin (w + 1), (x ∈ B.rows ↔ Xw D ((j * p + x.val : ℕ) : ℤ) = 1) ∧
        (x ∈ B.cols ↔ Yw D ((j * p + x.val : ℕ) : ℤ) = 1)) ∧
      oneTailBand (⟨D, hT⟩ : NoTailRead N) p w j =
        normalizedInverse (capSeriesGauge w g) B.physicalInverse := by
  obtain ⟨hg', B, hB, hband⟩ := tts_read_band_board hD hT hN hw cD hj hjM
  exact ⟨B, hB, by rw [hband, hg hg']⟩

/-- **The head windows of a diagram at interior pins and its half-turn at the reflected pin are
frame turns of one another, and the boards that read them have reflected flags.** -/
theorem pin_boards_reflect {D : Diagram} (hD : IsConnectedSkew D) {N M p w : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hrT : (cellProfile (rotate D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hN : N + 1 = M * p + w) (hw : w < p)
    (cD : OrdinaryRibbonGridCuts D M p w) (cDr : OrdinaryRibbonGridCuts (rotate D) M p w)
    {j : ℕ} (hj : 0 < j) (hjM : j < M)
    (g g' : (PowerSeries CohField)ˣ)
    (hg : ∀ i ≤ w, (paddedWholeCoframeCap (cellProfile D).2 hT).coefficients i =
      PowerSeries.coeff i (g : PowerSeries CohField))
    (hh : ∀ i ≤ w, (paddedWholeCoframeCap (cellProfile D).2.rotate
      ((profile_rotate_top (cellProfile D).2).trans hT)).coefficients i =
      PowerSeries.coeff i (g' : PowerSeries CohField))
    (Z Z' : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hZ : oneTailBand (⟨D, hT⟩ : NoTailRead N) p w j =
      normalizedInverse (capSeriesGauge w g) Z.physicalInverse)
    (hZ' : oneTailBand (⟨rotate D, hrT⟩ : NoTailRead N) p w (M - j) =
      normalizedInverse (capSeriesGauge w g') Z'.physicalInverse) :
    ordinaryCapFrameTurn g' g (normalizedInverse (capSeriesGauge w g) Z.physicalInverse) =
      normalizedInverse (capSeriesGauge w g') Z'.physicalInverse := by
  have hp : 0 < p := by omega
  have hfit : ∀ i, i < M → i * p + (w + 1) ≤ N + 1 := fun i hi => by
    have := Nat.mul_le_mul_right p (show i + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have key := head_window_turn hD (n := N) (M := M) (p := p) (w := w) (j := j) hN hp hj hjM hT hrT
    (cD.1 j hj hjM.le) (by simpa [add_assoc] using cD.2 j hjM)
    (cDr.1 (M - j) (by omega) (by omega)) (by simpa [add_assoc] using cDr.2 (M - j) (by omega))
    g g' hg hh
  rw [headWin_eq_band hT (hfit j hjM), headWin_eq_band hrT (hfit (M - j) (by omega))] at key
  rw [← hZ, ← hZ']
  exact key

end SkewRestorationBash
