/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.LiveSiteLast
import SkewRestorationBash.Exit.OneTailGridDuality
import SkewRestorationBash.OrdinaryBalancedTurn
import SkewRestorationBash.Exit.ReadingTurn

/-!
# The window duality of an original, in the gauges of its readings

For a forward whole of the ordinary grid with the readings of its two actual caps, the frame turn
by the two reading gauges carries the window of the padded normalized whole at the stride position
`j * p` to the window of the padded normalized whole of the half-turn at `(M - j) * p`, for every
`j ≤ M`.  The pole tensor of the paired gauge product is fixed by the frame turn.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section Duality

variable {w : ℕ}

/-- **The frame turn fixes the pole tensor of the gauge product.** -/
theorem frame_turn_pole (g h : (PowerSeries CohField)ˣ) :
    ordinaryCapFrameTurn (w := w) g h
        (Matrix.vecMulVec (Pi.single 0 1 : Fin (w + 1) → CohField)
          (coframeRow w ((g : PowerSeries CohField) * (h : PowerSeries CohField)))) =
      Matrix.vecMulVec (Pi.single 0 1 : Fin (w + 1) → CohField)
        (coframeRow w ((g : PowerSeries CohField) * (h : PowerSeries CohField))) := by
  have key := balanced_reflect_native_defect (w := w) g h 1 1 0 0 0 0
    (Matrix.vecMulVec (Pi.single 0 1 : Fin (w + 1) → CohField)
      (coframeRow w ((g : PowerSeries CohField) * (h : PowerSeries CohField))))
    (-(Matrix.vecMulVec (Pi.single 0 1 : Fin (w + 1) → CohField)
      (coframeRow w ((g : PowerSeries CohField) * (h : PowerSeries CohField)))))
  dsimp only at key
  simp only [inv_one, one_smul] at key
  have h0 : ordinaryCapFrameTurn (w := w) g h 0 = 0 := by
    unfold ordinaryCapFrameTurn
    have : ordinaryCapTurn (0 : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) = 0 := rfl
    rw [this, Matrix.mul_zero, Matrix.zero_mul]
  have h1 := key (by abel) (by abel) (by rw [h0]) h0
  have h2 : ordinaryCapFrameTurn (w := w) g h
      (-(Matrix.vecMulVec (Pi.single 0 1 : Fin (w + 1) → CohField)
        (coframeRow w ((g : PowerSeries CohField) * (h : PowerSeries CohField))))) =
      -(ordinaryCapFrameTurn (w := w) g h
        (Matrix.vecMulVec (Pi.single 0 1 : Fin (w + 1) → CohField)
          (coframeRow w ((g : PowerSeries CohField) * (h : PowerSeries CohField))))) := by
    have := reading_frame_turn_sub (w := w) g h 0
      (Matrix.vecMulVec (Pi.single 0 1 : Fin (w + 1) → CohField)
        (coframeRow w ((g : PowerSeries CohField) * (h : PowerSeries CohField))))
    rw [zero_sub, h0, zero_sub] at this
    exact this
  rw [h2, neg_neg] at h1
  exact h1.symm


/-- The grid unit of the padded forward whole has the coefficients of the mapped reading gauge. -/
theorem grid_unit_coeff_forward {F : Diagram} (hF : IsConnectedSkew F) {N : ℕ}
    (hNF : span F = N + 1) (hTop : (cellProfile F).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hw : w < N + 1) (c : HasPhysicalSquareCutBefore F (w + 1)) {α : markedCapLowerField w}
    (Ra : OrdinaryBalancedReading (rawBeforePole w) (ordinaryBalancedRaw w α))
    (hgaugea : Ra.gauge = ordinaryMarkedCapUnit F w c) :
    ∀ i ≤ w, PowerSeries.coeff i
        (gridCoframeUnit (paddedWholeCoframeCap (cellProfile F).2 hTop) : PowerSeries CohField) =
      PowerSeries.coeff i ((Ra.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)).gauge : PowerSeries CohField) := by
  intro i hi
  rw [grid_unit_coeff, padded_whole_coeff _ hTop i (by omega), mapped_gauge_coeff c Ra hgaugea]
  exact ordinary_no_tail_gauge_coeff_cut (oneTailOriginalRead F hF hNF false) hw c i hi

/-- The grid unit of the padded whole of the half-turn has the coefficients of the mapped reading
gauge of the half-turn. -/
theorem grid_unit_coeff_turned {F : Diagram} (hF : IsConnectedSkew F) {N : ℕ}
    (hNF : span F = N + 1) (hTop : (cellProfile F).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hw : w < N + 1) (c' : HasPhysicalSquareCutBefore (rotate F) (w + 1))
    {α : markedCapLowerField w}
    (Rb : OrdinaryBalancedReading (rawBeforePole w) (ordinaryBalancedRaw w α))
    (hgaugeb : Rb.gauge = ordinaryMarkedCapUnit (rotate F) w c') :
    ∀ i ≤ w, PowerSeries.coeff i
        (gridCoframeUnit (paddedWholeCoframeCap (cellProfile F).2.rotate
          ((profile_rotate_top (cellProfile F).2).trans hTop)) : PowerSeries CohField) =
      PowerSeries.coeff i ((Rb.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)).gauge : PowerSeries CohField) := by
  intro i hi
  rw [grid_unit_coeff, padded_whole_coeff _ _ i (by omega), mapped_gauge_coeff c' Rb hgaugeb]
  have h := ordinary_no_tail_gauge_coeff_cut (oneTailOriginalRead F hF hNF true) hw c' i hi
  exact (congrFun (whole_creation_congr (n := N) (cellProfile (rotate F))
    ⟨_, (cellProfile F).2.rotate⟩ (cellProfile_rotate hF) _
    ((profile_rotate_top (cellProfile F).2).trans hTop)) i).symm.trans h

/-- **The window duality at every grid site, in the gauges of the readings.** -/
theorem live_site_window_duality {F : Diagram} (hF : IsConnectedSkew F) {N M p : ℕ}
    (hNF : span F = N + 1) (hTop : (cellProfile F).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hN : N + 1 = M * p + w) (hp : w < p) (hM : 2 ≤ M)
    (grid : OrdinaryRibbonGridCuts F M p w) (grid' : OrdinaryRibbonGridCuts (rotate F) M p w)
    (c : HasPhysicalSquareCutBefore F (w + 1)) (c' : HasPhysicalSquareCutBefore (rotate F) (w + 1))
    {α : markedCapLowerField w}
    (Ra Rb : OrdinaryBalancedReading (rawBeforePole w) (ordinaryBalancedRaw w α))
    (hgaugea : Ra.gauge = ordinaryMarkedCapUnit F w c)
    (hgaugeb : Rb.gauge = ordinaryMarkedCapUnit (rotate F) w c') {j : ℕ} (hj : j ≤ M) :
    let R := Ra.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
      (one_tail_raw_before_pole_map w)
    let R' := Rb.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
      (one_tail_raw_before_pole_map w)
    ordinaryCapFrameTurn R.gauge R'.gauge
        (padPath (paddedWholeCoframeCap (cellProfile F).2 hTop).normalized p (w + 1) j) =
      padPath (paddedWholeCoframeCap (cellProfile F).2.rotate
        ((profile_rotate_top (cellProfile F).2).trans hTop)).normalized p (w + 1) (M - j) := by
  intro R R'
  have hmp : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
  have hw : w < N + 1 := by omega
  have hA : j * p + (w + 1) ≤ N + 1 + 1 := by
    have := Nat.mul_le_mul_right p hj
    omega
  have hB : (M - j) * p + (w + 1) ≤ N + 1 + 1 := by
    have := Nat.mul_le_mul_right p (Nat.sub_le M j)
    omega
  have key := grid_window_duality hF hN hj hTop grid grid' hA hB
  rw [padPath_of_le _ p (w + 1) j hA, padPath_of_le _ p (w + 1) (M - j) hB, ← key]
  rw [frame_turn_comm R.gauge R'.gauge]
  exact congrFun (frame_turn_congr
    (fun i hi => (grid_unit_coeff_turned hF hNF hTop hw c' Rb hgaugeb i hi).symm)
    (fun i hi => (grid_unit_coeff_forward hF hNF hTop hw c Ra hgaugea i hi).symm)) _


/-- The mapped reading gauge of the forward whole has the creation coefficients of the whole. -/
theorem mapped_gauge_coeff_whole {F : Diagram} (hF : IsConnectedSkew F) {N : ℕ}
    (hNF : span F = N + 1) (hw : w < N + 1) (c : HasPhysicalSquareCutBefore F (w + 1))
    {α : markedCapLowerField w}
    (Ra : OrdinaryBalancedReading (rawBeforePole w) (ordinaryBalancedRaw w α))
    (hgaugea : Ra.gauge = ordinaryMarkedCapUnit F w c) :
    ∀ i ≤ w, PowerSeries.coeff i ((Ra.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)).gauge : PowerSeries CohField) =
      wholeCreationCoefficients (cellProfile F).2 (oneTailOriginalRead F hF hNF false).top i := by
  intro i hi
  rw [mapped_gauge_coeff c Ra hgaugea]
  exact (ordinary_no_tail_gauge_coeff_cut (oneTailOriginalRead F hF hNF false) hw c i hi).symm

/-- The mapped reading gauge of the half-turn has the creation coefficients of its whole. -/
theorem mapped_gauge_coeff_whole_turned {F : Diagram} (hF : IsConnectedSkew F) {N : ℕ}
    (hNF : span F = N + 1) (hw : w < N + 1) (c' : HasPhysicalSquareCutBefore (rotate F) (w + 1))
    {α : markedCapLowerField w}
    (Rb : OrdinaryBalancedReading (rawBeforePole w) (ordinaryBalancedRaw w α))
    (hgaugeb : Rb.gauge = ordinaryMarkedCapUnit (rotate F) w c') :
    ∀ i ≤ w, PowerSeries.coeff i ((Rb.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)).gauge : PowerSeries CohField) =
      wholeCreationCoefficients (cellProfile (rotate F)).2
        (oneTailOriginalRead F hF hNF true).top i := by
  intro i hi
  rw [mapped_gauge_coeff c' Rb hgaugeb]
  exact (ordinary_no_tail_gauge_coeff_cut (oneTailOriginalRead F hF hNF true) hw c' i hi).symm

/-- The coefficients of a product of two series are the convolution of their coefficients. -/
theorem coeff_mul_eq_convCoeff (a b : PowerSeries CohField) (n : ℕ) :
    PowerSeries.coeff n (a * b) =
      Shields.convCoeff (fun i => PowerSeries.coeff i b) (fun i => PowerSeries.coeff i a) n := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold Shields.convCoeff
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_comm]

/-- **The product of the paired reading gauges of two originals with the same paired creation
product.**  Through degree `w` the product of the two gauges of the readings of `F` is the
product of the two gauges of the readings of `H`, when the creation coefficients of the wholes have
equal paired products. -/
theorem gauge_product_coeff_eq {F H : Diagram} (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    {N : ℕ} (hNF : span F = N + 1) (hNH : span H = N + 1) (hw : w < N + 1)
    (cF : HasPhysicalSquareCutBefore F (w + 1)) (cFr : HasPhysicalSquareCutBefore (rotate F) (w + 1))
    (cH : HasPhysicalSquareCutBefore H (w + 1)) (cHr : HasPhysicalSquareCutBefore (rotate H) (w + 1))
    {α : markedCapLowerField w}
    (Sa Sb Ra Rb : OrdinaryBalancedReading (rawBeforePole w) (ordinaryBalancedRaw w α))
    (hSa : Sa.gauge = ordinaryMarkedCapUnit F w cF)
    (hSb : Sb.gauge = ordinaryMarkedCapUnit (rotate F) w cFr)
    (hRa : Ra.gauge = ordinaryMarkedCapUnit H w cH)
    (hRb : Rb.gauge = ordinaryMarkedCapUnit (rotate H) w cHr)
    (hconv : ∀ m ≤ w,
      Shields.convCoeff
        (wholeCreationCoefficients (cellProfile F).2 (oneTailOriginalRead F hF hNF false).top)
        (wholeCreationCoefficients (cellProfile (rotate F)).2
          (oneTailOriginalRead F hF hNF true).top) m =
      Shields.convCoeff
        (wholeCreationCoefficients (cellProfile H).2 (oneTailOriginalRead H hH hNH false).top)
        (wholeCreationCoefficients (cellProfile (rotate H)).2
          (oneTailOriginalRead H hH hNH true).top) m) :
    ∀ m ≤ w,
      PowerSeries.coeff m (((Sa.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
          (one_tail_raw_before_pole_map w)).gauge : PowerSeries CohField) *
        ((Sb.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
          (one_tail_raw_before_pole_map w)).gauge : PowerSeries CohField)) =
      PowerSeries.coeff m (((Ra.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
          (one_tail_raw_before_pole_map w)).gauge : PowerSeries CohField) *
        ((Rb.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
          (one_tail_raw_before_pole_map w)).gauge : PowerSeries CohField)) := by
  intro m hm
  have hconvC : ∀ {a a' b b' : ℕ → CohField}, (∀ k ≤ m, a k = a' k) → (∀ k ≤ m, b k = b' k) →
      Shields.convCoeff a b m = Shields.convCoeff a' b' m := by
    intro a a' b b' ha hb
    unfold Shields.convCoeff
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [ha (m - i) (by omega), hb i (by omega)]
  have key : ∀ a b : PowerSeries CohField, PowerSeries.coeff m (a * b) =
      Shields.convCoeff (fun i => PowerSeries.coeff i a) (fun i => PowerSeries.coeff i b) m := by
    intro a b
    rw [mul_comm]
    exact coeff_mul_eq_convCoeff b a m
  rw [key, key]
  rw [hconvC (a' := wholeCreationCoefficients (cellProfile F).2
        (oneTailOriginalRead F hF hNF false).top)
      (b' := wholeCreationCoefficients (cellProfile (rotate F)).2
        (oneTailOriginalRead F hF hNF true).top)
      (fun k hk => mapped_gauge_coeff_whole hF hNF hw cF Sa hSa k (by omega))
      (fun k hk => mapped_gauge_coeff_whole_turned hF hNF hw cFr Sb hSb k (by omega)),
    hconvC (a' := wholeCreationCoefficients (cellProfile H).2
        (oneTailOriginalRead H hH hNH false).top)
      (b' := wholeCreationCoefficients (cellProfile (rotate H)).2
        (oneTailOriginalRead H hH hNH true).top)
      (fun k hk => mapped_gauge_coeff_whole hH hNH hw cH Ra hRa k (by omega))
      (fun k hk => mapped_gauge_coeff_whole_turned hH hNH hw cHr Rb hRb k (by omega))]
  exact hconv m hm

end Duality

end SkewRestorationBash
