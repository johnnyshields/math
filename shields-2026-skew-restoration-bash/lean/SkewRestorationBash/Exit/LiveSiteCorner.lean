/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.LiveSiteTurn
import SkewRestorationBash.Exit.RibbonOrdinaryAsymPairSumChain

/-!
# The corner of the zero reference of a mapped reading

The slope of a reading has constant coefficient zero, because the first row of the cap inverse
vanishes; the first row of the zero reference of a paired reading is the coframe row of the product
of its center and the opposite slope, so the zero reference has zero entry at the top corner.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section Corner

variable {w : ℕ}

/-- The slope of a reading has zero constant coefficient. -/
theorem reading_slope_const {K : Type*} [Field K]
    {H : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {χ : K} (A : OrdinaryBalancedReading H χ) :
    PowerSeries.constantCoeff A.slope = 0 := by
  have h : A.cap.physicalInverse 0 (Fin.last w) = coframeColumn w A.slope 0 :=
    congrFun A.terminal_col 0
  have h0 : A.cap.physicalInverse 0 (Fin.last w) = 0 :=
    A.cap.output_absent (j := Fin.last w) (by rw [A.omissions.cap_cols]; simp)
  rw [h0] at h
  change 0 = PowerSeries.coeff (0 : Fin (w + 1)).val A.slope at h
  rw [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  exact h.symm

/-- **The zero reference of a paired reading has zero top corner.** -/
theorem reading_zero_corner {K : Type*} [Field K]
    {H H' : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {χ : K}
    (A : OrdinaryBalancedReading H χ) (B : OrdinaryBalancedReading H' χ) (hχ : χ ≠ 0)
    (hLeft : A.left = B.center) (hLeftOpp : B.left = A.center)
    (hL : ordinaryCapTurn B.live.physicalInverse = A.live.physicalInverse)
    (hZ : ordinaryCapTurn B.zero.physicalInverse = A.zero.physicalInverse)
    (hquad : ∀ n ≤ w, PowerSeries.coeff n (A.slope * B.slope) = 0) :
    A.normalized A.zero.physicalInverse 0 (Fin.last w) = 0 := by
  obtain ⟨-, -, -, hrow⟩ := ordinary_balanced_reference_EBC A B hχ hLeft hLeftOpp hL hZ hquad
  have h := congrFun hrow (Fin.last w)
  rw [Matrix.single_one_vecMul] at h
  have h' : A.normalized A.zero.physicalInverse 0 (Fin.last w) =
      coframeRow w (A.center * B.slope) (Fin.last w) := h
  rw [h']
  change PowerSeries.coeff (Fin.last w).rev.val (A.center * B.slope) = 0
  rw [Fin.rev_last, Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
    reading_slope_const B, mul_zero]


/-- **The zero references of a pair of mapped readings have zero top corner.** -/
theorem mapped_reading_zero_corner (hw : 0 < w) {α : markedCapLowerField w}
    (Ra Rb : OrdinaryBalancedReading (rawBeforePole w) (ordinaryBalancedRaw w α))
    (hLeft : Ra.left = Rb.center) (hLeftOpp : Rb.left = Ra.center)
    (hL : ordinaryCapTurn Rb.live.physicalInverse = Ra.live.physicalInverse)
    (hZ : ordinaryCapTurn Rb.zero.physicalInverse = Ra.zero.physicalInverse)
    (hL' : ordinaryCapTurn Ra.live.physicalInverse = Rb.live.physicalInverse)
    (hZ' : ordinaryCapTurn Ra.zero.physicalInverse = Rb.zero.physicalInverse)
    (hquad : ∀ n ≤ w, PowerSeries.coeff n (Ra.slope * Rb.slope) = 0)
    (hquad' : ∀ n ≤ w, PowerSeries.coeff n (Rb.slope * Ra.slope) = 0) :
    let R := Ra.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
      (one_tail_raw_before_pole_map w)
    let R' := Rb.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
      (one_tail_raw_before_pole_map w)
    R.normalized R.zero.physicalInverse 0 (Fin.last w) = 0 ∧
      R'.normalized R'.zero.physicalInverse 0 (Fin.last w) = 0 := by
  intro R R'
  have hχ : positiveRawEmbedding (ordinaryBalancedRaw w α) ≠ 0 := balancedRaw_embed_ne_zero hw α
  have hmapt (B C : OrdinaryBalancedReading (rawBeforePole w) (ordinaryBalancedRaw w α))
      (h : ordinaryCapTurn C.live.physicalInverse = B.live.physicalInverse) :
      ordinaryCapTurn ((C.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)).live.physicalInverse) =
        (B.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
          (one_tail_raw_before_pole_map w)).live.physicalInverse := by
    change ordinaryCapTurn ((C.live.mapBy positiveRawEmbedding
        (one_tail_raw_before_pole_map w)).physicalInverse) =
      (B.live.mapBy positiveRawEmbedding (one_tail_raw_before_pole_map w)).physicalInverse
    rw [OrdinaryGapBoard.mapBy_physicalInverse, OrdinaryGapBoard.mapBy_physicalInverse,
      ordinaryCapTurn_map, h]
  have hmapz (B C : OrdinaryBalancedReading (rawBeforePole w) (ordinaryBalancedRaw w α))
      (h : ordinaryCapTurn C.zero.physicalInverse = B.zero.physicalInverse) :
      ordinaryCapTurn ((C.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)).zero.physicalInverse) =
        (B.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
          (one_tail_raw_before_pole_map w)).zero.physicalInverse := by
    change ordinaryCapTurn ((C.zero.mapBy positiveRawEmbedding
        (one_tail_raw_before_pole_map w)).physicalInverse) =
      (B.zero.mapBy positiveRawEmbedding (one_tail_raw_before_pole_map w)).physicalInverse
    rw [OrdinaryGapBoard.mapBy_physicalInverse, OrdinaryGapBoard.mapBy_physicalInverse,
      ordinaryCapTurn_map, h]
  have hq (a b : PowerSeries PhysicalCoframeField)
      (h : ∀ n ≤ w, PowerSeries.coeff n (a * b) = 0) :
      ∀ n ≤ w, PowerSeries.coeff n (PowerSeries.map positiveRawEmbedding a *
        PowerSeries.map positiveRawEmbedding b) = 0 := by
    intro n hn
    rw [← map_mul, PowerSeries.coeff_map, h n hn, map_zero]
  have hLe := congrArg (PowerSeries.map (positiveRawEmbedding : PhysicalCoframeField →+* CohField))
    hLeft
  have hLeo := congrArg (PowerSeries.map (positiveRawEmbedding : PhysicalCoframeField →+* CohField))
    hLeftOpp
  exact ⟨reading_zero_corner R R' hχ hLe hLeo (hmapt Ra Rb hL) (hmapz Ra Rb hZ) (hq _ _ hquad),
    reading_zero_corner R' R hχ hLeo hLe (hmapt Rb Ra hL') (hmapz Rb Ra hZ') (hq _ _ hquad')⟩

end Corner

end SkewRestorationBash
