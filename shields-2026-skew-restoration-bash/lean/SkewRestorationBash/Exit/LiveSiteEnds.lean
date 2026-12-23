/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.LiveSitePaths
import SkewRestorationBash.Exit.BalancedReadingMap
import SkewRestorationBash.Exit.OneTailSourceBoundary
import SkewRestorationBash.OrdinaryOneTailCalibration

/-!
# The first window of an original is the cap matrix of its reading

The actual cap of an original has a native reading whose normalized cap inverse
`I = G⁻¹ P_cap G` is the first stride window of the padded normalized whole.  Transport along the
positive raw embedding commutes with normalization.
-/

-- TODO-COPIED: `reference_original_cap_normalized` of `OrdinaryOneTailPhysicalReference.lean`,
-- where it is private.

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section Transport

variable {K K' : Type*} [Field K] [Field K'] {w : ℕ}

/-- Normalization commutes with a ring homomorphism of the entries, for a gauge whose entries are
the image. -/
theorem normalizedInverse_map_of_gauge (f : K →+* K')
    (G : (Matrix (Fin (w + 1)) (Fin (w + 1)) K)ˣ) (G' : (Matrix (Fin (w + 1)) (Fin (w + 1)) K')ˣ)
    (hG : (G' : Matrix (Fin (w + 1)) (Fin (w + 1)) K') =
      (G : Matrix (Fin (w + 1)) (Fin (w + 1)) K).map f)
    (P : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    normalizedInverse G' (P.map f) = (normalizedInverse G P).map f := by
  have h1 : (G' : Matrix _ _ K') * ((↑G⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) K).map f) = 1 := by
    rw [hG, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  have h2 : ((↑G⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) K).map f) = ↑G'⁻¹ :=
    Units.eq_inv_of_mul_eq_one_left h1
  unfold normalizedInverse
  rw [← h2, hG]
  simp only [Matrix.map_mul]

/-- **A mapped reading normalizes the mapped inverse as the image of the normalization.** -/
theorem OrdinaryBalancedReading.mapBy_normalized (f : K →+* K')
    {H : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {H' : Matrix (Fin (w + 1)) (Fin (w + 1)) K'}
    (hH : H.map f = H') {χ : K} (A : OrdinaryBalancedReading H χ)
    (P : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    (A.mapBy f hH).normalized (P.map f) = (A.normalized P).map f :=
  normalizedInverse_map_of_gauge f (capSeriesGauge w A.gauge)
    (capSeriesGauge w (Units.map (PowerSeries.map f).toMonoidHom A.gauge))
    (capSeriesGauge_map_val f A.gauge) P

/-- The zero reference of a mapped reading, normalized, is the image of the zero reference of the
reading normalized. -/
theorem OrdinaryBalancedReading.mapBy_zero_normalized (f : K →+* K')
    {H : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {H' : Matrix (Fin (w + 1)) (Fin (w + 1)) K'}
    (hH : H.map f = H') {χ : K} (A : OrdinaryBalancedReading H χ) :
    (A.mapBy f hH).normalized (A.mapBy f hH).zero.physicalInverse =
      (A.normalized A.zero.physicalInverse).map f := by
  have h : (A.mapBy f hH).zero.physicalInverse = A.zero.physicalInverse.map f :=
    OrdinaryGapBoard.mapBy_physicalInverse f hH A.zero
  rw [h]
  exact A.mapBy_normalized f hH _

/-- The cap reference of a mapped reading, normalized. -/
theorem OrdinaryBalancedReading.mapBy_cap_normalized (f : K →+* K')
    {H : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {H' : Matrix (Fin (w + 1)) (Fin (w + 1)) K'}
    (hH : H.map f = H') {χ : K} (A : OrdinaryBalancedReading H χ) :
    (A.mapBy f hH).normalized (A.mapBy f hH).cap.physicalInverse =
      (A.normalized A.cap.physicalInverse).map f := by
  have h : (A.mapBy f hH).cap.physicalInverse = A.cap.physicalInverse.map f :=
    OrdinaryGapBoard.mapBy_physicalInverse f hH A.cap
  rw [h]
  exact A.mapBy_normalized f hH _

end Transport

section Cap

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)

/-- **The reference cap normalized in its own gauge** (a copy of the private lemma of the physical
reference module). -/
theorem reference_cap_normalized {D : Diagram} (A : OneTailActualCap D w)
    (c : HasPhysicalSquareCutBefore D (w + 1)) :
    normalizedInverse (capSeriesGauge w (ordinaryMarkedCapUnit D w c))
      A.physicalBoard.physicalInverse = liveCapNormalized A.physicalBoard.inverse A.no_zero := by
  have hn : (0 : Seat) ∉ Set.range (capFlag A.cols) := by
    rintro ⟨j, hj⟩
    exact A.no_zero (hj ▸ j.property)
  let g := ordinaryMarkedCapUnit D w c
  let v := creationColumn A.physicalBoard.physicalInverse (rawBeforePole w) (Pi.single (0 : Seat) 1)
  have hG : capSeriesGauge w g =
      physicalCapGauge (rawBeforePole w) (capFlag A.rows) (capFlag A.cols)
        A.physicalBoard.inverse hn := by
    apply Units.ext
    change Shields.toeplitzLower (fun k => PowerSeries.coeff k (g : PowerSeries PhysicalCoframeField)) (w + 1) =
      Shields.toeplitzLower (columnCoefficients v) (w + 1)
    apply Matrix.ext
    intro i j
    rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
    split_ifs with h
    · have hk : i.val - j.val < w + 1 := (Nat.sub_le _ _).trans_lt i.isLt
      rw [columnCoefficients, dite_eq_left hk]
      change PowerSeries.coeff (i.val - j.val) (directedMarkedCap D w : PowerSeries PhysicalCoframeField) = _
      rw [Polynomial.coeff_coe]
      exact ordinary_one_tail_actual_cap_creation A ⟨i.val - j.val, hk⟩
    · rfl
  exact congrArg (fun G => normalizedInverse G A.physicalBoard.physicalInverse) hG


/-- **The normalized cap inverse of the physical-letter reading of an actual cap** is the image of
the original live cap normalization along the positive raw embedding. -/
theorem oneTailReadingPhys_cap_normalized {D : Diagram}
    (A : OneTailActualCap D w) (c : HasPhysicalSquareCutBefore D (w + 1))
    (α : markedCapLowerField w)
    (pr V Z : OrdinaryGapBoard (rawBeforePole w)) (s t : Fin (w + 1))
    (hflags : A.physicalBoard.IsLiteralOrdinaryCap V Z s t)
    (hcols : pr.cols = A.physicalBoard.cols)
    (hrows : ∀ i ∈ A.physicalBoard.rows, i ≠ Fin.last w → i ∈ pr.rows)
    (L : PowerSeries PhysicalCoframeField) (hL : PowerSeries.constantCoeff L = 1)
    (hres : (fun j => (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField) (Fin.last w) j +
      (rawBeforePole w * pr.physicalInverse) (Fin.last w) j) = coframeRow w L)
    (hborder : ordinaryBalancedRaw w α • V.physicalInverse =
      ordinaryBalancedRaw w α • pr.physicalInverse -
        coframeTensor w (ordinaryMappedCapCenter D w α) L)
    (hzero : 0 ∉ Z.cols ∨ Fin.last w ∉ Z.rows ∨ Z.HasZeroCut) :
    let R := oneTailReadingPhys A c α pr V Z s t hflags hcols hrows L hL hres hborder hzero
    R.normalized R.cap.physicalInverse =
      (liveCapNormalized A.physicalBoard.inverse A.no_zero).map
        (positiveRawEmbedding : PhysicalCoframeField →+* CohField) := by
  intro R
  let f : PhysicalCoframeField →+* CohField := positiveRawEmbedding
  let g := ordinaryMarkedCapUnit D w c
  have h1 : R.cap.physicalInverse = A.physicalBoard.physicalInverse.map f :=
    OrdinaryGapBoard.mapBy_physicalInverse f (one_tail_raw_before_pole_map w) A.physicalBoard
  have h2 : R.normalized R.cap.physicalInverse =
      normalizedInverse (capSeriesGauge w (Units.map (PowerSeries.map f).toMonoidHom g))
        (A.physicalBoard.physicalInverse.map f) := by
    rw [← h1]
    exact rfl
  rw [h2, ← reference_cap_normalized A c]
  exact normalizedInverse_map_of_gauge f (capSeriesGauge w g)
    (capSeriesGauge w (Units.map (PowerSeries.map f).toMonoidHom g))
    (capSeriesGauge_map_val f g) _


/-- **The first stride window of the padded whole is the normalized cap inverse of the reading.**
For the forward whole `F` of the ordinary grid, with its actual cap `A` and the reading built from
`A`, the window at stride position `0` of the padded normalized whole equals
`R.normalized R.cap.physicalInverse`, that is `I` of the two-cap energy. -/
theorem live_site_first_window {F : Diagram} (hF : IsConnectedSkew F) {N M p : ℕ}
    (hNF : span F = N + 1) (hTop : (cellProfile F).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hN : N + 1 = M * p + w) (hp : w < p) (hM : 2 ≤ M)
    (grid : OrdinaryRibbonGridCuts F M p w)
    (A : OneTailActualCap F w) (c : HasPhysicalSquareCutBefore F (w + 1))
    (α : markedCapLowerField w)
    (pr V Z : OrdinaryGapBoard (rawBeforePole w)) (s t : Fin (w + 1))
    (hflags : A.physicalBoard.IsLiteralOrdinaryCap V Z s t)
    (hcols : pr.cols = A.physicalBoard.cols)
    (hrows : ∀ i ∈ A.physicalBoard.rows, i ≠ Fin.last w → i ∈ pr.rows)
    (L : PowerSeries PhysicalCoframeField) (hL : PowerSeries.constantCoeff L = 1)
    (hres : (fun j => (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField) (Fin.last w) j +
      (rawBeforePole w * pr.physicalInverse) (Fin.last w) j) = coframeRow w L)
    (hborder : ordinaryBalancedRaw w α • V.physicalInverse =
      ordinaryBalancedRaw w α • pr.physicalInverse -
        coframeTensor w (ordinaryMappedCapCenter F w α) L)
    (hzero : 0 ∉ Z.cols ∨ Fin.last w ∉ Z.rows ∨ Z.HasZeroCut) :
    let R := oneTailReadingPhys A c α pr V Z s t hflags hcols hrows L hL hres hborder hzero
    padPath (paddedWholeCoframeCap (cellProfile F).2 hTop).normalized p (w + 1) 0 =
      R.normalized R.cap.physicalInverse := by
  intro R
  have hmp : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
  have h0 : 0 * p + (w + 1) ≤ N + 1 := by omega
  rw [oneTailReadingPhys_cap_normalized A c α pr V Z s t hflags hcols hrows L hL hres hborder hzero]
  have hmap := ordinary_one_tail_actual_cap_window_map (oneTailOriginalRead F hF hNF false) hN hp hM
    grid A
  have hb := padWin_eq_band_false hF hNF hTop (p := p) (w := w) (j := 0) h0
  have hpad : padPath (paddedWholeCoframeCap (cellProfile F).2 hTop).normalized p (w + 1) 0 =
      padWin (paddedWholeCoframeCap (cellProfile F).2 hTop).normalized (0 * p) w := rfl
  exact (hpad.trans hb).trans hmap.symm

/-- **The first stride window of the padded whole of the half-turn is the normalized cap inverse of the reading.**
For the forward whole `F` of the ordinary grid, with its actual cap `A` and the reading built from
`A`, the window at stride position `0` of the padded normalized whole equals
`R.normalized R.cap.physicalInverse`, that is `I` of the two-cap energy. -/
theorem live_site_first_window_turned {F : Diagram} (hF : IsConnectedSkew F) {N M p : ℕ}
    (hNF : span F = N + 1) (hTop : (cellProfile F).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hN : N + 1 = M * p + w) (hp : w < p) (hM : 2 ≤ M)
    (grid : OrdinaryRibbonGridCuts (rotate F) M p w)
    (A : OneTailActualCap (rotate F) w) (c : HasPhysicalSquareCutBefore (rotate F) (w + 1))
    (α : markedCapLowerField w)
    (pr V Z : OrdinaryGapBoard (rawBeforePole w)) (s t : Fin (w + 1))
    (hflags : A.physicalBoard.IsLiteralOrdinaryCap V Z s t)
    (hcols : pr.cols = A.physicalBoard.cols)
    (hrows : ∀ i ∈ A.physicalBoard.rows, i ≠ Fin.last w → i ∈ pr.rows)
    (L : PowerSeries PhysicalCoframeField) (hL : PowerSeries.constantCoeff L = 1)
    (hres : (fun j => (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField) (Fin.last w) j +
      (rawBeforePole w * pr.physicalInverse) (Fin.last w) j) = coframeRow w L)
    (hborder : ordinaryBalancedRaw w α • V.physicalInverse =
      ordinaryBalancedRaw w α • pr.physicalInverse -
        coframeTensor w (ordinaryMappedCapCenter (rotate F) w α) L)
    (hzero : 0 ∉ Z.cols ∨ Fin.last w ∉ Z.rows ∨ Z.HasZeroCut) :
    let R := oneTailReadingPhys A c α pr V Z s t hflags hcols hrows L hL hres hborder hzero
    padPath (paddedWholeCoframeCap (cellProfile F).2.rotate
        ((profile_rotate_top (cellProfile F).2).trans hTop)).normalized p (w + 1) 0 =
      R.normalized R.cap.physicalInverse := by
  intro R
  have hmp : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
  have h0 : 0 * p + (w + 1) ≤ N + 1 := by omega
  rw [oneTailReadingPhys_cap_normalized A c α pr V Z s t hflags hcols hrows L hL hres hborder hzero]
  have hmap := ordinary_one_tail_actual_cap_window_map (oneTailOriginalRead F hF hNF true) hN hp hM
    grid A
  have hb := padWin_eq_band_true hF hNF hTop (p := p) (w := w) (j := 0) h0
  have hpad : padPath (paddedWholeCoframeCap (cellProfile F).2.rotate
        ((profile_rotate_top (cellProfile F).2).trans hTop)).normalized p (w + 1) 0 =
      padWin (paddedWholeCoframeCap (cellProfile F).2.rotate
        ((profile_rotate_top (cellProfile F).2).trans hTop)).normalized (0 * p) w := rfl
  exact (hpad.trans hb).trans hmap.symm

end Cap

end SkewRestorationBash
