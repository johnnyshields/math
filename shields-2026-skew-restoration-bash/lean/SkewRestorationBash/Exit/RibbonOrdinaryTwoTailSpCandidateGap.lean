/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpCandidateFlags
import SkewRestorationBash.OrdinaryZeroPencil

/-!
# The candidate gap

The live and zero candidate boards of the overlap \(U\) differ, in the actual cap gauge of the
mate, by a nonzero multiple of the common row of the paired cap product.  The two caps are the
first-window boards of the two readings; the nonzero scalar is forced by the real omitted row slot,
and the zero board may be a spanning connected board.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)
open SkewRibbonPeriod (betaX betaY)

/-- A normalized coefficient sequence is the Toeplitz gauge of a unit series. -/
theorem tts_gauge_series (w : ℕ) (a : ℕ → CohField) (h0 : a 0 = 1) :
    ∃ g : (PowerSeries CohField)ˣ, capSeriesGauge w g = toeplitzGaugeUnit (w + 1) h0 ∧
      ∀ i, PowerSeries.coeff i (g : PowerSeries CohField) = a i := by
  have hu : IsUnit (PowerSeries.mk a : PowerSeries CohField) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have : PowerSeries.constantCoeff (PowerSeries.mk a : PowerSeries CohField) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, h0]
    rw [this]; exact isUnit_one
  refine ⟨hu.unit, ?_, fun i => ?_⟩
  · apply Units.ext
    apply Matrix.ext
    intro i j
    change Shields.toeplitzLower (fun n => PowerSeries.coeff n (hu.unit : PowerSeries CohField))
        (w + 1) i j = Shields.toeplitzLower a (w + 1) i j
    simp only [Shields.toeplitzLower_apply, IsUnit.unit_spec, PowerSeries.coeff_mk]
  · simp [PowerSeries.coeff_mk]

/-- **The candidate gap.**  The unit series `g`, `h` are the cap gauges of the two readings, and
`(h * g)` is the paired cap product whose common row carries both gaps. -/
theorem tts_candidate_gap {H H₂ U : Diagram} (eH : H₂ = rotate H) (hH : IsConnectedSkew H) (hU : IsConnectedSkew U)
    {N M p w : ℕ} (hT : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hTr : (cellProfile H₂).2.xi 0 = ((N + 1 : ℕ) : ℤ)) (hN : N + 1 = M * p + w)
    (hw : w < p) (hM : 0 < M) (cH : OrdinaryRibbonGridCuts H M p w)
    (cHr : OrdinaryRibbonGridCuts H₂ M p w) (hUw : span U = w)
    (hspan : span H = M * p + w)
    {x y : ℤ} (hx : x ∈ betaX U) (hy : y ∈ betaY U)
    (hcal : OrdinaryCapCalibratedWords H U M p w x y)
    (s t : Fin (w + 1)) (hsx : (s.val : ℤ) = x) (hty : (t.val : ℤ) = y)
    (V Z Vo Zo : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hV : ∀ i : Fin (w + 1),
      (i ∈ V.rows ↔ (i.val : ℤ) ∈ betaX U) ∧ (i ∈ V.cols ↔ (i.val : ℤ) ∈ betaY U))
    (hZr : Z.rows = V.rows.erase s) (hZc : Z.cols = V.cols.erase t)
    (hVo : ∀ i : Fin (w + 1), (i ∈ Vo.rows ↔ i.rev ∈ V.cols) ∧ (i ∈ Vo.cols ↔ i.rev ∈ V.rows))
    (hZo : ∀ i : Fin (w + 1), (i ∈ Zo.rows ↔ i.rev ∈ Z.cols) ∧ (i ∈ Zo.cols ↔ i.rev ∈ Z.rows))
    (hVt : ordinaryCapTurn Vo.physicalInverse = V.physicalInverse)
    (hZt : ordinaryCapTurn Zo.physicalInverse = Z.physicalInverse) :
    ∃ (hgF : wholeCreationCoefficients (cellProfile H).2 hT 0 = 1)
      (hgR : wholeCreationCoefficients (cellProfile H₂).2 hTr 0 = 1)
      (g h : (PowerSeries CohField)ˣ),
      capSeriesGauge w g = toeplitzGaugeUnit (w + 1) hgF ∧
      capSeriesGauge w h = toeplitzGaugeUnit (w + 1) hgR ∧
      (∀ i, PowerSeries.coeff i (g : PowerSeries CohField) =
        wholeCreationCoefficients (cellProfile H).2 hT i) ∧
      (∀ i, PowerSeries.coeff i (h : PowerSeries CohField) =
        wholeCreationCoefficients (cellProfile H₂).2 hTr i) ∧
      ∃ k : CohField, k ≠ 0 ∧
        normalizedInverse (toeplitzGaugeUnit (w + 1) hgF) V.physicalInverse -
          normalizedInverse (toeplitzGaugeUnit (w + 1) hgF) Z.physicalInverse =
        k • coframeTensor w 1 ((h : PowerSeries CohField) * (g : PowerSeries CohField)) := by
  subst eH
  obtain ⟨hgF, C, hCw, -, hcrF⟩ := tts_cap_board_words hH hT hN hw hM cH
  obtain ⟨hgR, Co, hCow, -, hcrR⟩ := tts_cap_board_words (isConnectedSkew_rotate hH) hTr
    (by rw [hN]) hw hM cHr
  obtain ⟨g, hgG, hgc⟩ := tts_gauge_series w _ hgF
  obtain ⟨h, hhG, hhc⟩ := tts_gauge_series w _ hgR
  obtain ⟨hc0, hco0, hrV, hrZ, hcV, hcZ, hrVo, hrZo, hcVo, hcZo, hs, hsZ⟩ :=
    tts_candidate_containments rfl hH hU hUw hspan hx hy hcal s t hsx hty C Co V Z Vo Zo hCw hCow hV
      hZr hZc hVo hZo
  obtain ⟨k, hk, hkeq⟩ := ordinary_candidate_gap_of_actual_caps C V Z Co Vo Zo g h
    (by rw [hgG]; exact hcrF) (by rw [hhG]; exact hcrR) hc0 hco0 hrV hrZ hcV hcZ hrVo hrZo hcVo
    hcZo hVt hZt s hs hsZ
  exact ⟨hgF, hgR, g, h, hgG, hhG, hgc, hhc, k, hk, by rw [← hgG]; exact hkeq⟩

end SkewRestorationBash
