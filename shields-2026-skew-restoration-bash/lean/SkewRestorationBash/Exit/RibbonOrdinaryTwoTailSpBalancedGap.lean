/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpCandidateGap
import SkewRestorationBash.Exit.OneTailLiveSiteWindows
import SkewRestorationBash.OrdinaryBalancedTurn
import SkewRestorationBash.Exit.OneTailFrameOffset
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpGapEq

/-!
# The two gaps of the candidate boards are equal

The live-to-zero gap of the forward candidates, in the cap gauge of the forward reading, and that of
the turned candidates, in the cap gauge of the turned reading, are one and the same matrix: each is
a multiple of the common row of the paired cap product, the frame turn exchanges them and fixes that
row, and both multiples read the same corner entry.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewRibbonPeriod (betaX betaY)
open SkewCoframeRigidity.Coframe (CohField)

section GapEqual

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Mat" => Matrix Seat Seat CohField

/-- The frame turn fixes the common row of the paired cap product. -/
theorem tts_turn_pole_tensor (g h : (PowerSeries CohField)ˣ) :
    ordinaryCapFrameTurn g h (coframeTensor w 1 ((h : PowerSeries CohField) * (g : PowerSeries CohField))) =
      coframeTensor w 1 ((h : PowerSeries CohField) * (g : PowerSeries CohField)) := by
  let ρ := coframeRow w ((g : PowerSeries CohField) * (h : PowerSeries CohField))
  let U := Matrix.vecMulVec (Pi.single 0 1 : Seat → CohField) ρ
  let E : Seat → CohField := Pi.single 0 1
  let L : Seat → CohField := Pi.single (Fin.last w) 1
  let p : PowerSeries CohField := ↑(h * g)
  let G := capSeriesGauge w (h * g)
  have hp : ((g : PowerSeries CohField) * (h : PowerSeries CohField)) = p := by
    dsimp only [p, Units.val_mul]
    exact mul_comm _ _
  have hp' : ((h : PowerSeries CohField) * (g : PowerSeries CohField)) = p := by
    dsimp only [p, Units.val_mul]
  have hT : coframeTensor w 1 ((h : PowerSeries CohField) * (g : PowerSeries CohField)) = U := by
    rw [hp']
    unfold coframeTensor
    rw [coframeColumn_one_single]
    simp only [U, ρ, hp]
  rw [hT]
  have hcol : (G : Mat) *ᵥ E = coframeColumn w p := by
    change Shields.toeplitzLower (fun k => (PowerSeries.coeff k) p) (w + 1) *ᵥ E = _
    exact toeplitz_lower_mulVec_first _ w
  have hrow : L ᵥ* (G : Mat) = ρ := by
    rw [show L = Pi.single (Fin.last w) 1 from rfl, Matrix.single_one_vecMul]
    funext j
    change Shields.toeplitzLower (fun k => (PowerSeries.coeff k) p) (w + 1) (Fin.last w) j =
      (PowerSeries.coeff j.rev.val) ((g : PowerSeries CohField) * (h : PowerSeries CohField))
    rw [hp, Shields.toeplitzLower_apply, Fin.val_last,
      ite_eq_left (Nat.lt_succ_iff.mp j.isLt)]
    simp only [Fin.val_rev]
    exact congrArg (fun t => PowerSeries.coeff t p) (by omega)
  have ht : ordinaryCapTurn U = Matrix.vecMulVec (coframeColumn w p) L := by
    apply Matrix.ext
    intro i j
    change E j.rev * ρ i.rev = (coframeColumn w p) i * L j
    have hE : E j.rev = L j := by
      by_cases hj : j = Fin.last w
      · rw [hj]
        simp [E, L]
      · have hj' : j.rev ≠ 0 := by
          intro h
          apply hj
          simpa only [Fin.rev_rev, Fin.rev_zero] using congrArg Fin.rev h
        simp [E, L, Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj']
    rw [hE, show ρ i.rev = (coframeColumn w p) i from by simp [ρ, coframeRow, hp], mul_comm]
  change (↑G⁻¹ : Mat) * ordinaryCapTurn U * (G : Mat) = _
  rw [ht, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← hcol, Matrix.mulVec_mulVec,
    Units.inv_mul, Matrix.one_mulVec, hrow]

theorem tts_frame_turn_smul (g h : (PowerSeries CohField)ˣ) (a : CohField) (A : Mat) :
    ordinaryCapFrameTurn g h (a • A) = a • ordinaryCapFrameTurn g h A := by
  have he : ordinaryCapTurn (a • A) = a • ordinaryCapTurn A := rfl
  simp only [ordinaryCapFrameTurn, he, mul_smul_comm, smul_mul_assoc]

end GapEqual

/-- **The two gaps of the candidate boards are equal.** -/
theorem tts_candidate_gaps_equal {H U : Diagram} (hH : IsConnectedSkew H) (hU : IsConnectedSkew U)
    {N M p w : ℕ} (hT : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hTr : (cellProfile (rotate H)).2.xi 0 = ((N + 1 : ℕ) : ℤ)) (hN : N + 1 = M * p + w)
    (hw : w < p) (hM : 0 < M) (cH : OrdinaryRibbonGridCuts H M p w)
    (cHr : OrdinaryRibbonGridCuts (rotate H) M p w) (hUw : span U = w)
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
    (hVt' : ordinaryCapTurn V.physicalInverse = Vo.physicalInverse)
    (hZt : ordinaryCapTurn Zo.physicalInverse = Z.physicalInverse)
    (hZt' : ordinaryCapTurn Z.physicalInverse = Zo.physicalInverse) :
    ∃ (hgF : wholeCreationCoefficients (cellProfile H).2 hT 0 = 1)
      (hgR : wholeCreationCoefficients (cellProfile (rotate H)).2 hTr 0 = 1),
      normalizedInverse (toeplitzGaugeUnit (w + 1) hgF) V.physicalInverse -
          normalizedInverse (toeplitzGaugeUnit (w + 1) hgF) Z.physicalInverse =
        normalizedInverse (toeplitzGaugeUnit (w + 1) hgR) Vo.physicalInverse -
          normalizedInverse (toeplitzGaugeUnit (w + 1) hgR) Zo.physicalInverse := by
  obtain ⟨hgF, C, hCw, -, hcrF⟩ := tts_cap_board_words hH hT hN hw hM cH
  obtain ⟨hgR, Co, hCow, -, hcrR⟩ := tts_cap_board_words (isConnectedSkew_rotate hH) hTr
    (by rw [hN]) hw hM cHr
  obtain ⟨g, hgG, hgc⟩ := tts_gauge_series w _ hgF
  obtain ⟨h, hhG, hhc⟩ := tts_gauge_series w _ hgR
  obtain ⟨hc0, hco0, hrV, hrZ, hcV, hcZ, hrVo, hrZo, hcVo, hcZo, hs, hsZ⟩ :=
    tts_candidate_containments rfl hH hU hUw hspan hx hy hcal s t hsx hty C Co V Z Vo Zo hCw hCow
      hV hZr hZc hVo hZo
  obtain ⟨k, hk, hkeq⟩ := ordinary_candidate_gap_of_actual_caps C V Z Co Vo Zo g h
    (by rw [hgG]; exact hcrF) (by rw [hhG]; exact hcrR) hc0 hco0 hrV hrZ hcV hcZ hrVo hrZo hcVo
    hcZo hVt hZt s hs hsZ
  -- the turned gap
  have ht : t ∈ V.cols := (hV t).2.mpr (by rw [hty]; exact hy)
  have hts : t.rev ∈ Vo.rows := (hVo t.rev).1.mpr (by rw [Fin.rev_rev]; exact ht)
  have htsZ : t.rev ∉ Zo.rows := by
    intro hmem
    have := (hZo t.rev).1.mp hmem
    rw [Fin.rev_rev, hZc] at this
    simp at this
  obtain ⟨k', hk', hkeq'⟩ := ordinary_candidate_gap_of_actual_caps Co Vo Zo C V Z h g
    (by rw [hhG]; exact hcrR) (by rw [hgG]; exact hcrF) hco0 hc0 hrVo hrZo hcVo hcZo hrV hrZ hcV
    hcZ hVt' hZt' t.rev hts htsZ
  have hturn : normalizedInverse (capSeriesGauge w g) V.physicalInverse -
      normalizedInverse (capSeriesGauge w g) Z.physicalInverse =
      k' • coframeTensor w 1 ((h : PowerSeries CohField) * (g : PowerSeries CohField)) := by
    have h1 := ordinary_cap_frame_turn_normalized g h Vo.physicalInverse
    have h2 := ordinary_cap_frame_turn_normalized g h Zo.physicalInverse
    rw [hVt] at h1
    rw [hZt] at h2
    rw [← h1, ← h2, ← ordinaryCapFrameTurn_sub, hkeq', tts_frame_turn_smul,
      mul_comm (g : PowerSeries CohField) (h : PowerSeries CohField), tts_turn_pole_tensor]
  have hB : PowerSeries.constantCoeff ((h : PowerSeries CohField) * (g : PowerSeries CohField)) = 1 := by
    rw [map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hgc 0, hhc 0, hgF, hgR, one_mul]
  have hcorner := tts_cohTensor_corner w _ hB
  have hkk : k = k' := by
    have e := hkeq.symm.trans hturn
    have := congrArg (fun A : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField => A 0 (Fin.last w)) e
    simpa [hcorner] using this
  refine ⟨hgF, hgR, ?_⟩
  rw [← hgG, ← hhG, hkeq, hkeq', mul_comm (g : PowerSeries CohField) (h : PowerSeries CohField), hkk]

end SkewRestorationBash
