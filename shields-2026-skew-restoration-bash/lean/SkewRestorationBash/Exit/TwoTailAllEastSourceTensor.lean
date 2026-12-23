/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonLiveWindowSourceTensor
import SkewRestorationBash.Exit.RibbonLiveWindowSourceS0

/-!
# The cap multiplier of the source at a pin whose word is a known head

`sourceHgCore` with the cap gauge at the root supplied as a hypothesis: the first series of the
residue of the occupied head of the source agrees through degree `w` with the cap multiplier of
the source cap whenever the cap gauge at the root is the coframe of the word of the pin.  At a pin
of the spanning zero head the hypothesis is the cap-center statement for that head.

Sorry-free.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction MarkedInner

local notation "Kphys" => PhysicalCoframeField

set_option maxHeartbeats 800000 in
-- The comparison runs through the exported window data.
/-- **The cap multiplier of the source at an occupied pin**, for a read diagram with its grid
cuts.  TODO-COPIED flag blocks from `ordinary_one_tail_source_live_reference`. -/
theorem sourceHgCoreCentered {ω : MarkedInner} {M N : ℕ} {H W : Diagram}
    (hw : 0 < ω.width) (hwp : ω.width < ω.period.toNat) (hH : IsConnectedSkew H)
    (hNH : span H = N + 1) (hN : N + 1 = M * ω.period.toNat + ω.width)
    (cH : OrdinaryRibbonGridCuts H M ω.period.toNat ω.width)
    (hcap : HasPhysicalSquareCutBefore H (ω.width + 1))
    (α : markedCapLowerField ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < M)
    (Q : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) PhysicalCoframeField)
    (hQ : Q.map positiveRawEmbedding =
      oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j)
    (hcorner : oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
      (Fin.last ω.width) = -(noTailTopEval ω.width (X - C α))⁻¹)
    (right left : PowerSeries (markedCapLowerField ω.width))
    (hleft : PowerSeries.constantCoeff (left *
      (liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcap).lowerInverse
        (OneTailActualCap.ofCut H ω.width hcap).no_zero :
          PowerSeries (markedCapLowerField ω.width))) = 1)
    (hcl : HasClearedLiveMatrix (markedCapRawEval ω.width) α Q
      (-coframeTensor ω.width ((↑(liveCapGaugeResidue α
        (OneTailActualCap.ofCut H ω.width hcap).lowerInverse
        (OneTailActualCap.ofCut H ω.width hcap).no_zero)⁻¹ :
          PowerSeries (markedCapLowerField ω.width)) * right)
        (left * (liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcap).lowerInverse
          (OneTailActualCap.ofCut H ω.width hcap).no_zero :
            PowerSeries (markedCapLowerField ω.width)))))
    (hWc : IsConnectedSkew W) (hWw : span W = ω.width)
    (hwords : ∀ k : ℕ, k ≤ ω.width →
      Xw H ((j * ω.period.toNat + k : ℕ) : ℤ) = Xw W (k : ℤ) ∧
      Yw H ((j * ω.period.toNat + k : ℕ) : ℤ) = Yw W (k : ℤ))
    (hcenter : ∀ i : Fin (ω.width + 1),
      algebraMap (markedCapLowerField ω.width) PhysicalCoframeField
        (PowerSeries.coeff i.val (liveCapGaugeResidue α
          (OneTailActualCap.ofCut H ω.width hcap).lowerInverse
          (OneTailActualCap.ofCut H ω.width hcap).no_zero :
            PowerSeries (markedCapLowerField ω.width))) = (cellPhysicalCoframe W).coeff i.val) :
    PowerSeries.trunc (ω.width + 1)
      (liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcap).lowerInverse
        (OneTailActualCap.ofCut H ω.width hcap).no_zero :
          PowerSeries (markedCapLowerField ω.width)) =
      PowerSeries.trunc (ω.width + 1) right := by
  have hinj : Function.Injective (noTailTopEval ω.width) :=
    positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw)
  have hχ : noTailTopEval ω.width (X - C α) ≠ 0 := fun h0 =>
    Polynomial.X_sub_C_ne_zero α (hinj (by rw [h0, map_zero]))
  have hlive : oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
      (Fin.last ω.width) ≠ 0 := by
    rw [hcorner]; exact neg_ne_zero.mpr (inv_ne_zero hχ)
  have hG0 := liveCapGaugeResidue_const (OneTailActualCap.ofCut H ω.width hcap) α
  set G : (PowerSeries (markedCapLowerField ω.width))ˣ :=
    liveCapGaugeResidue α (OneTailActualCap.ofCut H ω.width hcap).lowerInverse
      (OneTailActualCap.ofCut H ω.width hcap).no_zero with hG
  have hGi0 : PowerSeries.constantCoeff (↑G⁻¹ : PowerSeries (markedCapLowerField ω.width)) = 1 := by
    have h := congrArg PowerSeries.constantCoeff (Units.inv_mul G)
    rw [map_mul, hG0, mul_one, map_one] at h
    exact h
  have hcorner' := cleared_corner_neg_one hw hcl (by rw [hQ]; exact hcorner)
  have hright : PowerSeries.constantCoeff right = 1 := by
    have h := hcorner'
    simp only [Matrix.neg_apply, coframeTensor, Matrix.vecMulVec_apply, coframeColumn, coframeRow,
      Fin.rev_last, Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hGi0,
      one_mul] at h
    have h2 : PowerSeries.constantCoeff right * PowerSeries.constantCoeff
        (left * (G : PowerSeries (markedCapLowerField ω.width))) = 1 := by
      rw [map_mul]; linear_combination -h
    rw [map_mul] at h2 hleft
    rw [hleft, mul_one] at h2
    exact h2
  obtain ⟨V, Rs, q, hVc, hVw, hRs, hq0, htr, hVwords⟩ :=
    windowRightRealizedCore hw hwp hH hNH hN cH hcap α hj hjM hlive Q hQ right left hright hleft hcl
  have hVW : cellPhysicalCoframe V = cellPhysicalCoframe W :=
    cellPhysicalCoframe_eq_of_words V W hVc hWc hVw hWw (fun k hk => by
      obtain ⟨h1, h2⟩ := hVwords k hk
      obtain ⟨h3, h4⟩ := hwords k hk
      exact ⟨h1.symm.trans h3, h2.symm.trans h4⟩)
  rw [htr]
  apply Polynomial.ext
  intro n
  rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc]
  by_cases hn : n < ω.width + 1
  · rw [ite_eq_left hn, ite_eq_left hn]
    apply (algebraMap (markedCapLowerField ω.width) PhysicalCoframeField).injective
    have h1 := hcenter ⟨n, hn⟩
    have h2 := hRs ⟨n, hn⟩
    rw [hVW] at h2
    exact h1.trans h2.symm
  · rw [ite_eq_right hn, ite_eq_right hn]


end SkewRestorationBash
