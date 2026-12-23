/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedOneRegular
import SkewRestorationBash.Exit.TwoTailSplitTrailSource
import SkewRestorationBash.Exit.TwoTailSplitSourceTensor
import SkewRestorationBash.Exit.MixedLivePinChart

/-!
# The cap gauge of a source reading at the root of the mark, from one live window

A window of a source reading with the words of a connected board `U`, whose cap contains the
window rows and whose window columns are contained in the cap columns, has the residue
`-coframeTensor w 1 S` at the root of the monic of `U` (`tts_source_window_tensor`); the pole of the
same window against the cap gauge has the residue `-coframeTensor w (g⁻¹ R) v`.  The two tensors
agree, so the output is one and the cap gauge at the root is the right coframe of `U` through
degree `w`.

Sorry-free.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)

section OneGauge

/-- **The cap gauge of a source reading is the coframe of its live board.** -/
theorem mixed_source_reading_gauge {N M p w : ℕ} (D : NoTailRead N) (hD : IsConnectedSkew D.diagram)
    (hN : M * p ≤ N + 1) (hw : 0 < w) (hp : w < p) {j : ℕ} (hj : 0 < j) (hjM : j < M)
    (cuts : TtsPinCuts D.diagram p w j) (cap : OneTailActualCap D.diagram w)
    {U : Diagram} (hU : IsConnectedSkew U) (hspan : span U = w)
    (hword : ∀ k : ℕ, k ≤ w → Xw D.diagram ((j * p + k : ℕ) : ℤ) = Xw U k ∧
      Yw D.diagram ((j * p + k : ℕ) : ℤ) = Yw U k)
    (hcapX : ∀ x : ℕ, 1 ≤ x → x ≤ w → Xw D.diagram (x : ℤ) = 1 →
      Xw D.diagram ((j * p + x : ℕ) : ℤ) = 1)
    (hcapY : ∀ y : ℕ, 1 ≤ y → y ≤ w → Yw D.diagram ((j * p + y : ℕ) : ℤ) = 1 →
      Yw D.diagram (y : ℤ) = 1)
    (α : markedCapLowerField w)
    (hα : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile U).2) :
    ∀ k : ℕ, k ≤ w → algebraMap (markedCapLowerField w) PhysicalCoframeField
      (PowerSeries.coeff k (liveCapGaugeResidue α cap.lowerInverse cap.no_zero :
        PowerSeries (markedCapLowerField w))) = (cellPhysicalCoframe U).coeff k := by
  classical
  have hinj : Function.Injective (noTailTopEval w) :=
    positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw)
  have hJ : j * p + (w + 1) ≤ N + 1 := tts_band_bound hN hp hjM
  have hcapc : HasPhysicalSquareCutBefore D.diagram (w + 1) := cuts.1
  have hcap1 : 0 + (w + 1) ≤ N + 1 := by omega
  obtain ⟨β, P, r, l, hβ, hP, hrl, hres⟩ := tts_source_window_tensor D hD hN hw hp hj hjM cuts cap
    hU hspan hword hcapX hcapY
  have hαβ : β = α := by
    have h := hinj (hβ.trans hα.symm)
    have h' := sub_right_injective h
    exact (Polynomial.C_injective h'.symm).symm
  subst hαβ
  have hr : HasPhysicalSquareCutBefore D.diagram (j * p + (w + 1)) := by
    simpa only [Nat.add_assoc] using cuts.2.2
  obtain ⟨P', r', E, Pole, hP', hprof, -⟩ := tts_window_pole D hD hw (Nat.mul_pos hj (by omega))
    hcap1 hJ hcapc cuts.2.1 hr cap hU hspan hword β hα
  have hPP : P' = P := by
    apply Matrix.map_injective (f := positiveRawEmbedding) positiveRawEmbedding.injective
    change P'.map positiveRawEmbedding = P.map positiveRawEmbedding
    rw [hP', hP, tts_band_eq D hJ]
  subst hPP
  have hT := cleared_live_matrix_unique (markedCapRawEval w) (marked_cap_raw_eval_injective hw) β
    Pole.residue hres
  have hT' : Pole.tensor = coframeTensor w 1 (r * l) := neg_injective hT
  have hg0 := tts_cap_gauge_one cap β
  have hv : PowerSeries.constantCoeff (r * l) = 1 := by
    apply (algebraMap (markedCapLowerField w) PhysicalCoframeField).injective
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hrl 0 (Nat.zero_le _), map_one]
    simp
  have h1 : PowerSeries.constantCoeff (1 : PowerSeries (markedCapLowerField w)) = 1 := map_one _
  obtain ⟨hout, -⟩ := trunc_factors_of_normalized_coframe_tensor_eq w (tts_output_const Pole hg0)
    (tts_input_const Pole hg0) h1 hv hT'
  have hgr := trunc_unit_of_normalized (w + 1) Pole.right
    (liveCapGaugeResidue β cap.lowerInverse cap.no_zero) hout
  intro k hk
  have hc := congrArg (fun q : Polynomial (markedCapLowerField w) => q.coeff k) hgr
  simp only [PowerSeries.coeff_trunc, ite_eq_left (Nat.lt_succ_of_le hk)] at hc
  rw [hc]
  exact (tts_pole_coframes hU Pole hprof k hk).1

set_option maxHeartbeats 3200000 in
-- Both source readings, their windows, caps and words are assembled in one context.
/-- **The product of the two source cap gauges at the root of the mark.**  At a pin `j` with a live
forward window and its reflection `span D - j`, the forward cap gauge is the right coframe of the
mark (pin `j`, forward reading) and the turned cap gauge the right coframe of its half-turn (pin
`span D - j`, turned reading), so their product is the coframe product of the mark with its
half-turn.  Only the forward bit at `j` is used. -/
theorem mixed_source_gauge_product {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hbit : ordinarySourceLiveBit χ.D (j : ℤ) = true)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    (hcapF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcapFr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1)) :
    ∀ k : ℕ, k ≤ χ.ω.width → algebraMap (markedCapLowerField χ.ω.width) PhysicalCoframeField
      (PowerSeries.coeff k
        ((liveCapGaugeResidue α
            (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcapF).lowerInverse
            (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcapF).no_zero :
          PowerSeries (markedCapLowerField χ.ω.width)) *
         (liveCapGaugeResidue α
            (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcapFr).lowerInverse
            (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcapFr).no_zero :
          PowerSeries (markedCapLowerField χ.ω.width)))) =
        (cellPhysicalCoframe χ.ω.W * cellPhysicalCoframe (rotate χ.ω.W)).coeff k := by
  classical
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  have hw0 : 0 < χ.ω.width := hχ.1.2.2.2.width_pos_of_nonempty hW
  obtain ⟨hspF, hFcut, hFrcut⟩ := ordinary_ribbon_source_grid_cuts hχ.1.2.2.2 hp2 hD hI
  have hpw : χ.ω.width < χ.ω.period.toNat := by
    have h := hχ.1.2.2.2.2.2.1.2
    have hpZ : (χ.ω.period.toNat : ℤ) = χ.ω.period := hω.1.period_toNat_cast
    change (χ.ω.width : ℤ) < χ.ω.period at h
    rw [← hpZ] at h
    exact_mod_cast h
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hspF
  have hN' : span χ.D * χ.ω.period.toNat ≤ N + 1 := by omega
  have hspW : span χ.ω.W = χ.ω.width := rfl
  have hspWr : span (rotate χ.ω.W) = χ.ω.width := span_rotate
  have hbitW : ∀ k : ℕ, k ≤ χ.ω.width → Xw χ.ω.W k = 0 ∨ Xw χ.ω.W k = 1 := fun k hk =>
    Xw_bit hWc (by positivity) (by rw [hspW]; exact_mod_cast hk)
  -- the forward reading at the pin `j`
  have hF1 := mixed_source_reading_gauge (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) hF
    (M := span χ.D) hN' hw0 hpw hj hjM
    ⟨hcapF, hFcut.1 j hj hjM.le, by
      have h := hFcut.2 j hjM
      rw [Nat.add_assoc] at h
      exact h⟩
    (OneTailActualCap.ofCut _ χ.ω.width hcapF) hWc hspW
    (fun k hk => mixed_live_window_words hχ hW hc hI hph hF hspF hj hjM hbit hk)
    (fun x h1 h2 h => by
      have hcw := (mixed_live_cap_words hχ hW hc hph rfl h2).1
      have hww := (mixed_live_window_words hχ hW hc hI hph hF hspF hj hjM hbit h2).1
      change Xw (χ.ω.compose χ.D) ((j * χ.ω.period.toNat + x : ℕ) : ℤ) = 1
      change Xw (χ.ω.compose χ.D) (x : ℤ) = 1 at h
      rw [hww]
      rw [hcw] at h
      have hb := hbitW x h2
      by_cases hxs : (x : ℤ) = s
      · rw [ite_eq_left hxs] at h
        omega
      · rw [ite_eq_right hxs] at h
        omega)
    (fun y h1 h2 h => by
      have hcw := (mixed_live_cap_words hχ hW hc hph rfl h2).2
      have hww := (mixed_live_window_words hχ hW hc hI hph hF hspF hj hjM hbit h2).2
      change Yw (χ.ω.compose χ.D) (y : ℤ) = 1
      change Yw (χ.ω.compose χ.D) ((j * χ.ω.period.toNat + y : ℕ) : ℤ) = 1 at h
      rw [hww] at h
      rw [hcw]
      exact h)
    α hα
  -- the turned reading at the reflected pin
  have hj' : 0 < span χ.D - j := by omega
  have hjM' : span χ.D - j < span χ.D := by omega
  have hbit'' : ordinarySourceLiveBit χ.D ((span χ.D - (span χ.D - j) : ℕ) : ℤ) = true := by
    rw [Nat.sub_sub_self hjM.le]; exact hbit
  have hαr : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile (rotate χ.ω.W)).2 :=
    hα.trans (ordinary_one_tail_monic_of_whole hWc (isConnectedSkew_rotate hWc)
      (cellSchur_rotate χ.ω.W).symm)
  have hF2 := mixed_source_reading_gauge (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
    (isConnectedSkew_rotate hF) (M := span χ.D) hN' hw0 hpw hj' hjM'
    ⟨hcapFr, hFrcut.1 _ hj' hjM'.le, by
      have h := hFrcut.2 _ hjM'
      rw [Nat.add_assoc] at h
      exact h⟩
    (OneTailActualCap.ofCut _ χ.ω.width hcapFr) (isConnectedSkew_rotate hWc)
    (by rw [hspWr])
    (fun k hk => mixed_live_turned_window_words hχ hW hc hI hph hF hspF hj' hjM' hbit'' hk)
    (fun x h1 h2 h => mixed_live_turned_capX hχ hW hc hph hF rfl hspF hj' hjM' h2 h)
    (fun y h1 h2 h => mixed_live_turned_capY hχ hW hc hI hph hF rfl hspF hj' hjM' hbit'' h2 h)
    α hαr
  intro k hk
  rw [PowerSeries.coeff_mul, map_sum, Polynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro ab hab
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  rw [map_mul]
  exact congrArg₂ (· * ·) (hF1 ab.1 (by omega)) (hF2 ab.2 (by omega))

end OneGauge

end SkewRestorationBash
