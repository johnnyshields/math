/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.LiveSiteLast
import SkewRestorationBash.Exit.OneTailTerminalPair

/-!
# The last window of the half-turn of an original

For a forward whole of the ordinary grid with the readings of its two actual caps, the padded
normalized whole of the half-turn has at the stride position `M * p` the window `ψ (I R)`, where
`I R` is the normalized cap inverse of the forward reading and `ψ` is the cap-product turn of the
two reading gauges.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section LastTurned

variable {w : ℕ}

/-- **The last stride window of the padded whole of the half-turn.** -/
theorem live_site_last_window_turned {F : Diagram} (hF : IsConnectedSkew F) {N M p : ℕ}
    (hNF : span F = N + 1) (hTop : (cellProfile F).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hN : N + 1 = M * p + w) (hp : w < p) (hM : 2 ≤ M)
    (grid : OrdinaryRibbonGridCuts F M p w) (grid' : OrdinaryRibbonGridCuts (rotate F) M p w)
    (A : OneTailActualCap F w)
    (c : HasPhysicalSquareCutBefore F (w + 1)) (c' : HasPhysicalSquareCutBefore (rotate F) (w + 1))
    (α : markedCapLowerField w)
    (Ra Rb : OrdinaryBalancedReading (rawBeforePole w) (ordinaryBalancedRaw w α))
    (hcapa : Ra.cap = A.physicalBoard) (hgaugea : Ra.gauge = ordinaryMarkedCapUnit F w c)
    (hgaugeb : Rb.gauge = ordinaryMarkedCapUnit (rotate F) w c') :
    let R := Ra.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
      (one_tail_raw_before_pole_map w)
    let R' := Rb.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
      (one_tail_raw_before_pole_map w)
    padPath (paddedWholeCoframeCap (cellProfile F).2.rotate
        ((profile_rotate_top (cellProfile F).2).trans hTop)).normalized p (w + 1) M =
      ordinaryCapFrameTurn R.gauge R'.gauge (R.normalized R.cap.physicalInverse) := by
  intro R R'
  have hmp : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
  have hw : w < N + 1 := by omega
  have hA : M * p + (w + 1) ≤ N + 1 + 1 := by omega
  have hB : 0 + (w + 1) ≤ N + 1 + 1 := by omega
  have hB0 : 0 + (w + 1) ≤ N + 1 := by omega
  set G := (cellProfile F).2 with hG
  have hGr : G.rotate.xi 0 = ((N + 1 : ℕ) : ℤ) := (profile_rotate_top G).trans hTop
  have hGrr : G.rotate.rotate = G := Profile.rotate_rotate G
  have hGrr' : G.rotate.rotate.xi 0 = ((N + 1 : ℕ) : ℤ) := (profile_rotate_top G.rotate).trans hGr
  obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ := padded_actual_grid_window_cuts hF hN (j := M) le_rfl hTop
    grid grid'
  obtain ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩ := padded_actual_grid_window_cuts hF hN (j := 0)
    (Nat.zero_le _) hTop grid grid'
  have hz := padded_whole_congr (n := N) hGrr hGrr' hTop
  have hbr : ordinarySeatCut (paddedWholeCoframeCap G.rotate.rotate hGrr').negativeInverse
      (0 + (w + 1)) := by
    rw [hz]
    have := padded_negativeInverse_cut G hTop (0 * p + (w + 1)) a₂'
    simpa only [Nat.zero_mul, Nat.zero_add] using this
  let g := gridCoframeUnit (paddedWholeCoframeCap G.rotate hGr)
  let g' := gridCoframeUnit (paddedWholeCoframeCap G.rotate.rotate hGrr')
  have key := terminal_turn_bridge G.rotate hGr hN g g' (fun i _ => (grid_unit_coeff _ i).symm)
    (fun i _ => (grid_unit_coeff _ i).symm) hA hB hB0
    (padded_negativeInverse_cut G.rotate hGr _ b₁) hbr
  have hfirst := live_site_first_window_reading hF hNF hTop hN hp hM grid A c α Ra hcapa hgaugea
  have hQ0 : padPath (paddedWholeCoframeCap G hTop).normalized p (w + 1) 0 =
      (paddedWholeCoframeCap G hTop).normalized.submatrix (strideWindow hB)
        (strideWindow hB) := by
    rw [padPath_of_le _ p (w + 1) 0 (by omega)]
    exact window_cast _ (Nat.zero_mul p) _ _
  have h2 := whole_normalized_congr (n := N) ⟨_, G.rotate.rotate⟩ ⟨_, G⟩ (by simp [hGrr]) hGrr'
    hTop
  have hrot : (wholePhysicalCoframeCap G.rotate.rotate hGrr').normalized.submatrix
      (strideWindow hB0) (strideWindow hB0) = R.normalized R.cap.physicalInverse := by
    rw [h2]
    exact (padded_window_eq_unpadded G hTop hB hB0).symm.trans (hQ0.symm.trans hfirst)
  have hpsi := key.trans hrot
  have hcg : ∀ i ≤ w, PowerSeries.coeff i (g : PowerSeries CohField) =
      PowerSeries.coeff i (R'.gauge : PowerSeries CohField) := by
    intro i hi
    rw [grid_unit_coeff, padded_whole_coeff G.rotate hGr i (by omega),
      mapped_gauge_coeff c' Rb hgaugeb]
    have h := ordinary_no_tail_gauge_coeff_cut (oneTailOriginalRead F hF hNF true) hw c' i hi
    exact (congrFun (whole_creation_congr (n := N) (cellProfile (rotate F)) ⟨_, G.rotate⟩
      (cellProfile_rotate hF) _ hGr) i).symm.trans h
  have hcg' : ∀ i ≤ w, PowerSeries.coeff i (g' : PowerSeries CohField) =
      PowerSeries.coeff i (R.gauge : PowerSeries CohField) := by
    intro i hi
    rw [grid_unit_coeff, padded_whole_coeff G.rotate.rotate hGrr' i (by omega),
      mapped_gauge_coeff c Ra hgaugea]
    have h := ordinary_no_tail_gauge_coeff_cut (oneTailOriginalRead F hF hNF false) hw c i hi
    exact (congrFun (whole_creation_congr (n := N) ⟨_, G.rotate.rotate⟩ ⟨_, G⟩
      (by simp [hGrr]) hGrr' hTop) i).trans h
  have hψ : ordinaryCapFrameTurn (w := w) R.gauge R'.gauge =
      ordinaryCapFrameTurn (w := w) g' g :=
    frame_turn_congr (fun i hi => (hcg' i hi).symm) (fun i hi => (hcg i hi).symm)
  rw [hψ, ← hpsi, frame_turn_frame_turn, padPath_of_le _ p (w + 1) M hA]

end LastTurned

end SkewRestorationBash
