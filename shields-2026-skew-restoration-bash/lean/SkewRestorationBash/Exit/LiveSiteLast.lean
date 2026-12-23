/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.LiveSiteReadings
import SkewRestorationBash.Exit.FrameTurnGauge
import SkewRestorationBash.Exit.OneTailPaddedBridge
import SkewRestorationBash.Exit.OneTailTerminalSupport
import SkewRestorationBash.OrdinaryNoTailsGauge

/-!
# The last window of an original is the frame turn of the cap matrix of the opposite reading

For a forward whole of the ordinary grid with its two actual caps and the two readings built from
them, the padded normalized whole has at the stride position `M * p` the window
`ψ (I R')`, where `I R'` is the normalized cap inverse of the opposite reading and `ψ` is the
cap-product turn of the two reading gauges.  The two gauges are read from the first `w + 1`
coefficients of the two padded wholes.

Sorry-free.
-/

-- TODO-COPIED: the construction of the padded negative inverse in `padded_normalized_castSucc`
-- (`OneTailPaddedBridge.lean`), restated as a coefficient comparison.

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section Last

variable {n r : ℕ}

theorem whole_creation_congr (P₁ P₂ : Σ k, Profile k) (e : P₁ = P₂)
    (h₁ : P₁.2.xi 0 = ((n + 1 : ℕ) : ℤ)) (h₂ : P₂.2.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    wholeCreationCoefficients P₁.2 h₁ = wholeCreationCoefficients P₂.2 h₂ := by
  subst e
  rfl

/-- **The creation coefficients of the padded whole are those of the whole**, below the new
seat. -/
theorem padded_whole_coeff (P : Profile r) (hP : P.xi 0 = ((n + 1 : ℕ) : ℤ)) (k : ℕ) (hk : k ≤ n) :
    (paddedWholeCoframeCap P hP).coefficients k = wholeCreationCoefficients P hP k := by
  classical
  let rows := wholeProperRows P hP
  let cols := wholeProperCols P hP
  let Bm := wholeProperInverse P
  have hrne : ∀ x : Fin r, (rows.trans Fin.castSuccEmb) x ≠ 0 := fun x h =>
    whole_proper_rows_ne_zero P hP x (Fin.ext (by simpa using congrArg Fin.val h))
  have hcne : ∀ x : Fin r, (cols.trans Fin.castSuccEmb) x ≠ 0 := fun x h =>
    whole_proper_cols_ne_zero P hP x (Fin.ext (by simpa using congrArg Fin.val h))
  have hraw : (physicalRawMatrix (n + 1 + 1)).submatrix (rows.trans Fin.castSuccEmb)
      (cols.trans Fin.castSuccEmb) =
      (physicalRawMatrix (n + 1)).submatrix rows cols := by
    ext i j
    simp only [Matrix.submatrix_apply]
    rw [physical_raw_matrix_apply, physical_raw_matrix_apply]
    rfl
  obtain ⟨hAB, hBA⟩ := whole_proper_inverse_laws P hP
  have hpAB : (physicalRawMatrix (n + 1 + 1)).submatrix (rows.trans Fin.castSuccEmb)
      (cols.trans Fin.castSuccEmb) * Bm = 1 := by rw [hraw]; exact hAB
  have hpBA : Bm * (physicalRawMatrix (n + 1 + 1)).submatrix (rows.trans Fin.castSuccEmb)
      (cols.trans Fin.castSuccEmb) = 1 := by rw [hraw]; exact hBA
  have hAn : (paddedWholeCoframeCap P hP).negativeInverse =
      embeddedNegativeInverse (rows.trans Fin.castSuccEmb) (cols.trans Fin.castSuccEmb) Bm :=
    (physical_coframe_cap_of_embeddings_preserves (rows.trans Fin.castSuccEmb)
      (cols.trans Fin.castSuccEmb) Bm (fun ⟨i, hi⟩ => hrne i hi) (fun ⟨i, hi⟩ => hcne i hi)
      hpAB hpBA).2.2
  have h1 : k < n + 1 + 1 := by omega
  have h2 : k < n + 1 := by omega
  unfold PhysicalCoframeCap.coefficients wholeCreationCoefficients
  rw [hAn]
  simp only [columnCoefficients, h1, h2, ↓reduceDIte]
  exact padded_creation_restrict rows cols Bm ⟨k, h2⟩

end Last

section Reading

variable {w : ℕ}

/-- The coefficients of the gauge of a mapped reading are the images of the coefficients of the
marked cap. -/
theorem mapped_gauge_coeff {F : Diagram} (c : HasPhysicalSquareCutBefore F (w + 1))
    {α : markedCapLowerField w}
    (Ra : OrdinaryBalancedReading (rawBeforePole w) (ordinaryBalancedRaw w α))
    (hgauge : Ra.gauge = ordinaryMarkedCapUnit F w c) (i : ℕ) :
    PowerSeries.coeff i
        ((Ra.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
          (one_tail_raw_before_pole_map w)).gauge : PowerSeries CohField) =
      positiveRawEmbedding ((directedMarkedCap F w).coeff i) := by
  change PowerSeries.coeff i (PowerSeries.map positiveRawEmbedding
    (Ra.gauge : PowerSeries PhysicalCoframeField)) = _
  rw [PowerSeries.coeff_map, hgauge]
  change positiveRawEmbedding (PowerSeries.coeff i
    ((directedMarkedCap F w : Polynomial PhysicalCoframeField) :
      PowerSeries PhysicalCoframeField)) = _
  rw [Polynomial.coeff_coe]

/-- **The last stride window of the padded whole.**  For the forward whole `F` of the ordinary grid,
with the readings of its two actual caps, the window at stride position `M` of the padded
normalized whole is the frame turn of the normalized cap inverse of the opposite reading. -/
theorem live_site_last_window {F : Diagram} (hF : IsConnectedSkew F) {N M p : ℕ}
    (hNF : span F = N + 1) (hTop : (cellProfile F).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hN : N + 1 = M * p + w) (hp : w < p) (hM : 2 ≤ M)
    (grid : OrdinaryRibbonGridCuts F M p w) (grid' : OrdinaryRibbonGridCuts (rotate F) M p w)
    (A' : OneTailActualCap (rotate F) w)
    (c : HasPhysicalSquareCutBefore F (w + 1)) (c' : HasPhysicalSquareCutBefore (rotate F) (w + 1))
    (α : markedCapLowerField w)
    (Ra Rb : OrdinaryBalancedReading (rawBeforePole w) (ordinaryBalancedRaw w α))
    (hcapb : Rb.cap = A'.physicalBoard) (hgaugea : Ra.gauge = ordinaryMarkedCapUnit F w c)
    (hgaugeb : Rb.gauge = ordinaryMarkedCapUnit (rotate F) w c') :
    let R := Ra.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
      (one_tail_raw_before_pole_map w)
    let R' := Rb.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
      (one_tail_raw_before_pole_map w)
    padPath (paddedWholeCoframeCap (cellProfile F).2 hTop).normalized p (w + 1) M =
      ordinaryCapFrameTurn R.gauge R'.gauge (R'.normalized R'.cap.physicalInverse) := by
  intro R R'
  have hmp : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
  have hw : w < N + 1 := by omega
  have hA : M * p + (w + 1) ≤ N + 1 + 1 := by omega
  have hB : 0 + (w + 1) ≤ N + 1 + 1 := by omega
  have hB0 : 0 + (w + 1) ≤ N + 1 := by omega
  set G := (cellProfile F).2 with hG
  have hGr : G.rotate.xi 0 = ((N + 1 : ℕ) : ℤ) := (profile_rotate_top G).trans hTop
  obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ := padded_actual_grid_window_cuts hF hN (j := M) le_rfl hTop
    grid grid'
  obtain ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩ := padded_actual_grid_window_cuts hF hN (j := 0)
    (Nat.zero_le _) hTop grid grid'
  have hbr : ordinarySeatCut (paddedWholeCoframeCap G.rotate hGr).negativeInverse
      (0 + (w + 1)) := by
    have := padded_negativeInverse_cut G.rotate hGr (0 * p + (w + 1)) b₂'
    simpa only [Nat.zero_mul, Nat.zero_add] using this
  let g := gridCoframeUnit (paddedWholeCoframeCap G hTop)
  let g' := gridCoframeUnit (paddedWholeCoframeCap G.rotate hGr)
  have key := terminal_turn_bridge G hTop hN g g' (fun i _ => (grid_unit_coeff _ i).symm)
    (fun i _ => (grid_unit_coeff _ i).symm) hA hB hB0
    (padded_negativeInverse_cut G hTop _ a₁) hbr
  -- the window of the half-turn at zero is the cap matrix of the opposite reading
  have hfirst := live_site_first_window_reading_turned hF hNF hTop hN hp hM grid' A' c' α Rb hcapb
    hgaugeb
  have hQ0 : padPath (paddedWholeCoframeCap G.rotate hGr).normalized p (w + 1) 0 =
      (paddedWholeCoframeCap G.rotate hGr).normalized.submatrix (strideWindow hB)
        (strideWindow hB) := by
    rw [padPath_of_le _ p (w + 1) 0 (by omega)]
    exact window_cast _ (Nat.zero_mul p) _ _
  have hrot : (wholePhysicalCoframeCap G.rotate hGr).normalized.submatrix (strideWindow hB0)
      (strideWindow hB0) = R'.normalized R'.cap.physicalInverse :=
    (padded_window_eq_unpadded G.rotate hGr hB hB0).symm.trans (hQ0.symm.trans hfirst)
  have hpsi := key.trans hrot
  -- the two gauges
  have hDg : (oneTailOriginalRead F hF hNF false).diagram = F := rfl
  have hDr : (oneTailOriginalRead F hF hNF true).diagram = rotate F := rfl
  have hcg : ∀ i ≤ w, PowerSeries.coeff i (g : PowerSeries CohField) =
      PowerSeries.coeff i (R.gauge : PowerSeries CohField) := by
    intro i hi
    rw [grid_unit_coeff, padded_whole_coeff G hTop i (by omega), mapped_gauge_coeff c Ra hgaugea]
    exact ordinary_no_tail_gauge_coeff_cut (oneTailOriginalRead F hF hNF false) hw c i hi
  have hcg' : ∀ i ≤ w, PowerSeries.coeff i (g' : PowerSeries CohField) =
      PowerSeries.coeff i (R'.gauge : PowerSeries CohField) := by
    intro i hi
    rw [grid_unit_coeff, padded_whole_coeff G.rotate hGr i (by omega),
      mapped_gauge_coeff c' Rb hgaugeb]
    have h := ordinary_no_tail_gauge_coeff_cut (oneTailOriginalRead F hF hNF true) hw c' i hi
    exact (congrFun (whole_creation_congr (n := N) (cellProfile (rotate F)) ⟨_, G.rotate⟩
      (cellProfile_rotate hF) _ hGr) i).symm.trans h
  have hψ : ordinaryCapFrameTurn (w := w) R.gauge R'.gauge =
      ordinaryCapFrameTurn (w := w) g' g := by
    rw [frame_turn_comm R.gauge R'.gauge]
    exact frame_turn_congr (fun i hi => (hcg' i hi).symm) (fun i hi => (hcg i hi).symm)
  rw [hψ, ← hpsi, frame_turn_frame_turn, padPath_of_le _ p (w + 1) M hA]

end Reading

end SkewRestorationBash
