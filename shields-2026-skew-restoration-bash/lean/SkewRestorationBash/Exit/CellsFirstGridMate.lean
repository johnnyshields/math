/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsFirstGridFacts
import SkewRestorationBash.Exit.CellsFrameData
import SkewRestorationBash.Exit.CellsEnterFull

/-!
# The first-grid defect of the mate

At a grid free in the four reads, the source and the mate both agree with the native zero model on
every tangent (`tangent_free_read` for the source, `bounding_tangent_H` for the mate).  A matrix
vanishing on every `t_d`, `d < w`, is its last column times the defect row (`matrix_zero_of_td`), so the
mate-minus-source window at the first grid is a column times `ρ = gapRow w T`: `FirstGridDefect`.
The mate's tangent identity uses the first-grid statements of the frame itself (`NoBadZeroAt1`,
`NoBadOneAt1`), the same hypotheses from which `cells_frame_data` builds the frame.

These two statements say that the grid `1` is not bad (the windows agree, or the mate's flags are
native), so `FirstGridDefect` follows here only where the grid `1` carries no bad run.  It is the
consistency of the two formulations, not a supplier for a bad run that starts at the grid `1`: that
case needs the rank-one form of the first free heads without assuming native flags for the mate.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner
open SkewCoframeRigidity.Coframe (CohField)

/-- A matrix vanishing on every tangent `t_d`, `d < w`, is its last column times the defect row. -/
theorem eq_vecMulVec_of_td {w : ℕ} (M : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (T : PowerSeries CohField) (hT : PowerSeries.coeff 0 T = 1)
    (hker : ∀ d' (hd' : d' < w + 1), d' < w → M *ᵥ tdVec w d' hd' (gapRow w T) = 0) :
    M = Matrix.vecMulVec (fun i => M i (Fin.last w)) (gapRow w T) := by
  have h := matrix_zero_of_td (M - Matrix.vecMulVec (fun i => M i (Fin.last w)) (gapRow w T))
    (gapRow w T)
    (fun d' hd' hlt => by
      rw [Matrix.sub_mulVec, hker d' hd' hlt, vecMulVec_gapRow_mulVec_td T hT _ hd', sub_zero])
    (by
      ext i
      simp [Matrix.vecMulVec_apply, gapRow_last T hT])
  exact sub_eq_zero.mp h

/-- **The first-grid defect of the mate, for the first frame of a setting.**  The four reads free at
the grid `1`; then the mate-minus-source window there is a column times the defect row.  The inputs
are the frame data and the first-grid statements `NoBadZeroAt1`, `NoBadOneAt1` of the frame. -/
theorem first_grid_defect_of_first_grid_noBad {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C)
    (hC₂ : 2 ≤ C.card) (hdis : HasDiscreteInterior C)
    (hne : (SkewRibbonPeriod.interior C).Nonempty) (hH : IsConnectedSkew H)
    (hwhole : cellSchur (η.compose C) = cellSchur H) (D : CellsFrameData η s t C H)
    (hT0 : PowerSeries.coeff 0 (centralNativeCellProduct η) = 1) (h1C : 1 < span C)
    (hZero : NoBadZeroAt1 η C H) (hOne : NoBadOneAt1 η s t C H) :
    FirstGridDefect (η.compose C) H η.period.toNat η.width (centralNativeCellProduct η) := by
  intro n hFT hHT hfour
  obtain ⟨hfH, hfHr, hfF, hfFr⟩ := hfour
  have hF : IsConnectedSkew (η.compose C) := hη.1.isConnectedSkew_compose hC
  by_cases hk : 1 * η.period.toNat + 0 + (η.width + 1) ≤ n + 1
  swap
  · refine ⟨0, ?_⟩
    have hk' : ¬ η.period.toNat + (η.width + 1) ≤ n + 1 := by simpa using hk
    ext i j
    simp [headWin, cellsWin, hk']
  have hFrT := rotate_top hF hFT
  have hHrT := rotate_top hH hHT
  have e := pred_mul_add_self (p := η.period.toNat) (le_refl 1)
  have hnH : ¬ PlacedPositiveComponent (chartBeta H) (1 * η.period.toNat)
      (1 * η.period.toNat + (η.period.toNat + η.width)) := by
    have h := hfH.1.2
    rw [e] at h
    exact h
  have hnHr : ¬ PlacedPositiveComponent (chartBeta (rotate H)) (1 * η.period.toNat)
      (1 * η.period.toNat + (η.period.toNat + η.width)) := by
    have h := hfHr.1.2
    rw [e] at h
    exact h
  have tH := bounding_tangent_H hη hph hq hC hC₂ hdis hne hH hwhole D hT0 (n := n) (t' := 1)
    le_rfl h1C hk hFT hFrT hHT hHrT hnH hnHr
    (fun a b c d' x => hZero hFT hHT h1C a b c d' x)
    (fun a b c d' x => hOne hFT hHT h1C a b c d' x)
  have tF : ∀ d' (hd' : d' < η.width + 1), d' < η.width →
      headWin hFT η.period.toNat η.width 1 *ᵥ
        tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η)) =
      D.N.zeroModel *ᵥ tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η)) :=
    tangent_free_read (by have := hη.1.period_pos; omega) hF hFT le_rfl hk D.N _ hT0 D.cN
      D.laws.left_gap (D.readF.gauge hFT).1 hfF
      (source_free_flags_at hη hph hq hC rfl hF le_rfl h1C hfF rfl D.N D.tableZ D.tableO)
  have hM := eq_vecMulVec_of_td
    (headWin hHT η.period.toNat η.width 1 - headWin hFT η.period.toNat η.width 1)
    (centralNativeCellProduct η) hT0 (fun d' hd' hlt => by
      rw [Matrix.sub_mulVec, tH d' hd' hlt, tF d' hd' hlt, sub_self])
  exact ⟨_, hM⟩

end SkewRestorationBash
