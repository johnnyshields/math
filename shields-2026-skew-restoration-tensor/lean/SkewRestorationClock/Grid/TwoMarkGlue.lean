/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/TwoMarkGlue.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.TwoMarkInd
import SkewRestorationClock.Grid.CellSandwichChart
import SkewRestorationClock.Compensation.TwoMarkPairInd
import SkewRestorationClock.Compensation.TwoMarkPairResidue
import SkewRestorationClock.Cell.TotalsClosed

/-!
# Unconditional two-mark glue: `prop:admission` + `TwoMarkInd` + `TwoMarkPairInd`

Wires together the three green chains:
* `Cell.propAdmission_unconditional` (`Cell/TotalsClosed.lean`): `Grid.PropAdmission`;
* `Grid.TwoMarkInd` (`Grid/TwoMarkInd.lean`): `lem_free_action_twoMark_ind_large` and
  `turnedGreatestNativeK_of_devLarge`;
* `Compensation.TwoMarkPairInd` and `Compensation.TwoMarkPairResidue`: unconditional
  `nativePairResidueIndLargeK_fst`, `freeHeadDevFreeLargeK_of_inputs`,
  `nativePairResidueIndK_of_coveredTurnedK`, and `freeHeadDevFreeK_of_inputs`.

Exports:
* `exists_mark_of_induction`: every nonribbon chart source and connected Schur mate at area `n`
  with `∀ m < n, ThmPitchAt m` admits a legal mark `ωK` of pitch `p` and width `χ.ω.width` with
  `WindowsAgree p ωK.E H` (using `ih` when a noncell large component exists and
  `Cell.propAdmission_unconditional` when all large components are cells);
* `grid_nativePairResidueIndLargeK`: unconditional `Grid.NativePairResidueIndLargeK`;
* `turnedGreatestNativeK_of_zeroCornerLarge`, `coveredTurnedDevIndK_of_zeroCornerLarge`,
  `nativePairResidueIndK_of_zeroCornerLarge`: reduce `TurnedGreatestNativeK`,
  `CoveredTurnedDevIndK`, and `Compensation.NativePairResidueIndK` to
  `Compensation.FreeZeroCornerDevIndLargeK` alone;
* `freeHeadDevFreeK_of_zeroCorner`: reduces `Compensation.FreeHeadDevFreeK` to
  `Compensation.FreeZeroCornerDevIndK`;
* `lem_free_action_twoMark_of_zeroCornerLarge`: `lem:free-action` first sentence + `FreeNative` at
  `a ∈ {1, t}` from `Compensation.FreeZeroCornerDevIndLargeK` alone.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Cell SkewRestorationClock.Compensation SkewRestorationClock.Domino
  SkewRestorationClock.Probes PowerSeries Matrix

set_option maxHeartbeats 800000

/-- **Existence of the mate's legal mark `ωK` from the induction hypothesis and
`Cell.propAdmission_unconditional`.** -/
theorem exists_mark_of_induction :
    ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H → cellSchur H = cellSchur F →
      ∃ ωK : MarkedInner, ωK.IsLegal ∧ ωK.period = p ∧ ωK.width = χ.ω.width ∧
        span ωK.E = p + χ.ω.width ∧ WindowsAgree p ωK.E H := by
  classical
  intro n ih F χ p hχ hF hn hD H hH hS
  obtain ⟨m, P₁, u, hu⟩ := exists_profile_succ_of_chart hχ hF hD
  obtain ⟨r', PH, v, hHv⟩ := hH.exists_profile
  have hFc : IsConnectedSkew F := by
    obtain ⟨t, ht⟩ := hF
    rw [ht]; exact isConnectedSkew_translate t (parentConnected hχ.1)
  have hrows : m + 1 = r' := by
    have h1 : numRows F = m + 1 + 1 := by rw [hu]; exact numRows_translate_cells P₁ u
    have h2 : numRows H = r' + 1 := by rw [hHv]; exact numRows_translate_cells PH v
    have := numRows_eq_of_cellSchur_eq hH hFc hS
    omega
  subst hrows
  have hS' : P₁.schur = PH.schur := by
    have h1 : cellSchur H = PH.schur := by rw [hHv, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur F = P₁.schur := by rw [hu, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2]; exact hS.symm
  have hch : χ.IsChartOf P₁.cells := Cell.isChartOf_cells hF P₁ u hu
  have hcard : P₁.cells.card = n := by rw [← hn, hu, card_translate]
  obtain ⟨-, ωK, hωK, hperK, hspanK, hwinPH⟩ :=
    privateCalibrationInputs_of_induction hS' hχ.1 hch hχ.2 rfl hD (hcard ▸ ih)
      (fun hcells A B h0 hl S k hk1 hk2 => by
        rcases Nat.eq_zero_or_pos χ.ω.width with h0w | hpos
        · refine admitsLegalMark_of_width_zero h0w (connected_cellOf S hk1 hk2) ?_
          have e : span (S.cellOf k) = B - A := by
            obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
            rw [S.span_cellOf (i + 1) hk2, if_neg (by omega)]
          rw [e]; exact hcells A B h0 hl
        · exact Cell.propAdmission_unconditional F χ p hχ hF hD hpos m P₁ PH u hu hS'.symm
            hcells A B h0 hl S k hk1 hk2)
  have hwK : ωK.width = χ.ω.width := by
    have h : (span ωK.E : ℤ) = ωK.period + ωK.width := hωK.1.span_eq
    rw [hperK, hspanK] at h
    exact_mod_cast (by omega : (ωK.width : ℤ) = χ.ω.width)
  have hwinH : WindowsAgree p ωK.E H := by
    have h := Domino.windowsAgree_translate_right (Y := ωK.E) PH.isConnectedSkew_cells.2.1 v hwinPH
    rwa [← hHv] at h
  exact ⟨ωK, hωK, hperK, hwK, hspanK, hwinH⟩

/-- **`Grid.NativePairResidueIndLargeK` holds unconditionally** via
`Compensation.nativePairResidueIndLargeK_fst`. -/
theorem grid_nativePairResidueIndLargeK : Grid.NativePairResidueIndLargeK :=
  Compensation.nativePairResidueIndLargeK_fst

/-- Bridge from `Compensation.FreeZeroCornerDevIndLargeK` to `Grid.FreeZeroCornerDevIndLargeK`. -/
theorem grid_freeZeroCornerDevIndLargeK_of_comp (hZ : Compensation.FreeZeroCornerDevIndLargeK) :
    Grid.FreeZeroCornerDevIndLargeK :=
  hZ

/-- Bridge from `Compensation.FreeHeadDevFreeLargeK` to `Grid.FreeHeadDevFreeLargeK`. -/
theorem grid_freeHeadDevFreeLargeK_of_comp (hDev : Compensation.FreeHeadDevFreeLargeK) :
    Grid.FreeHeadDevFreeLargeK :=
  hDev

/-- **`TurnedGreatestNativeK` from `Compensation.FreeZeroCornerDevIndLargeK` alone.** -/
theorem turnedGreatestNativeK_of_zeroCornerLarge
    (hZ : Compensation.FreeZeroCornerDevIndLargeK) : TurnedGreatestNativeK :=
  turnedGreatestNativeK_of_devLarge (Compensation.freeHeadDevFreeLargeK_of_inputs hZ)

/-- **`CoveredTurnedDevIndK` from `Compensation.FreeZeroCornerDevIndLargeK` alone.** -/
theorem coveredTurnedDevIndK_of_zeroCornerLarge
    (hZ : Compensation.FreeZeroCornerDevIndLargeK) : CoveredTurnedDevIndK :=
  coveredTurnedDevIndK_of_tgnK (turnedGreatestNativeK_of_zeroCornerLarge hZ)

/-- **`Compensation.NativePairResidueIndK` from `Compensation.FreeZeroCornerDevIndLargeK`
alone.** -/
theorem nativePairResidueIndK_of_zeroCornerLarge
    (hZ : Compensation.FreeZeroCornerDevIndLargeK) : Compensation.NativePairResidueIndK :=
  Compensation.nativePairResidueIndK_of_coveredTurnedK (coveredTurnedDevIndK_of_zeroCornerLarge hZ)

/-- Restricting `Compensation.FreeZeroCornerDevIndK` to `j = 1` and large spans. -/
theorem freeZeroCornerDevIndLargeK_of_allK (hZ : Compensation.FreeZeroCornerDevIndK) :
    Compensation.FreeZeroCornerDevIndLargeK := by
  intro n ih F χ p hχ hF hn hD H hH hS ωK hωK hperK hwK hwin r PH v hHv M' hM' j hj1 hjM _
    hfree c1 c2 hz1 hz2
  exact hZ n ih F χ p hχ hF hn hD H hH hS ωK hωK hperK hwK hwin PH v hHv hM' j hj1 hjM hfree
    c1 c2 hz1 hz2

/-- **`Compensation.FreeHeadDevFreeK` from `Compensation.FreeZeroCornerDevIndK` alone.** -/
theorem freeHeadDevFreeK_of_zeroCorner (hZ : Compensation.FreeZeroCornerDevIndK) :
    Compensation.FreeHeadDevFreeK :=
  Compensation.freeHeadDevFreeK_of_inputs
    (coveredTurnedDevIndK_of_zeroCornerLarge (freeZeroCornerDevIndLargeK_of_allK hZ)) hZ

/-- **Two-mark `lem:free-action` at `a ∈ {1, t}` from `Compensation.FreeZeroCornerDevIndLargeK`
alone**, supplying the mate's legal mark `ωK` via `exists_mark_of_induction`. -/
theorem lem_free_action_twoMark_of_zeroCornerLarge
    (hZ : Compensation.FreeZeroCornerDevIndLargeK) :
    ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H → cellSchur H = cellSchur F →
      ∃ ωK : MarkedInner, ωK.IsLegal ∧ ωK.period = p ∧ ωK.width = χ.ω.width ∧
        WindowsAgree p ωK.E H ∧
      ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
      (∃ a₀ l, LargeComp PH p χ.ω.width a₀ l) →
      ∀ a : ℕ, (a = 1 ∨ ∃ a₀, LargeComp PH p χ.ω.width a₀ a) →
        (∀ a₀ l, LargeMateComp H p χ.ω.width a₀ l → ¬ (a₀ ≤ a ∧ a ≤ a₀ + l)) →
        FreeHeadAction PH p (span χ.D) a χ.ω.width ∧
          FreeNative PH ωK p (span χ.D) a := by
  intro n ih F χ p hχ hF hn hD H hH hS
  obtain ⟨ωK, hωK, hperK, hwK, -, hwin⟩ :=
    exists_mark_of_induction n ih F χ p hχ hF hn hD H hH hS
  refine ⟨ωK, hωK, hperK, hwK, hwin, ?_⟩
  intro r PH v hHv hlarge a ha hfreeM
  exact lem_free_action_twoMark_ind_large (Compensation.freeHeadDevFreeLargeK_of_inputs hZ)
    n ih F χ p hχ hF hn hD H hH hS ωK hωK hperK hwK hwin PH v hHv hlarge a ha hfreeM

end SkewRestorationClock.Grid
