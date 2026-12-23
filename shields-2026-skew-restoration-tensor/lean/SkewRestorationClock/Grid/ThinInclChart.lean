/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/ThinInclChart.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.ThinInclInstances
import SkewRestorationClock.Windows.BordersWinThinMate

/-!
# `NonribbonThinIncl` at a chart from `NonribbonThinLower` at that chart

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:include`, `lem:enter`, `lem:lower-entry`).

`ThinLowerAt F χ p` is `NonribbonThinLower` for the one chart `χ` of `F` and all connected Schur
mates.  `nonribbonThinIncl_chart` is the proof of `nonribbonThinIncl_of_lower` for one chart: the
cuts of the twelve boards, the source inclusions and `incl_of_enter_lower` give
`NonribbonThinInclAt χ p PH M'` for every mate `H = translate v PH.cells`.  At the chart
`(rowFive, thinOuter)`, `thinParent_nonribbonThinLower_chart` gives `ThinLowerAt`, so
`thinParent_thinIncl_all_mates` is `NonribbonThinIncl` at that chart for every connected Schur mate.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words PowerSeries
  SkewRestorationClock SkewRestorationClock.Grid

/-- `NonribbonThinLower` at one chart, for all connected Schur mates and all thin heads. -/
def ThinLowerAt (F : Diagram) (χ : Chart) (p : ℕ) : Prop :=
  ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {M' : ℕ}, span χ.D = M' + 1 →
    ∀ j, 1 ≤ j → j < M' + 1 → ThinAt χ.D j →
      EnterDeviationLower (m := Prof.span PH) (w := χ.ω.width) (s := j * p)
          (Prof.properPaddedInverse PH) ∧
        EnterDeviationLower (m := Prof.span PH) (w := χ.ω.width) (s := (M' + 1 - j) * p)
          (antiT (Prof.properPaddedInverse PH))

/-- **`NonribbonThinIncl` at one chart from `NonribbonThinLower` at that chart.** -/
theorem nonribbonThinIncl_chart {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) (h : ThinLowerAt F χ p) (H : Diagram) (hH : IsConnectedSkew H)
    (hS : cellSchur H = cellSchur F) {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ)
    (hHeq : H = translate v PH.cells) {M' : ℕ} (hM' : span χ.D = M' + 1) :
    NonribbonThinInclAt χ p PH M' := by
  intro hw0 j hj1 hjM hth
  obtain ⟨hspanF, -, hM, hp, hw⟩ := hχ.span_data hF
  have hFc : IsConnectedSkew F := by
    obtain ⟨t, ht⟩ := hF
    rw [ht]; exact isConnectedSkew_translate t (parentConnected hχ.1)
  obtain ⟨m, PF, u, hFeq⟩ := hFc.exists_profile
  have hrows : numRows F = m + 1 := by rw [hFeq]; exact numRows_translate_cells PF u
  have hrowsH : numRows H = r + 1 + 1 := by rw [hHeq]; exact numRows_translate_cells PH v
  have hrowsEq : numRows H = numRows F := numRows_eq_of_cellSchur_eq hH hFc hS
  obtain rfl : m = r + 1 := by omega
  have hspanP : Prof.span PF = (M' + 1) * p + χ.ω.width := by
    rw [← hM', ← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have hSch : PF.schur = PH.schur := by
    have h1 : cellSchur F = PF.schur := by rw [hFeq, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur H = PH.schur := by rw [hHeq, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2, hS]
  have hsp : SkewGluing.span PF.cells = SkewGluing.span PH.cells :=
    span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hSch)
  have hm : Prof.span PF = Prof.span PH := by
    have h1 := Prof.span_cells (P := PF)
    have h2 := Prof.span_cells (P := PH)
    unfold Prof.span
    omega
  -- heights of the source word
  obtain ⟨-, -, -, -, hfacts⟩ := chart_facts hFc hχ.1 hF hχ.2 rfl hp hM hw hspanF
  have hhF : ∀ k, k ≤ Prof.span PF → heightB PF.cells k = heightB F k := by
    intro k hk
    rw [hFeq, heightB_translate PF.isConnectedSkew_cells u (by
      unfold Prof.span at hk; rw [Prof.span_cells]; exact hk)]
  have hD1 : IsConnectedSkew χ.D := hχ.1.1
  have hDfirst : heightB χ.D 0 = 1 := by
    simp [heightB, wordHeight, wordY_zero, wordX_zero]
  have hDlast : heightB χ.D M' = 1 := by
    have := heightB_pred hD1
    rwa [hM', Nat.add_sub_cancel] at this
  have hw1 : ∀ k, k < M' + 1 → heightB F (k * p + χ.ω.width) = heightB χ.D k := fun k hk =>
    ((hfacts k (by omega)).1).symm
  have hw2 : ∀ k, k < M' + 1 → heightB F ((k + 1) * p - 1) = heightB χ.D k := fun k hk =>
    ((hfacts k (by omega)).2.1.symm.trans ((hfacts k (by omega)).1.symm))
  obtain ⟨hth1, hth2, hth3, hth4⟩ := hth
  rw [hM'] at hth3 hth4
  have hMj : 1 ≤ M' + 1 - j := by omega
  -- the board data
  have hpos : 0 < SkewGluing.span PF.cells := by
    have := PF.isConnectedSkew_cells
    have h := span_eq_of_isConnectedSkew this
    have h2 := minContent_le (maxContent_mem this.2.1)
    omega
  set L : ℕ+ := ⟨SkewGluing.span PF.cells, hpos⟩ with hLdef
  obtain ⟨CF, IF, hFpad, h0F, hlF, hχF⟩ := board_of_profile PF L rfl (Prof.span PH) hm
  obtain ⟨CH, IH, hHpad, h0H, hlH, hχH⟩ := board_of_profile PH L hsp (Prof.span PH) rfl
  have hχ' : coeff (Prof.span PH) (valueV (Prof.span PH) (hm ▸ Prof.properPaddedInverse PF)
      jtSeries) = coeff (Prof.span PH) (valueV (Prof.span PH) (Prof.properPaddedInverse PH)
        jtSeries) := by
    rw [hχF, hχH, hSch]
  -- cuts of the transported source board
  have hcut : ∀ d, 1 ≤ d → d ≤ Prof.span PF → heightB F (d - 1) = 1 →
      IsCut (hm ▸ Prof.properPaddedInverse PF) d := fun d hd1 hd2 hh =>
    (isCut_cast hm _).mpr (isCut_properPadded PF hd1 hd2 (by rw [hhF _ (by omega)]; exact hh))
  have hjp : j * p + (M' + 1 - j) * p = (M' + 1) * p := by rw [← Nat.add_mul]; congr 1; omega
  have hj1p : 1 ≤ j * p := Nat.mul_pos (by omega) (by omega)
  have hMjp : 1 ≤ (M' + 1 - j) * p := Nat.mul_pos hMj (by omega)
  have a1 : IsCut (hm ▸ Prof.properPaddedInverse PF) (j * p) := by
    refine hcut _ hj1p (by omega) ?_
    have := hw2 (j - 1) (by omega)
    rw [Nat.sub_add_cancel hj1] at this
    rw [this]; exact hth1
  have a2 : IsCut (hm ▸ Prof.properPaddedInverse PF) (j * p + (χ.ω.width + 1)) := by
    refine hcut _ (by omega) (by have := Nat.mul_le_mul_right p hjM.le; nlinarith) ?_
    rw [show j * p + (χ.ω.width + 1) - 1 = j * p + χ.ω.width by omega, hw1 j hjM]; exact hth2
  have a3 : IsCut (hm ▸ Prof.properPaddedInverse PF) ((M' + 1 - j) * p) := by
    refine hcut _ hMjp (by omega) ?_
    have := hw2 (M' + 1 - j - 1) (by omega)
    rw [Nat.sub_add_cancel hMj] at this
    rw [this]; exact hth4
  have a4 : IsCut (hm ▸ Prof.properPaddedInverse PF) ((M' + 1 - j) * p + (χ.ω.width + 1)) := by
    refine hcut _ (by omega) (by omega) ?_
    rw [show (M' + 1 - j) * p + (χ.ω.width + 1) - 1 = (M' + 1 - j) * p + χ.ω.width by omega,
      hw1 _ (by omega)]; exact hth3
  have a0 : IsCut (hm ▸ Prof.properPaddedInverse PF) (χ.ω.width + 1) := by
    refine hcut _ (by omega) (by omega) ?_
    rw [show χ.ω.width + 1 - 1 = 0 * p + χ.ω.width by omega, hw1 0 (by omega)]; exact hDfirst
  have a5 : IsCut (hm ▸ Prof.properPaddedInverse PF) (j * p + (M' + 1 - j) * p) := by
    rw [hjp]
    refine hcut _ (by nlinarith) (by omega) ?_
    have := hw2 M' (by omega)
    rw [this]; exact hDlast
  -- the source inclusions
  have hsrc := chart_source_incl hχ hF PF u hFeq
  have hI : ∀ s, (∃ j', 1 ≤ j' ∧ j' < span χ.D ∧ s = j' * p) →
      ∀ hws : s + (χ.ω.width + 1) ≤ Prof.span PH + 1, InclAt CF IF s χ.ω.width hws := by
    intro s hs hws
    exact inclAt_transport hm (Prof.properPaddedInverse PF) s χ.ω.width (by omega) hws
      (fun C I hC => hsrc C I hC s hs (by omega)) CF IF hFpad
  have hss : j * p + (M' + 1 - j) * p + (χ.ω.width + 1) = Prof.span PH + 1 := by omega
  obtain ⟨hl1, hl2⟩ := h H hH hS PH v hHeq hM' j hj1 hjM ⟨hth1, hth2, by rwa [hM'],
    by rwa [hM']⟩
  have key := incl_both_of_enter_lower (s := j * p) (s' := (M' + 1 - j) * p) hFpad hHpad h0F h0H
    hlF hlH hχ' hss hj1p hMjp a1 a2 a3 a4 a0 a5
    (hI _ ⟨j, hj1, by omega, rfl⟩ (by omega))
    (hI _ ⟨M' + 1 - j, hMj, by omega, rfl⟩ (by omega)) hl1 hl2
  obtain ⟨hCe, hIe⟩ := padded_sel_unique hHpad (Prof.isPaddedInverse_properPaddedInverse PH)
  rw [hCe, hIe] at key
  exact ⟨fun _ => key.1, fun _ => key.2⟩

/-- **`NonribbonThinIncl` at `(rowFive, thinOuter)` for every connected Schur mate.** -/
theorem thinParent_thinIncl_all_mates (H : Diagram) (hH : IsConnectedSkew H)
    (hS : cellSchur H = cellSchur (Chart.mk thinOuter rowFive).parent) {r : ℕ}
    (PH : Profile (r + 1)) (v : ℤ × ℤ) (hHeq : H = translate v PH.cells) :
    NonribbonThinInclAt (Chart.mk thinOuter rowFive) 4 PH 4 :=
  nonribbonThinIncl_chart (F := (Chart.mk thinOuter rowFive).parent)
    (χ := Chart.mk thinOuter rowFive) (p := 4)
    ⟨⟨thinOuter_connected, by decide +kernel, by decide +kernel, rowFive_legal⟩, rowFive_period⟩
    ⟨0, SkewGluing.translate_zero.symm⟩ Windows.thinParent_nonribbonThinLower_chart H hH hS PH v
    hHeq thinOuter_span

end SkewRestorationClock.Ribbon
