/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopStartFinal.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.FreeStopStartData
import SkewRestorationClock.Cell.FreeStopChartHeightsStart

/-!
# `lem:free-stop` at a chart source, for a stop at a start: the remaining inputs

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:free-stop`).

`lem_free_stop_chart_start_calibrated`: `lem_free_stop_chart_start` with `hrowF/G/H/K`, `hsrcK` and
`hmK` replaced by the grid ratio of the units of the mate and the source in each read (`hU`, `hUT`).
`lem_free_stop_chart_heights_start_calibrated`: the same with the free heads given by the heights of
the outer.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip PowerSeries Matrix

/-- **`lem:free-stop` at a chart source, for a stop at which only the positive rows are used, with
the no-later-input rows of the four boards produced.**  The heads `1, …, k - 1` are free; the rows of
the source at the window `k p` are `chart_source_noLaterRows`; those of the mate follow from the units
of the mate boards agreeing with those of the source boards below `k p + w + 1` up to a series in
`z^p` in each read (`hU`, `hUT`: the gridded ratio of `lem:calibration`).  `hsrcK` and `hmK` are
produced by `hsrc_hm_at_window` from the rows of the source (`chart_source_rows_initial`) and the common
sum.  The inputs at the stop are `hU`, `hUT` and `hstop`. -/
theorem lem_free_stop_chart_start_calibrated {r p w M k d c b : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M)
    (hspan : Prof.span P₂ = Prof.span P₁) {cov : ℕ → Prop}
    (hfc : FreeHeadCuts (castBoard P₂ hspan) p w M cov)
    (hcd : c + d = w) (hc : 1 ≤ c) (hk2 : 2 ≤ k) (hp1 : 1 ≤ p) (hkM : k < M)
    (hfree : ∀ i, 1 ≤ i → i < k → ¬ cov i ∧ ¬ cov (M - i)) (f0 : ¬ cov 0) (fM : ¬ cov M)
    (hsp : Prof.span P₁ = M * p + w) (hb : b + w = Prof.span P₁)
    (cb : IsCut (castBoard P₂ hspan) b)
    (hp : ∀ x, rhoRow w (boardW (Prof.span P₁) (castBoard P₂ hspan) jtSeries) ⬝ᵥ x = 0 →
      InKe w (((Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0 (w + 1) -
          Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) b b (w + 1)) -
        adj (gram w (boardW (Prof.span P₁) (castBoard P₂ hspan) jtSeries))
          (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0 (w + 1) -
            Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) b b (w + 1))) *ᵥ x))
    (hiniP : Operators.blk (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) 0 0
        (w + 1) =
      Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0 (w + 1))
    (hiniM : Operators.blk (projOp (Prof.span P₁) (antiT (Prof.properPaddedInverse P₁)) jtSeries) 0 0
        (w + 1) =
      Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) 0 0 (w + 1))
    (hrz : ∀ j, 1 ≤ j → j < k → ∀ i : Fin (w + 1), d < (i : ℕ) →
      (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (j * p) (j * p) (w + 1) -
        Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (j * p) (j * p)
          (w + 1)) 0 i = 0)
    (hrd : (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (1 * p) (1 * p)
        (w + 1) -
      Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (1 * p) (1 * p)
        (w + 1)) 0 ⟨d, by omega⟩ ≠ 0)
    (hfreeP : ∀ x, rhoRow w (boardW (Prof.span P₁) (castBoard P₂ hspan) jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (1 * p) (1 * p) (w + 1) *ᵥ
        x = Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) b b (w + 1) *ᵥ x)
    (hfreeM : ∀ x, rhoRow w (boardW (Prof.span P₁) (castBoard P₂ hspan) jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (1 * p) (1 * p)
          (w + 1) *ᵥ x =
        Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) b b (w + 1) *ᵥ x)
    (hcornerP : Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (1 * p) (1 * p)
        (w + 1) 0 (Fin.last w) =
      Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) b b (w + 1) 0
        (Fin.last w))
    (hcornerM : Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (1 * p)
        (1 * p) (w + 1) 0 (Fin.last w) =
      Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) b b (w + 1) 0
        (Fin.last w))
    {l l' : LambdaField⟦X⟧} (hl0 : coeff 0 l = 1) (hl0' : coeff 0 l' = 1)
    (hU : ∀ n, n < k * p + w + 1 →
      coeff n (unitU (Prof.span P₁) (castBoard P₂ hspan) jtSeries) =
        coeff n (unitU (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries * gridExpand p l))
    (hUT : ∀ n, n < k * p + w + 1 →
      coeff n (unitU (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) =
        coeff n (unitU (Prof.span P₁) (antiT (Prof.properPaddedInverse P₁)) jtSeries *
          gridExpand p l'))
    (hstop : devOf (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0
        (w + 1)) (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (k * p)
        (k * p) (w + 1)) = 0) :
    (devOf (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0 (w + 1))
      (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (1 * p) (1 * p)
        (w + 1)) *ᵥ mono w w) ⟨c, by omega⟩ = 0 := by
  subst hwid hM
  have hD : ∀ j, 1 ≤ j → j < k → ∃ D : EnterBoardData (Prof.span P₁) χ.ω.width (j * p),
      D.LF = Prof.properPaddedInverse P₁ ∧ D.LH = castBoard P₂ hspan := fun j h1 h2 =>
    enterBoardData_of_chart_at (F := P₁.cells) ⟨hχ, hper⟩ hch P₁ P₂ 0
      (SkewGluing.translate_zero).symm hS hspan hfc h1 (by omega) f0 (hfree j h1 h2).1
      (hfree j h1 h2).2 fM
  choose Dj hDF hDH using hD
  have hDF1 := hDF 1 le_rfl hk2
  have hDH1 := hDH 1 le_rfl hk2
  obtain ⟨-, -, -, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  obtain ⟨rF, rG⟩ := chart_source_noLaterRows ⟨hχ, hper⟩ hch P₁ 0 (SkewGluing.translate_zero).symm
    (j := k) hkM
  have hwin : k * p + χ.ω.width ≤ Prof.span P₁ := by
    have := Nat.mul_le_mul_right p (show k ≤ span χ.D from by omega)
    omega
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT (Dj 1 le_rfl hk2).hF (Dj 1 le_rfl hk2).h0F
    (Dj 1 le_rfl hk2).hlastF
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT (Dj 1 le_rfl hk2).hH (Dj 1 le_rfl hk2).h0H
    (Dj 1 le_rfl hk2).hlastH
  obtain ⟨sP, sM⟩ := chart_source_rows_initial ⟨hχ, hper⟩ hch P₁ 0
    (SkewGluing.translate_zero).symm (j := k) (by omega) hkM
  have hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span P₁ + 1 := by omega
  have hz := fun j => proj_blk_first_row_zero (Dj 1 le_rfl hk2).hH (Dj 1 le_rfl hk2).h0H hw0
    (Dj 1 le_rfl hk2).cH0 j
  have hzT := fun j => proj_blk_first_row_zero hH' h0H' hw0 (Dj 1 le_rfl hk2).cK0 j
  rw [← hDF1] at sP sM
  obtain ⟨hsrcK, hmK⟩ := hsrc_hm_at_window (Dj 1 le_rfl hk2).hF (Dj 1 le_rfl hk2).hH
    (Dj 1 le_rfl hk2).h0F (Dj 1 le_rfl hk2).h0H (Dj 1 le_rfl hk2).hlastF (Dj 1 le_rfl hk2).hlastH
    (Dj 1 le_rfl hk2).hχ hz hzT (by rw [← hDF1, ← hDH1] at hiniP; exact hiniP)
    (by rw [← hDF1, ← hDH1] at hiniM; exact hiniM) sP sM
  rw [← hDF1] at rF rG hU hUT
  rw [← hDH1] at hU hUT
  have hrowH := noLaterRows_of_unit_agree (Dj 1 le_rfl hk2).hH (Dj 1 le_rfl hk2).hF
    (Dj 1 le_rfl hk2).h0H (Dj 1 le_rfl hk2).h0F (Dj 1 le_rfl hk2).hlastH (Dj 1 le_rfl hk2).hlastF
    hl0 (by omega) hwp (by omega) (a := k) (N := k * p + χ.ω.width + 1) (by omega) hwin hU rF
  have hrowK := noLaterRows_of_unit_agree hH' hF' h0H' h0F' hlH' hlF' hl0' (by omega) hwp
    (by omega) (a := k) (N := k * p + χ.ω.width + 1) (by omega) hwin hUT rG
  rw [← hDH1] at cb hp hiniM hrz hrd hfreeP hfreeM hcornerP hcornerM hstop ⊢
  rw [← hDF1, ← hDH1] at hiniP
  rw [← hDF1] at hiniM
  exact lem_free_stop_of_families_start (Dj := Dj) hcd hc hk2 hp1 hsp (by omega) hb
    (fun j h1 h2 => (hDF j h1 h2).trans hDF1.symm) (fun j h1 h2 => (hDH j h1 h2).trans hDH1.symm)
    (by rw [hDH1]; exact hfc) hfree cb hp hiniP hiniM hrz hrd hfreeP hfreeM hcornerP hcornerM rF rG hrowH hrowK hsrcK hmK hstop


/-- **`lem:free-stop` at a chart source, for a stop at a start, with the free heads `1, …, k - 1`
given by the heights of the outer.** -/
theorem lem_free_stop_chart_heights_start_calibrated {r p w M k d c b : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M)
    (hspan : Prof.span P₂ = Prof.span P₁)
    (hcd : c + d = w) (hc : 1 ≤ c) (hk2 : 2 ≤ k) (hp1 : 1 ≤ p) (hkM : k < M)
    (hM2 : 2 ≤ M) (hlow : ∀ j, j ≤ k - 1 → heightB χ.D j = 1)
    (hhigh : ∀ j, M - 1 - (k - 1) ≤ j → j < M → heightB χ.D j = 1)
    (hsp : Prof.span P₁ = M * p + w) (hb : b + w = Prof.span P₁)
    (cb : IsCut (castBoard P₂ hspan) b)
    (hp : ∀ x, rhoRow w (boardW (Prof.span P₁) (castBoard P₂ hspan) jtSeries) ⬝ᵥ x = 0 →
      InKe w (((Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0 (w + 1) -
          Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) b b (w + 1)) -
        adj (gram w (boardW (Prof.span P₁) (castBoard P₂ hspan) jtSeries))
          (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0 (w + 1) -
            Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) b b (w + 1))) *ᵥ x))
    (hiniP : Operators.blk (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) 0 0
        (w + 1) =
      Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0 (w + 1))
    (hiniM : Operators.blk (projOp (Prof.span P₁) (antiT (Prof.properPaddedInverse P₁)) jtSeries) 0 0
        (w + 1) =
      Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) 0 0 (w + 1))
    (hrz : ∀ j, 1 ≤ j → j < k → ∀ i : Fin (w + 1), d < (i : ℕ) →
      (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (j * p) (j * p) (w + 1) -
        Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (j * p) (j * p)
          (w + 1)) 0 i = 0)
    (hrd : (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (1 * p) (1 * p)
        (w + 1) -
      Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (1 * p) (1 * p)
        (w + 1)) 0 ⟨d, by omega⟩ ≠ 0)
    (hfreeP : ∀ x, rhoRow w (boardW (Prof.span P₁) (castBoard P₂ hspan) jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (1 * p) (1 * p) (w + 1) *ᵥ
        x = Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) b b (w + 1) *ᵥ x)
    (hfreeM : ∀ x, rhoRow w (boardW (Prof.span P₁) (castBoard P₂ hspan) jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (1 * p) (1 * p)
          (w + 1) *ᵥ x =
        Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) b b (w + 1) *ᵥ x)
    (hcornerP : Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (1 * p) (1 * p)
        (w + 1) 0 (Fin.last w) =
      Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) b b (w + 1) 0
        (Fin.last w))
    (hcornerM : Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (1 * p)
        (1 * p) (w + 1) 0 (Fin.last w) =
      Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) b b (w + 1) 0
        (Fin.last w))
    {l l' : LambdaField⟦X⟧} (hl0 : coeff 0 l = 1) (hl0' : coeff 0 l' = 1)
    (hU : ∀ n, n < k * p + w + 1 →
      coeff n (unitU (Prof.span P₁) (castBoard P₂ hspan) jtSeries) =
        coeff n (unitU (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries * gridExpand p l))
    (hUT : ∀ n, n < k * p + w + 1 →
      coeff n (unitU (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) =
        coeff n (unitU (Prof.span P₁) (antiT (Prof.properPaddedInverse P₁)) jtSeries *
          gridExpand p l'))
    (hstop : devOf (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0
        (w + 1)) (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (k * p)
        (k * p) (w + 1)) = 0) :
    (devOf (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0 (w + 1))
      (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (1 * p) (1 * p)
        (w + 1)) *ᵥ mono w w) ⟨c, by omega⟩ = 0 := by
  obtain ⟨-, -, -, -, hw⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hwid] at hw
  exact lem_free_stop_chart_start_calibrated hS hχ hch hper hwid hM hspan
    (chart_freeHeadCuts_of_heights hS hχ hch hper hwid hM hM2 hw hspan hlow hhigh)
    hcd hc hk2 hp1 hkM
    (fun i h1 h2 => ⟨fun h => h (Or.inl (by omega)), fun h => h (Or.inr (by omega))⟩)
    (fun h => h (Or.inl (Nat.zero_le _))) (fun h => h (Or.inr (by omega))) hsp hb cb hp hiniP hiniM
    hrz hrd hfreeP hfreeM hcornerP hcornerM hl0 hl0' hU hUT hstop

end SkewRestorationClock.Cell
