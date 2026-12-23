/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopChartHeights.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.FreeStopChartSource
import SkewRestorationClock.Cell.FreeFirstChart

/-!
# The free heads of a chart source from the heights of the outer

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`: "Free heads have their two actual cuts") and «Admitting a mark on a single
copy» (`lem:free-stop`).

`chart_freeHeadCuts_of_heights`: for a proper legal chart source of span `M ≥ 2` and any Schur mate,
if the outer has height one at `j ≤ k` and at `M - 1 - k ≤ j < M`, the mate's proper board has the
two cuts `i p`, `i p + w + 1` of every head `i ≤ k` and `M - k ≤ i` (the heads that `lem:free-stop`
asks free before a stop at `k`): the cuts of the source at the same positions, in both readings, are
the heights of the outer (`chart_facts`), and they transfer to the mate (`mate_cuts_of_source_cuts`).
No legal mark of the cell and no large component enters.  `free_heads_heights` is the converse.

`lem_free_stop_chart_heights`: `lem_free_stop_chart_source` with the free-head hypotheses
(`FreeHeadCuts` and the freeness of the heads) replaced by these heights.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words PowerSeries Matrix

/-- **The two cuts of the heads before a stop, from the heights of the outer.** -/
theorem chart_freeHeadCuts_of_heights {r p w M k : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M) (hM2 : 2 ≤ M)
    (hw : w < p) (hspan : Prof.span P₂ = Prof.span P₁)
    (hlow : ∀ j, j ≤ k → heightB χ.D j = 1)
    (hhigh : ∀ j, M - 1 - k ≤ j → j < M → heightB χ.D j = 1) :
    FreeHeadCuts (castBoard P₂ hspan) p w M (fun i => ¬ (i ≤ k ∨ M ≤ i + k)) := by
  classical
  obtain ⟨hspF, -, hM2', hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hM, hwid] at hspF
  have hN : SkewGluing.span P₁.cells = M * p + w := hspF
  have hsp1 : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hN
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  obtain ⟨⟨e1, -⟩, -, -, ⟨e4, -⟩⟩ := chart_source_end_cuts_of_lt hS hχ hch hper hwid hp2
    (by omega) hw hN
  obtain ⟨-, -, -, -, hfacts⟩ := chart_facts P₁.isConnectedSkew_cells hχ hch hper hwid hp2 hM2 hw hN
  -- heights of the source at the ends of the blocks
  have hq : ∀ j, j < M' + 1 → heightB χ.D j = 1 →
      heightB P₁.cells (j * p + w) = 1 ∧ heightB P₁.cells ((j + 1) * p - 1) = 1 := by
    intro j hj h
    have a := hfacts j hj
    exact ⟨a.1.symm.trans h, a.2.1.symm.trans (a.1.symm.trans h)⟩
  have cutP : ∀ i, 1 ≤ i → i ≤ M' + 1 → heightB χ.D (i - 1) = 1 →
      IsCut (Prof.properPaddedInverse P₁) (i * p) := by
    intro i h1 h2 h
    have := (hq (i - 1) (by omega) h).2
    rw [show i - 1 + 1 = i by omega] at this
    exact isCut_properPadded P₁ (Nat.mul_pos (by omega) (by omega)) (by
      have := Nat.mul_le_mul_right p h2; omega) this
  have cutQ : ∀ i, i < M' + 1 → heightB χ.D i = 1 →
      IsCut (Prof.properPaddedInverse P₁) (i * p + (w + 1)) := by
    intro i h2 h
    have := (hq i h2 h).1
    exact isCut_properPadded P₁ (by omega) (by
      have := Nat.mul_le_mul_right p (show i + 1 ≤ M' + 1 by omega); nlinarith)
      (by rw [show i * p + (w + 1) - 1 = i * p + w by omega]; exact this)
  have hlowD : ∀ j, j ≤ k → heightB χ.D j = 1 := hlow
  intro i hi hnc
  have hnc' : i ≤ k ∨ M' + 1 ≤ i + k := by
    by_contra h; exact hnc h
  have hH : ∀ j, j < M' + 1 → (j ≤ k ∨ M' ≤ j + k) → heightB χ.D j = 1 := by
    intro j hj hjc
    rcases hjc with h | h
    · exact hlow j h
    · exact hhigh j (by omega) hj
  have hmw := Nat.mul_le_mul_right p (show M' + 1 ≤ M' + 1 from le_rfl)
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · exact ⟨by rw [Nat.zero_mul]; exact Cell.isCut_zero _, by simpa using n17_cast_cut P₂ hspan e1⟩
  by_cases hiM : i = M' + 1
  · subst hiM
    refine ⟨n17_cast_cut P₂ hspan e4, ?_⟩
    have : (M' + 1) * p + (w + 1) = Prof.span P₁ + 1 := by omega
    rw [this]; exact Cell.isCut_top (castBoard P₂ hspan)
  have hiM' : i ≤ M' := by omega
  -- the four source cuts
  have hi1 : heightB χ.D (i - 1) = 1 := hH (i - 1) (by omega) (by omega)
  have hi2 : heightB χ.D i = 1 := hH i (by omega) (by omega)
  have hi3 : heightB χ.D (M' + 1 - i) = 1 := hH (M' + 1 - i) (by omega) (by omega)
  have hi4 : heightB χ.D (M' + 1 - i - 1) = 1 := hH (M' + 1 - i - 1) (by omega) (by omega)
  have s1 := cutP i hi0 (by omega) hi1
  have s2 := cutQ i (by omega) hi2
  have t1 : IsCut (antiT (Prof.properPaddedInverse P₁)) (i * p) := by
    refine isCut_antiT_of _ ?_
    have := cutQ (M' + 1 - i) (by omega) hi3
    rwa [show Prof.span P₁ + 1 - i * p = (M' + 1 - i) * p + (w + 1) by
      rw [hsp1, Nat.sub_mul]; have := Nat.mul_le_mul_right p (show i ≤ M' + 1 by omega); omega]
  have t2 : IsCut (antiT (Prof.properPaddedInverse P₁)) (i * p + (w + 1)) := by
    refine isCut_antiT_of _ ?_
    have := cutP (M' + 1 - i) (by omega) (by omega) hi4
    rwa [show Prof.span P₁ + 1 - (i * p + (w + 1)) = (M' + 1 - i) * p by
      rw [hsp1, Nat.sub_mul]; have := Nat.mul_le_mul_right p (show i ≤ M' + 1 by omega); omega]
  exact ⟨n17_cast_cut P₂ hspan (Probes.mate_cuts_of_source_cuts P₁ P₂ hS s1 t1).1,
    n17_cast_cut P₂ hspan (Probes.mate_cuts_of_source_cuts P₁ P₂ hS s2 t2).1⟩

/-- **`lem:free-stop` at a chart source with the free heads given by the heights of the outer.** -/
theorem lem_free_stop_chart_heights {r p w M k d c b : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M)
    (hspan : Prof.span P₂ = Prof.span P₁)
    (hcd : c + d = w) (hc : 1 ≤ c) (hk : 1 ≤ k) (hp1 : 1 ≤ p) (hkM : k < M)
    (hM2 : 2 ≤ M) (hlow : ∀ j, j ≤ k → heightB χ.D j = 1)
    (hhigh : ∀ j, M - 1 - k ≤ j → j < M → heightB χ.D j = 1)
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
    (hrz : ∀ j, 1 ≤ j → j ≤ k → ∀ i : Fin (w + 1), d < (i : ℕ) →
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
    (hstop : devOf (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0
        (w + 1)) (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (k * p)
        (k * p) (w + 1)) = 0) :
    (devOf (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0 (w + 1))
      (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (1 * p) (1 * p)
        (w + 1)) *ᵥ mono w w) ⟨c, by omega⟩ = 0 := by
  obtain ⟨-, -, -, -, hw⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hwid] at hw
  exact lem_free_stop_chart_source hS hχ hch hper hwid hM hspan
    (chart_freeHeadCuts_of_heights hS hχ hch hper hwid hM hM2 hw hspan hlow hhigh)
    hcd hc hk hp1 hkM
    (fun i h1 h2 => ⟨fun h => h (Or.inl h2), fun h => h (Or.inr (by omega))⟩)
    (fun h => h (Or.inl (Nat.zero_le _))) (fun h => h (Or.inr (by omega))) hsp hb cb hp hiniP hiniM
    hrz hrd hfreeP hfreeM hcornerP hcornerM hstop

end SkewRestorationClock.Cell
