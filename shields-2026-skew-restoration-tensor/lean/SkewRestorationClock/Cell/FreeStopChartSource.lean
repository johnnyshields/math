/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopChartSource.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.FreeStopChart
import SkewRestorationClock.Cell.FreeStopRun

/-!
# `lem:free-stop` on the boards of a chart source

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:free-stop`): "Suppose a greatest signature before the stop occurs exactly once.  Put
`c = w - d`.  Then `[z^c] X_1 e_w = 0`."

`lem_free_stop_chart_source`: for a proper legal chart source `P₁` (any outer, ribbon or not) and a
Schur mate `P₂`, the family of `lem:enter` data at the windows `j p`, `1 ≤ j ≤ k`, is produced from
the free heads (`enterBoardData_of_chart_at`, no ribbon hypothesis) and fed to
`lem_free_stop_of_families`.  The conclusion is on the mate's own proper board `castBoard P₂ hspan`.

The inputs that remain, each stated on the actual boards, are the paper's context of the lemma and
the two comparisons of the source with the mate:

* the cuts of the free heads `1, …, k` and `M - 1, …, M - k` of the mate (`FreeHeadCuts`, the
  second sentence of `lem:cell-blocks`) and the cut at the terminal window `b`;
* the paired end equality of the mate (`PairedEndEq`);
* the equality of the initial head blocks of the source and of the mate in both reads (`hiniP`,
  `hiniM`);
* `eq:free-first` for the first head in both reads (`hfreeP`, `hfreeM`);
* the first-row signature facts at the free heads (`hrz`: the first rows of the two readings agree
  above `d`; `hrd`: they differ at `d`), the equal corners (`hcornerP`, `hcornerM`) and the stop at
  `k` (`hstop`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words PowerSeries Matrix

/-- **`lem:free-stop` at a chart source.** -/
theorem lem_free_stop_chart_source {r p w M k d c b : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M)
    (hspan : Prof.span P₂ = Prof.span P₁) {cov : ℕ → Prop}
    (hfc : FreeHeadCuts (castBoard P₂ hspan) p w M cov)
    (hcd : c + d = w) (hc : 1 ≤ c) (hk : 1 ≤ k) (hp1 : 1 ≤ p) (hkM : k < M)
    (hfree : ∀ i, 1 ≤ i → i ≤ k → ¬ cov i ∧ ¬ cov (M - i)) (f0 : ¬ cov 0) (fM : ¬ cov M)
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
  subst hwid hM
  have hD : ∀ j, 1 ≤ j → j ≤ k → ∃ D : EnterBoardData (Prof.span P₁) χ.ω.width (j * p),
      D.LF = Prof.properPaddedInverse P₁ ∧ D.LH = castBoard P₂ hspan := fun j h1 h2 =>
    enterBoardData_of_chart_at (F := P₁.cells) ⟨hχ, hper⟩ hch P₁ P₂ 0
      (SkewGluing.translate_zero).symm hS hspan hfc h1 (by omega) f0 (hfree j h1 h2).1
      (hfree j h1 h2).2 fM
  choose Dj hDF hDH using hD
  have hDF1 := hDF 1 le_rfl hk
  have hDH1 := hDH 1 le_rfl hk
  rw [← hDH1] at cb hp hiniM hrz hrd hfreeP hfreeM hcornerP hcornerM hstop ⊢
  rw [← hDF1, ← hDH1] at hiniP
  rw [← hDF1] at hiniM
  exact lem_free_stop_of_families (Dj := Dj) hcd hc hk hp1 hsp (by omega) hb
    (fun j h1 h2 => (hDF j h1 h2).trans hDF1.symm) (fun j h1 h2 => (hDH j h1 h2).trans hDH1.symm)
    (by rw [hDH1]; exact hfc) hfree cb hp hiniP hiniM hrz hrd hfreeP hfreeM hcornerP hcornerM hstop

end SkewRestorationClock.Cell
