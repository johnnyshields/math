/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopChartStartRef.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeStopChartStart
import SkewRestorationClock.Cell.FreeStopFamStartRef

/-!
# `lem:free-stop` on a chart source at a start, with no identification of the initial blocks

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy» (`lem:free-stop`).

`lem_free_stop_chart_start_ref` is `lem_free_stop_chart_start` without `hiniP`, `hiniM`, with `hsrcK` the source heads at the stopping window on the source's own initial blocks.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Windows SkewRestorationClock.Words PowerSeries Matrix

theorem lem_free_stop_chart_start_ref {r p w M k d c b : ℕ} {P₁ P₂ : Profile (r + 1)}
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
    (hrowF : NoLaterRows (Prof.span P₁) w (k * p) (Prof.properPaddedInverse P₁))
    (hrowG : NoLaterRows (Prof.span P₁) w (k * p) (antiT (Prof.properPaddedInverse P₁)))
    (hrowH : NoLaterRows (Prof.span P₁) w (k * p) (castBoard P₂ hspan))
    (hrowK : NoLaterRows (Prof.span P₁) w (k * p) (antiT (castBoard P₂ hspan)))
    (hsrcK : ∃ gp gm : Fin (w + 1) → LambdaField,
      Operators.blk (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) (k * p) (k * p) (w + 1) =
        Operators.blk (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) 0 0 (w + 1) + Matrix.vecMulVec (e0 w) gp ∧
      Operators.blk (projOp (Prof.span P₁) (antiT (Prof.properPaddedInverse P₁)) jtSeries) (k * p) (k * p) (w + 1) =
        Operators.blk (projOp (Prof.span P₁) (antiT (Prof.properPaddedInverse P₁)) jtSeries) 0 0 (w + 1) +
          Matrix.vecMulVec (e0 w) gm ∧
      Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (k * p) (k * p) (w + 1) 0 +
        Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (k * p) (k * p) (w + 1) 0 = gp + gm)
    (hmK : Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (k * p) (k * p) (w + 1) -
        Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) 0 0 (w + 1) =
      Matrix.vecMulVec (e0 w)
        (Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (k * p) (k * p) (w + 1) 0) -
        devOf (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0 (w + 1))
          (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (k * p) (k * p) (w + 1)))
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
  rw [← hDH1] at cb hp hrz hrd hfreeP hfreeM hcornerP hcornerM hstop hrowH hrowK hsrcK hmK ⊢
  rw [← hDF1] at hrowF hrowG hsrcK
  exact lem_free_stop_of_families_start_ref (Dj := Dj) hcd hc hk2 hp1 hsp (by omega) hb
    (fun j h1 h2 => (hDF j h1 h2).trans hDF1.symm) (fun j h1 h2 => (hDH j h1 h2).trans hDH1.symm)
    (by rw [hDH1]; exact hfc) hfree cb hp hrz hrd hfreeP hfreeM hcornerP hcornerM hrowF hrowG hrowH hrowK hsrcK hmK hstop

end SkewRestorationClock.Cell
