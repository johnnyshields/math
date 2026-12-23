/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionTurnedChild.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.FreeActionTurnedInterior
import SkewRestorationClock.Grid.ChildProjTurn
import SkewRestorationClock.Grid.ChartSourceAny
import SkewRestorationClock.Grid.CompInvBoard
import SkewRestorationClock.Cell.NoLaterRowsSource
import SkewRestorationClock.Cell.TwoStartsChart

/-!
# The turned head interior to a component whose profile has a chart

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, second sentence) with `lem:strip`.

`headDev_turned_interior_of_chart`: the three hypotheses on the component's own projection of
`headDev_turned_interior_of_inputs` (`hlow`, `hNL`, `hY`) are derived from a proper legal chart `χ_Y`
of the profile `compProfile hpc` of the component: its proper inverse is the window of `compInv`
(`blk_compInv_eq`), the turn of the component is the turn of the window (`compInv_antiT`), the
projection of the component is the projection of the local board (`blk_childProj_eq`), and the local
board is a chart source (`chart_source_noLaterRows`, `chart_source_rows_initial`).  The one hypothesis
left on the ratio is `hG`: `U_A / U` gridded below `k p + w + 1`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Cell SkewRestorationClock.Compensation SkewRestorationClock.Domino
  PowerSeries Matrix

set_option maxHeartbeats 1600000

theorem headDev_turned_interior_of_chart {n p w a g y k : ℕ} (P : Profile n) (hgy : g < y)
    (hy : y ≤ Prof.span P) (hpc : IsPosComp (profRows P, profCols P) g y)
    (hS : g + p ≤ y) (hwp : w < p)
    (cwT : IsCut (antiT (Prof.properPaddedInverse P)) (w + 1))
    (cpT : IsCut (antiT (Prof.properPaddedInverse P)) p)
    (hC : ∀ c, 1 ≤ c → c < p → (c ∈ profCols P ↔ g + c ∈ profCols P))
    (hI : ∀ c, c < p → (c ∈ profRows P ↔ g + c ∈ profRows P))
    (hCT : ∀ c, 1 ≤ c → c < p → (Prof.span P - c ∈ profRows P ↔ y - c ∈ profRows P))
    (hIT : ∀ c, c < p → (Prof.span P - c ∈ profCols P ↔ y - c ∈ profCols P))
    (hk : a * p = (Prof.span P - y) + k * p)
    (hG : GriddedBelow p (k * p + w + 1)
      (compU jtSeries (antiT (Prof.properPaddedInverse P)) (⟨y, by omega⟩ : Fin (Prof.span P + 1)).rev
          (⟨g, by omega⟩ : Fin (Prof.span P + 1)).rev *
        (uSer jtSeries (antiT (Prof.properPaddedInverse P)))⁻¹))
    (hkw : k * p + w ≤ y - g)
    (χY : Chart) (hχY : IsProperLegalOfPitch χY p) (hchY : χY.IsChartOf (compProfile hpc).cells)
    (hwY : χY.ω.width = w) (hk1 : 1 ≤ k) (hkD : k < span χY.D) :
    Cell.headDev (antiT (Prof.properPaddedInverse P)) p w a = 0 := by
  subst hwY
  set Y := compProfile hpc with hYdef
  have hsY : Prof.span Y = y - g := span_compProfile (h := hpc)
  have hcut := cuts_of_posComp P hgy hy hpc
  have hcomp := compData_of_posComp P hgy hy hpc hcut.1 hcut.2
  have hR := compData_rev hcomp
  have hrevy : ((⟨y, by omega⟩ : Fin (Prof.span P + 1)).rev : ℕ) = Prof.span P - y := by
    simp only [Fin.val_rev]; omega
  have hblk := blk_antiT (compInv (Prof.properPaddedInverse P) (⟨g, by omega⟩ : Fin (Prof.span P + 1))
      (⟨y, by omega⟩ : Fin (Prof.span P + 1))) (a := g) (a' := Prof.span P - y)
      (ℓ := Prof.span Y + 1) (by omega)
  have hlocal : Operators.blk (compInv (antiT (Prof.properPaddedInverse P))
      (⟨y, by omega⟩ : Fin (Prof.span P + 1)).rev (⟨g, by omega⟩ : Fin (Prof.span P + 1)).rev)
      (Prof.span P - y) (Prof.span P - y) (Prof.span Y + 1) =
      antiT (Prof.properPaddedInverse Y) := by
    rw [compInv_antiT, hblk, blk_compInv_eq P hgy hy hpc]
  have hlocal' : Operators.blk (compInv (antiT (Prof.properPaddedInverse P))
      (⟨y, by omega⟩ : Fin (Prof.span P + 1)).rev (⟨g, by omega⟩ : Fin (Prof.span P + 1)).rev)
      ((⟨y, by omega⟩ : Fin (Prof.span P + 1)).rev : ℕ) ((⟨y, by omega⟩ : Fin (Prof.span P + 1)).rev : ℕ)
      (Prof.span Y + 1) = antiT (Prof.properPaddedInverse Y) := by
    rw [hrevy]; exact hlocal
  have hrows := chart_rows_initial_any (F := Y.cells) hχY hchY Y 0
    (by rw [SkewGluing.translate_zero]) hk1 hkD
  have hNLY : ∀ k' ≤ k, NoLaterRows (Prof.span Y) χY.ω.width (k' * p)
      (antiT (Prof.properPaddedInverse Y)) := fun k' hk' =>
    (chart_noLaterRows_any hχY hchY Y 0 (by rw [SkewGluing.translate_zero])
      (j := k') (by omega)).2
  have hyS : ((⟨g, by omega⟩ : Fin (Prof.span P + 1)).rev : ℕ) =
      ((⟨y, by omega⟩ : Fin (Prof.span P + 1)).rev : ℕ) + Prof.span Y := by
    simp only [Fin.val_rev]; omega
  obtain ⟨hl, hn, hy'⟩ := child_facts (p := p) (w := χY.ω.width) (k := k) hR hyS
    (by omega)
    (by
      rw [hlocal']
      intro k' hk' i h1 h2 l hl
      exact hNLY k' hk' (k' * p + i) l (by omega) (by omega) (by omega))
    (by rw [hlocal']; exact hrows.2)
  refine headDev_turned_interior_of_inputs P hgy hy hpc hS hwp cwT cpT hC hI hCT hIT hk hG
    (fun a' b h1 h2 => hl a' b (by rw [hrevy]; exact h1) (by rw [hrevy]; exact h2))
    (fun k' hk' i h1 h2 l hl' => ?_) (fun i hi j => ?_) hkw
  · have := hn k' hk' i h1 h2 l (by rw [hrevy]; exact hl')
    rw [hrevy] at this
    exact this
  · have := hy' i hi j
    rw [hrevy] at this
    exact this

end SkewRestorationClock.Grid
