/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/ChartChildren.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Grid.ChartKids
import SkewRestorationClock.Grid.ChartLayout
import SkewRestorationClock.Domino.ChartLargeHeights
import SkewRestorationClock.Grid.TrialFromKids
import SkewRestorationClock.Strip.WordsMarkChild

/-!
# The large components of a mate of a chart source are the children of a trial

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`) and the first lines of «Calibration on the pitch grid»: every large component of the
mate opens on the pitch grid, and its prime has a `Setting` whose component is a composite over a
legal mark of the common inner `K`.

`chart_source_children`: for a proper legal chart source `F`, any Schur mate `H`, the induction
hypothesis `hIH` of the paper for the noncell components, and a legal mark `ωK` of period `p` on a
diagram of span `p + w` with the windows of `H`, every large positive component `(a, l)` of `H` is a
child of the trial (`ChildSetting` over a legal mark whose inner is a translate of the inner of
`ωK`), and every large positive component opens on the grid and closes at phase `w`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Domino

/-- **The `ChildData` of every large positive component from the charts of the children.** -/
theorem hkids_of_charts {n : ℕ} {P₂ : Profile n} {ω : MarkedInner} {p w : ℕ} (hω : ω.IsLegal)
    (hper : ω.period = p)
    (hcharts : ∀ a l, LargeComp P₂ p w a l → ∃ (ω' : MarkedInner) (t : ℤ × ℤ) (D' : Diagram),
      ω'.IsLegal ∧ ω'.period = ω.period ∧ ω'.E = translate t ω.E ∧ IsConnectedSkew D' ∧
        span D' = l ∧ ChildSetting P₂ ω' p D' a) :
    ∀ a l, LargeComp P₂ p w a l →
      ∃ D : Diagram, IsConnectedSkew D ∧ span D = l ∧ ChildData P₂ ω p D a := by
  intro a l hl
  obtain ⟨ω', t, D', hω', hp', hE, hD', hs, hcs⟩ := hcharts a l hl
  obtain ⟨Di, hDi, hsi, hdata⟩ := childData_of_chartChild_legal hω hω' hE hp' hper hD' hcs
  exact ⟨Di, hDi, hsi.trans hs, hdata⟩

theorem chart_source_children {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    {ωK : MarkedInner} (hωK : ωK.IsLegal) (hperK : ωK.period = p) (hKspan : span ωK.E = p + w)
    (hKwin : WindowsAgree p ωK.E P₂.cells) :
    LargeOnGrid P₂ p w ∧
      ∀ a l, LargeComp P₂ p w a l → ∃ (ω' : MarkedInner) (τ : ℤ × ℤ) (D' : Diagram),
        ω'.IsLegal ∧ ω'.period = ωK.period ∧ ω'.E = translate τ ωK.E ∧ IsConnectedSkew D' ∧
          span D' = l ∧ ChildSetting P₂ ω' p D' a := by
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hspD, hwid] at hspF
  rw [hwid] at hwp
  rw [hspD] at hM2
  obtain ⟨u, hu⟩ := hch
  have hxi : P₁.xi 0 = P₂.xi 0 := by
    have h1 := span_eq_of_cellSchur_eq P₁.isConnectedSkew_cells P₂.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
    rw [Prof.span_cells (P := P₁), Prof.span_cells (P := P₂)] at h1
    have a1 := P₁.xi_pos 0
    have a2 := P₂.xi_pos 0
    have : (P₁.xi 0).toNat = (P₂.xi 0).toNat := h1
    omega
  have hP := Cell.properDet_eq_of_schur_eq hS hxi
  refine ⟨largeOnGrid_of_chart ⟨hχ, hper⟩ hu hwid hS hP, ?_⟩
  rintro a l ⟨A', B', h0', hl', hA', hB'⟩
  obtain ⟨S', ⟨i', hi', hAi'⟩, -⟩ :=
    setting_of_component_of_chart ⟨hχ, hper⟩ hu hwid hS hP h0' hl'
  have hs' : B' - A' = l * p + w := by rw [hB', hA']; ring_nf; omega
  have hl1 : 1 ≤ l := by
    by_contra h
    have : l = 0 := by omega
    subst this
    omega
  obtain ⟨t', hst'⟩ := exists_t_of_setting S' hl' hwp
  have ht' : 1 ≤ t' := by
    by_contra h
    have : t' = 0 := by omega
    subst this
    omega
  have hwin' : ∀ k ≤ S'.O₂.r, WindowsAgree p (S'.cellOf k) P₂.cells :=
    windows_of_chart S' hχ ⟨u, hu⟩ hper hwid hp2 hM2 hwp hl' hspF ht' (by rw [hwid]; exact hst')
  exact childSetting_of_windows S' hωK hperK hwp hKspan hKwin hwin' (hIH A' B' h0' hl' S') hl1
    hs' hi' (by rw [hAi', hA'])

end SkewRestorationClock.Grid
