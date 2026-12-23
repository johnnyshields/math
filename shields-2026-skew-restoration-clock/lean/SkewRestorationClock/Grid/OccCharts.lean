/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.ChartLayout

/-!
# The composite form of the components of an occurrence from their charts

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`, tex l. 548): "If a noncell occurs, its chart supplies a legal mark on `K`.  Any
other such mark reconciles at this pitch by the ordinary change of reading on its own outer."

`hocc_of_charts`: if every component of an occurrence of span `t p + w` of a profile is the parent
of a proper legal chart whose mark IS the mark `ω` (not only the same inner), then it is
`translate u (ω ∘ D)` with `D` connected of span `t`, which is the form `hocc₁`, `hocc₂` of
`lem_calibration_of_composites`.  For a chart whose mark has the same inner but is a different mark
the change of reading is needed, and it is not in the tree.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip

theorem hocc_of_charts {n : ℕ} {P : Profile n} {f : Lambda} {s : ℕ} (O : ProfileOcc P f s)
    {ω : MarkedInner} {p t N : ℕ} (hω : ω.IsLegal) (hper : ω.period = p) (hp : 0 < p)
    (hs : s = t * p + ω.width) (htN : t < N)
    (hcharts : ∀ k (hk : k < O.r), ∃ χ : Chart, χ.IsProperLegal ∧ χ.ω = ω ∧
      χ.IsChartOf (compProfile (O.flags.comp k hk)).cells) :
    ∀ k (hk : k < O.r), ∃ (D : Diagram) (u : ℤ × ℤ) (MD : ℕ), IsConnectedSkew D ∧
      span D = MD ∧ MD < N ∧ t * p ≤ MD * p ∧
      (compProfile (O.flags.comp k hk)).cells = translate u (ω.compose D) := by
  intro k hk
  obtain ⟨χ, hχ, hωχ, u, hu⟩ := hcharts k hk
  have hD : IsConnectedSkew χ.D := hχ.1
  have hsp : span (compProfile (O.flags.comp k hk)).cells = s := by
    rw [Prof.span_cells]
    have h1 := span_compProfile (O.flags.comp k hk)
    have h2 := O.e_eq k hk
    change Prof.span (compProfile (O.flags.comp k hk)) = s
    omega
  have hcomp : (compProfile (O.flags.comp k hk)).cells = translate u (ω.compose χ.D) := by
    rw [hu, Chart.parent, hωχ]
  have hspc : span (ω.compose χ.D) = span χ.D * p + ω.width := by
    exact span_compose_nat hω hper hD
  have hsp2 : span (compProfile (O.flags.comp k hk)).cells = span (ω.compose χ.D) := by
    rw [hcomp, SkewGluing.span_translate]
  have hMD : span χ.D = t := by
    have : span χ.D * p = t * p := by omega
    exact Nat.eq_of_mul_eq_mul_right hp this
  exact ⟨χ.D, u, t, hD, hMD, htN, le_rfl, hcomp⟩

end SkewRestorationClock.Grid
