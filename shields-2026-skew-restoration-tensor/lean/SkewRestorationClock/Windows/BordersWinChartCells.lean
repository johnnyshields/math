/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinChartCells.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Windows.BordersWinIdent

/-!
# A component that is a translate of a composite has the profile of the composite

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "the source has a proper chart on that component".

`cellProfile_compose_of_cells`: if the diagram of a profile `Q` is a translate of `B`
(`Q.cells = translate t B`, as `Chart.IsChartOf χ F` gives for `B = χ.ω.compose χ.D`), then
`cellProfile B = ⟨n, Q⟩`.  This is the shape of the hypothesis `cellProfile (ω.compose A) = B` in
`ChartOf`; `ChartOf.of_cells` assembles it for a component whose diagram is a translate of a
composite.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Strip SkewRestorationClock.Words
  PowerSeries

theorem cellProfile_compose_of_cells {B : Diagram} {n : ℕ} {Q : Profile n}
    (hB : IsConnectedSkew B) {t : ℤ × ℤ} (h : Q.cells = translate t B) :
    cellProfile B = ⟨n, Q⟩ := by
  have h1 : cellProfile B = cellProfile Q.cells :=
    (cellProfile_eq_iff hB (Profile.isConnectedSkew_cells Q)).2 ⟨t, h⟩
  rw [h1]
  exact cellProfile_cells Q

/-- **The profile of the source is that of its chart** `F = ω ∘ D`: `cellProfile F = ⟨n, P⟩` and
`F` a translate of `ω.compose D` (as `Chart.IsChartOf χ F` says) give `cellProfile (ω.compose D) = ⟨n, P⟩`. -/
theorem cellProfile_compose_of_chart {F B : Diagram} {n : ℕ} {P : Profile n}
    (hB : IsConnectedSkew B) (hF : IsConnectedSkew F) (hFP : cellProfile F = ⟨n, P⟩)
    (h : ∃ t, F = translate t B) : cellProfile B = ⟨n, P⟩ := by
  rw [← hFP]
  exact (cellProfile_eq_iff hB hF).2 h

/-- **`ChartOf` for a component that is a translate of a composite.** -/
theorem ChartOf.of_cells {ω : MarkedInner} {R A : Diagram} {N m : ℕ} {Hc Hc' : LambdaField⟦X⟧}
    {n : ℕ} {Q : Profile n} (hω : ω.IsLegal) (hA : IsConnectedSkew A) (hspA : span A = m)
    (hm1 : 1 ≤ m) (hmN : m ≤ N) {t : ℤ × ℤ} (h : Q.cells = translate t (ω.compose A))
    (hL : ∃ Lc : Matrix (Fin (Prof.span (cellProfile A).2 + 1))
        (Fin (Prof.span (cellProfile A).2 + 1)) LambdaField,
      IsPaddedInverse (mulMat (Prof.span (cellProfile A).2) Hc) Lc
        (Finset.univ.image (Prof.properCol (cellProfile A).2))
        (Finset.univ.image (Prof.properRow (cellProfile A).2)))
    (hl : ∃ l' : LambdaField⟦X⟧, coeff 0 l' = 1 ∧
      (∀ j, 1 ≤ j → j < m → wordY (rotate A) j = 0 → coeff j l' = 0) ∧
      (∀ j, j < m → wordX (rotate A) j = 1 → coeff j (Hc' * l') = 0)) :
    ChartOf ω R N Hc Hc' ⟨n, Q⟩ :=
  ⟨A, m, hA, hspA, hm1, hmN,
    cellProfile_compose_of_cells (hω.isConnectedSkew_compose hA) h, hL, hl⟩

/-- **`ChartOf` for the source**, from the hypothesis that the source `F` (with profile `⟨n, P⟩`) is a
translate of the composite `ω.compose D`. -/
theorem ChartOf.of_chart {ω : MarkedInner} {R D F : Diagram} {N m : ℕ} {Hc Hc' : LambdaField⟦X⟧}
    {n : ℕ} {P : Profile n} (hω : ω.IsLegal) (hD : IsConnectedSkew D) (hF : IsConnectedSkew F)
    (hFP : cellProfile F = ⟨n, P⟩) (hspD : span D = m) (hm1 : 1 ≤ m) (hmN : m ≤ N)
    (ht : ∃ t, F = translate t (ω.compose D))
    (hL : ∃ Lc : Matrix (Fin (Prof.span (cellProfile D).2 + 1))
        (Fin (Prof.span (cellProfile D).2 + 1)) LambdaField,
      IsPaddedInverse (mulMat (Prof.span (cellProfile D).2) Hc) Lc
        (Finset.univ.image (Prof.properCol (cellProfile D).2))
        (Finset.univ.image (Prof.properRow (cellProfile D).2)))
    (hl : ∃ l' : LambdaField⟦X⟧, coeff 0 l' = 1 ∧
      (∀ j, 1 ≤ j → j < m → wordY (rotate D) j = 0 → coeff j l' = 0) ∧
      (∀ j, j < m → wordX (rotate D) j = 1 → coeff j (Hc' * l') = 0)) :
    ChartOf ω R N Hc Hc' ⟨n, P⟩ :=
  ⟨D, m, hD, hspD, hm1, hmN,
    cellProfile_compose_of_chart (hω.isConnectedSkew_compose hD) hF hFP ht, hL, hl⟩

end SkewRestorationClock.Windows
