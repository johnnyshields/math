/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinThinSrcIncl.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Windows.BordersWinThinCorner
import SkewRestorationClock.Operators.ChartFamilies

/-!
# The source inclusions at the heads of the thin composite, in the form of `lem:span-head`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:include`, `lem:span-head`).

`incl_pair_of_inclAt`: `InclAt` at a window is the pair of `Incl` for the selection and for the
reversed selection.

`thinParent_hsrcIncl`: for the composite `thinParentProfile` of `rowFive` over `thinOuter` (a
nonribbon outer; pitch `4`, width `1`), at every internal head `j` (`1 ≤ j < 5`) the four inclusions
of the source at the window `4 j` and at its reflection, with the shape of `hsrcIncl` in
`lem_span_head_incl`.  The inclusions come from `chart_source_incl`, which needs no ribbon
hypothesis.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  Matrix PowerSeries

theorem incl_pair_of_inclAt {m w a : ℕ} {CF IF : Finset (Fin (m + 1))}
    (hw0 : 0 + (w + 1) ≤ m + 1) (hb : a + (w + 1) ≤ m + 1) (h : InclAt CF IF a w hb) :
    Incl w a hw0 hb CF IF ∧
      Incl w a hw0 hb (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩

theorem thinParent_span : Prof.span thinParentProfile = 21 := by decide +kernel

theorem thinParent_hsrcIncl {j : ℕ} (hj1 : 1 ≤ j) (hj : j < 5)
    (hw : j * 4 + (1 + 1) ≤ Prof.span thinParentProfile + 1) :
    ∀ CF IF : Finset (Fin (Prof.span thinParentProfile + 1)),
      IsPaddedInverse (mulMat (Prof.span thinParentProfile) jtSeries)
        (Prof.properPaddedInverse thinParentProfile) CF IF →
      Incl 1 (j * 4) (by omega) hw CF IF ∧
      Incl 1 (Prof.span thinParentProfile + 1 - (j * 4 + (1 + 1))) (by omega) (by omega) CF IF ∧
      Incl 1 (j * 4) (by omega) hw (IF.map Fin.revPerm.toEmbedding)
        (CF.map Fin.revPerm.toEmbedding) ∧
      Incl 1 (Prof.span thinParentProfile + 1 - (j * 4 + (1 + 1))) (by omega) (by omega)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding) := by
  intro CF IF hsel
  have hχ : SkewRestorationClock.IsProperLegalOfPitch (Chart.mk thinOuter rowFive) 4 :=
    ⟨⟨thinOuter_connected, by decide +kernel, by decide +kernel, rowFive_legal⟩, rowFive_period⟩
  have hF : (Chart.mk thinOuter rowFive).IsChartOf (Chart.mk thinOuter rowFive).parent :=
    ⟨0, SkewGluing.translate_zero.symm⟩
  have hsp := thinParent_span
  have hD : span (Chart.mk thinOuter rowFive).D = 5 := thinOuter_span
  have key := fun (t : ℕ) (ht : ∃ i, 1 ≤ i ∧ i < 5 ∧ t = i * 4)
      (hws : t + (1 + 1) ≤ Prof.span thinParentProfile + 1) =>
    chart_source_incl (p := 4) hχ hF thinParentProfile (0, -12) thinParent_eq CF IF hsel t
      (by obtain ⟨i, h1, h2, h3⟩ := ht; exact ⟨i, h1, by rw [hD]; exact h2, h3⟩) hws
  have a := incl_pair_of_inclAt (by omega) hw (key (j * 4) ⟨j, hj1, hj, rfl⟩ hw)
  have hb : (5 - j) * 4 + (1 + 1) ≤ Prof.span thinParentProfile + 1 := by omega
  have b := incl_pair_of_inclAt (by omega) hb
    (key ((5 - j) * 4) ⟨5 - j, by omega, by omega, rfl⟩ hb)
  have e : Prof.span thinParentProfile + 1 - (j * 4 + (1 + 1)) = (5 - j) * 4 := by omega
  refine ⟨a.1, ?_, a.2, ?_⟩
  · simp only [e]; exact b.1
  · simp only [e]; exact b.2

end SkewRestorationClock.Windows
