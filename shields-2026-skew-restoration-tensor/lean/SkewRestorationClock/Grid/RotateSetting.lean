/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/RotateSetting.lean (dependency closure of the cell admission)
import SkewRestorationClock.Grid.RotateCuts
import SkewRestorationClock.Grid.LargeOnGridOcc
import SkewRestorationClock.Windows.BordersWinSettingRotate

/-!
# The layout of the large components from a `Setting`, in both readings

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`, first clause) and «Calibration on the pitch grid» (`lem:private-return`, proof):
"the components of span at least `p` are the large ones, on the intervals `[a p, (a + l) p + w]`".

For a `Windows.Setting` the large components of the flags of the mate are the occurrences
(`LargeAreOccurrences S`).  The half-turned setting `S.rotate` has the occurrences
`[N - e_{r-i-1}, N - a_{r-i}]`, so its large components are the reflections of those of `S`:

* `isPosComp_of_reflect_rotate`: a positive component of the turned flags reflects to a positive
  component of the flags (the converse of `isPosComp_reflect`);
* `largeAreOccurrences_rotate`: `LargeAreOccurrences S` gives `LargeAreOccurrences S.rotate`;
* `largeExtremes_projOp_of_setting`, `largeExtremes_projOp_antiT_rotate_of_setting`: the layouts
  `LargeExtremes` of the two readings of the proper board of the mate, with the intervals
  `compLarge P₂ p w` and `compLarge P₂.rotate p w`.

`LargeAreOccurrences S` itself is an input: a `Setting` is for one prime `f`, and nothing in it
excludes a further large component with another Schur function.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows

/-- **A positive component of the turned flags reflects to a positive component of the flags.** -/
theorem isPosComp_of_reflect_rotate {n : ℕ} (P : Profile n) {A B : ℕ}
    (h : IsPosComp (profRows P.rotate, profCols P.rotate) A B) :
    IsPosComp (profRows P, profCols P) (Prof.span P - B) (Prof.span P - A) := by
  have hB : B ≤ Prof.span P := by
    have := (rows_lt_span P.rotate (posComp_b h).1).le
    rwa [Domino.span_rotate_eq] at this
  obtain ⟨hAB, hA0, hpos, hB0⟩ := h
  have e1 := hAt_rotate P (d := A) (by omega)
  have e2 := hAt_rotate P (d := B + 1) (by omega)
  refine ⟨by omega, ?_, fun j h1 h2 => ?_, ?_⟩
  · rw [hA0] at e1
    rw [show Prof.span P - B = Prof.span P + 1 - (B + 1) by omega]
    rw [hB0] at e2
    exact e2.symm
  · have e3 := hAt_rotate P (d := Prof.span P - j) (by omega)
    have e4 := hpos (Prof.span P - j - 1) (by omega) (by omega)
    rw [show Prof.span P - j - 1 + 1 = Prof.span P - j by omega, e3,
      show Prof.span P + 1 - (Prof.span P - j) = j + 1 by omega] at e4
    exact e4
  · rw [show Prof.span P - A + 1 = Prof.span P + 1 - A by omega, ← e1]
    exact hA0

/-- **`LargeAreOccurrences` of the half-turned setting.** -/
theorem largeAreOccurrences_rotate {p w s : ℕ} {f : Lambda} {n₁ n₂ : ℕ} {P₁ : Profile n₁}
    {P₂ : Profile n₂} {S : Setting p w s f P₁ P₂} (h : LargeAreOccurrences S) :
    LargeAreOccurrences S.rotate := by
  intro A B hAB hspan
  have hr := isPosComp_of_reflect_rotate P₂ hAB
  have hB : B ≤ Prof.span P₂ := by
    have := (rows_lt_span P₂.rotate (posComp_b hAB).1).le
    rwa [Domino.span_rotate_eq] at this
  have hA : A ≤ B := hAB.1.le
  obtain ⟨i, hi, h1, h2⟩ := h _ _ hr (by omega)
  refine ⟨S.O₂.r - 1 - i, ?_, ?_, ?_⟩
  · change S.O₂.r - 1 - i < S.O₂.r
    omega
  · change A = Prof.span P₂ - S.O₂.e (S.O₂.r - (S.O₂.r - 1 - i + 1))
    rw [show S.O₂.r - (S.O₂.r - 1 - i + 1) = i by omega, ← h2]
    omega
  · change B = Prof.span P₂ - S.O₂.a (S.O₂.r - (S.O₂.r - 1 - i))
    rw [show S.O₂.r - (S.O₂.r - 1 - i) = i + 1 by omega, ← h1]
    omega

/-- **`LargeExtremes` of the forward reading** of the proper board of the mate. -/
theorem largeExtremes_projOp_of_setting {p w s : ℕ} {f : Lambda} {n₁ n₂ : ℕ} {P₁ : Profile n₁}
    {P₂ : Profile n₂} (S : Setting p w s f P₁ P₂) (hp : 0 < p) (hws : w ≤ s)
    (hocc : LargeAreOccurrences S) :
    LargeExtremes (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
      (compLarge P₂ p w) p w :=
  largeExtremes_projOp P₂ hp (largePosComps_of_onGrid (largeOnGrid_of_occurrences S hws hocc))

/-- **`LargeExtremes` of the turned reading** of the proper board of the mate, from the occurrences
of the half-turned setting. -/
theorem largeExtremes_projOp_antiT_rotate_of_setting {p w s : ℕ} {f : Lambda} {n₁ n₂ : ℕ}
    {P₁ : Profile n₁} {P₂ : Profile n₂} (S : Setting p w s f P₁ P₂) (hp : 0 < p)
    (hws : w ≤ s)
    (hocc : LargeAreOccurrences S) :
    LargeExtremes (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
      (compLarge P₂.rotate p w) p w :=
  largeExtremes_projOp_antiT_rotate P₂ hp
    (largeOnGrid_of_occurrences S.rotate hws (largeAreOccurrences_rotate hocc))

end SkewRestorationClock.Grid
