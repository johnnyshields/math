/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.PairLayout20
import SkewRestorationClock.Grid.RotateSetting

/-!
# The layouts of the two readings at the `N = 20` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof): "the components of span at least `p` are the large ones, on the
intervals `[a p, (a + l) p + w]`", for both readings of the proper board of the mate of the pair.

* `LargeExtremes.pos`: a nonzero entry of reach at least `p` lies in an interval with `l ≥ 1`;
* `pair_hlayP`: `LargeExtremes` of `projOp` of the proper board of `pairMate` with the intervals
  `pairLarge`;
* `pair_hlayM`: `LargeExtremes` of the turned reading with the reflected intervals
  `pairLargeRefl`.

Both are unconditional: the `Setting` of the pair and the maximality of its occurrences come from
`pair_setting`, and `LargeAreOccurrences` from the heights of the mate (`pair_windows`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows SkewRestorationClock.Cell

/-- A nonzero entry of reach at least `p` lies in an interval with `l ≥ 1` (when `w < p`). -/
theorem LargeExtremes.pos {m : ℕ} {Q : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {large : ℕ → ℕ → Prop} {p w : ℕ} (hw : w < p) (h : LargeExtremes Q large p w) :
    LargeExtremes Q (fun a l => large a l ∧ 1 ≤ l) p w := by
  intro a₀ b₀ hne hreach
  obtain ⟨a, l, hl, h1, h2⟩ := h a₀ b₀ hne hreach
  refine ⟨a, l, ⟨hl, ?_⟩, h1, h2⟩
  by_contra hno
  have hl0 : l = 0 := by omega
  subst hl0
  simp only [add_zero] at h2
  omega

/-- **`hlayP` at the pair.** -/
theorem pair_hlayP :
    LargeExtremes (projOp (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries)
      pairLarge 3 2 := by
  obtain ⟨S, hocc⟩ := pair_setting_largeAreOccurrences
  have h := (largeExtremes_projOp_of_setting S (by norm_num) (by norm_num) hocc).pos (by norm_num)
  intro a₀ b₀ hne hreach
  obtain ⟨a, l, ⟨hc, hl⟩, h1, h2⟩ := h a₀ b₀ hne hreach
  exact ⟨a, l, pair_hlarge a l hl hc, h1, h2⟩

/-- **`hlayM` at the pair**: the turned reading, with the reflected intervals. -/
theorem pair_hlayM :
    LargeExtremes (projOp (Prof.span pairMate)
      (antiT (Prof.properPaddedInverse pairMate)) jtSeries) pairLargeRefl 3 2 := by
  obtain ⟨S, hocc⟩ := pair_setting_largeAreOccurrences
  have h := (largeExtremes_projOp_antiT_rotate_of_setting S (by norm_num) (by norm_num)
    hocc).pos (by norm_num)
  intro a₀ b₀ hne hreach
  obtain ⟨a, l, ⟨hc, hl⟩, h1, h2⟩ := h a₀ b₀ hne hreach
  refine ⟨a, l, ?_, h1, h2⟩
  have hr := isPosComp_of_reflect_rotate pairMate hc
  have hB : (a + l) * 3 + 2 < Prof.span pairMate := by
    have := (rows_lt_span pairMate.rotate (posComp_b hc).1)
    rwa [Domino.span_rotate_eq] at this
  have hsp := pairMate_span
  have hal : a + l ≤ 6 := by omega
  refine ⟨hal, pair_hlarge (6 - a - l) l hl ?_⟩
  have e1 : Prof.span pairMate - ((a + l) * 3 + 2) = (6 - a - l) * 3 := by
    obtain ⟨c, hc'⟩ : ∃ c, 6 = a + l + c := ⟨6 - (a + l), by omega⟩
    rw [hsp, hc', show a + l + c - a - l = c by omega]
    have : (a + l + c) * 3 = (a + l) * 3 + c * 3 := by ring
    omega
  have e2 : Prof.span pairMate - a * 3 = ((6 - a - l) + l) * 3 + 2 := by
    obtain ⟨c, hc'⟩ : ∃ c, 6 = a + l + c := ⟨6 - (a + l), by omega⟩
    rw [hsp, hc', show a + l + c - a - l = c by omega]
    have : (a + l + c) * 3 = a * 3 + (c + l) * 3 := by ring
    omega
  rw [e1, e2] at hr
  exact hr

end SkewRestorationClock.Grid
