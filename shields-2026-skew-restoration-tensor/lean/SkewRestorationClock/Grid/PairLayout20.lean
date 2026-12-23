/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/PairLayout20.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.Pair20Grid
import SkewRestorationClock.Cell.Pair20Schur
import SkewRestorationClock.Strip.WordsGridWitness
import SkewRestorationClock.Grid.LargeOnGridOcc

/-!
# The layout inputs of `lem:private-return` at the `N = 20` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof) at the pair `pairMark ∘ srcOuter`, `pairMark ∘ matOuter`
(`p = 3`, `w = 2`, `M = 6`, span `20`).

The positive components of the mate flags of span at least `3` are the windows of closed heights
`1, ≥ 2, …, ≥ 2, 1`; there are two, `[6, 11]` and `[12, 17]`, the large intervals `(a, l) = (2, 1)`,
`(4, 1)`.  The small component `[3, 5]` (span `w`, the spanning first head) is not large.

* `pair_windows`, `pair_hlarge`: every positive component `[a p, (a + l) p + w]`, `l ≥ 1`, of the
  mate is `pairLarge`;
* `pair_largeAreOccurrences`: `LargeAreOccurrences S` for a `Setting` of the pair whose occurrences
  include every component with the prime `f` (the clause of `pair_setting`);
* `pair_hsrcE`: the source crossing entries at the ends `i p + (w + 1)` of the heads outside the
  forward layout `pairLarge` and its reflection `pairLargeRefl`: the only such heads are `0` and
  `6`; the end `0` is a cut of the source board and of its turn (the outer heights at `0` and
  `M - 1` are `1`), and the end `6` lies beyond the span.  The strip identities are not used.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Cell

/-- The large intervals of the mate of the pair: `(a, l) = (2, 1), (4, 1)`. -/
def pairLarge (a l : ℕ) : Prop := (a = 2 ∨ a = 4) ∧ l = 1

/-- The reflection `(a, l) ↦ (M - a - l, l)` of `pairLarge` (`M = 6`). -/
def pairLargeRefl (a l : ℕ) : Prop := a + l ≤ 6 ∧ pairLarge (6 - a - l) l

theorem heightB_pairMate {k : ℕ} (hk : k ≤ 20) :
    heightB pairMate.cells k = heightB (pairMark.compose matOuter) k := by
  have hc := pairMark_legal.isConnectedSkew_compose matOuter_connected
  rw [pairMate_cells, pairMark', MarkedInner.compose_translate,
    heightB_translate hc _ (by rw [(mat_words).1]; exact hk)]

theorem heightB_pairSrc {k : ℕ} (hk : k ≤ 20) :
    heightB pairSrc.cells k = heightB (pairMark.compose srcOuter) k := by
  have hc := pairMark_legal.isConnectedSkew_compose srcOuter_connected
  rw [pairSrc_cells, pairMark', MarkedInner.compose_translate,
    heightB_translate hc _ (by rw [(src_words).1]; exact hk)]

-- The `Decidable` instance of the nested bounded quantifiers needs a larger synthesis budget.
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The windows of closed heights `1, ≥ 2, …, ≥ 2, 1` of the mate composite of span at least `3`. -/
theorem pair_windows : ∀ a < 20, ∀ b < 20, 1 ≤ a → a < b →
    heightB (pairMark.compose matOuter) (a - 1) = 1 →
    (∀ j, a ≤ j → j < b → 2 ≤ heightB (pairMark.compose matOuter) j) →
    heightB (pairMark.compose matOuter) b = 1 → 3 ≤ b - a →
    (a = 6 ∧ b = 11) ∨ (a = 12 ∧ b = 17) := by
  decide +kernel

/-- A positive component starts at a position `≥ 1`. -/
theorem isPosComp_start_pos {n : ℕ} (P : Profile n) {A B : ℕ}
    (h : IsPosComp (profRows P, profCols P) A B) : 1 ≤ A := by
  by_contra hA
  have hA0 : A = 0 := by omega
  have hBs : B < Prof.span P := rows_lt_span P (posComp_b h).1
  obtain ⟨hlt, -, hpos, -⟩ := h
  have e := hpos 0 (by omega) (by omega)
  have h0c : 0 ∉ profCols P := fun h => by
    have := Windows.cols_pos P h; omega
  rw [zero_add, hAt_eq_heightB P h0c (profRows_zero_notMem _) (by omega), heightB_zero] at e
  omega

/-- **Every positive component `[a p, (a + l) p + w]`, `l ≥ 1`, of the mate is large.** -/
theorem pair_hlarge : ∀ a l, 1 ≤ l →
    IsPosComp (profRows pairMate, profCols pairMate) (a * 3) ((a + l) * 3 + 2) → pairLarge a l := by
  intro a l hl hc
  have hv : ∃ v, pairMate.cells = translate v pairMate.cells :=
    ⟨0, by simp [SkewGluing.translate_zero]⟩
  have hA1 := isPosComp_start_pos pairMate hc
  have hBs : (a + l) * 3 + 2 < Prof.span pairMate := rows_lt_span pairMate (posComp_b hc).1
  have hsp := pairMate_span
  obtain ⟨hlo, hmid, hhi⟩ := heights_of_isPosComp pairMate hv hA1 hBs hc
  rw [heightB_pairMate (by omega)] at hlo hhi
  have hmid' : ∀ j, a * 3 ≤ j → j < (a + l) * 3 + 2 →
      2 ≤ heightB (pairMark.compose matOuter) j := fun j h1 h2 => by
    have := hmid j h1 h2
    rwa [heightB_pairMate (by omega)] at this
  have hw := pair_windows (a * 3) (by omega) ((a + l) * 3 + 2) (by omega) hA1 (by omega) hlo hmid'
    hhi (by omega)
  unfold pairLarge
  omega

/-- **`LargeAreOccurrences` at the pair**, for a `Setting` whose occurrences include every
component of span `5` with the Schur function `f` (the clause of `pair_setting`). -/
theorem pair_largeAreOccurrences
    (S : Windows.Setting 3 2 (11 - 6) (compProfile pairMate_comp1).schur pairSrc pairMate)
    (hmax : ∀ A', IsPosComp (profRows pairMate, profCols pairMate) A' (A' + (11 - 6)) →
      bd toep (window (profRows pairMate) A' (A' + (11 - 6) + 1))
        (window (profCols pairMate) A' (A' + (11 - 6) + 1)) =
          (compProfile pairMate_comp1).schur →
      ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = A') :
    LargeAreOccurrences S := by
  intro A B hc hspan
  have hv : ∃ v, pairMate.cells = translate v pairMate.cells :=
    ⟨0, by simp [SkewGluing.translate_zero]⟩
  have hA1 := isPosComp_start_pos pairMate hc
  have hBs : B < Prof.span pairMate := rows_lt_span pairMate (posComp_b hc).1
  have hsp := pairMate_span
  obtain ⟨hlo, hmid, hhi⟩ := heights_of_isPosComp pairMate hv hA1 hBs hc
  rw [heightB_pairMate (by omega)] at hlo hhi
  have hmid' : ∀ j, A ≤ j → j < B → 2 ≤ heightB (pairMark.compose matOuter) j := fun j h1 h2 => by
    have := hmid j h1 h2
    rwa [heightB_pairMate (by omega)] at this
  have hw := pair_windows A (by omega) B (by omega) hA1 hc.1 hlo hmid' hhi hspan
  rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨i, hi, hia⟩ := hmax 6 pairMate_comp1 (by
      have := compProfile_schur pairMate_comp1
      simpa using this.symm)
    exact ⟨i, hi, hia.symm, by rw [S.O₂.e_eq i hi, hia]⟩
  · obtain ⟨i, hi, hia⟩ := hmax 12 (by simpa using pairMate_comp2) (by
      have h1 := compProfile_schur pairMate_comp2
      have h2 := pairMate_f2
      have h3 : pairF = (compProfile pairMate_comp1).schur := rfl
      rw [h2, h3] at h1
      simpa using h1.symm)
    exact ⟨i, hi, hia.symm, by rw [S.O₂.e_eq i hi, hia]⟩

/-- **The `Setting` of the pair with `LargeAreOccurrences`.** -/
theorem pair_setting_largeAreOccurrences :
    ∃ S : Windows.Setting 3 2 (11 - 6) (compProfile pairMate_comp1).schur pairSrc pairMate,
      LargeAreOccurrences S := by
  obtain ⟨S, -, hmax⟩ := pair_setting_unconditional
  exact ⟨S, pair_largeAreOccurrences S hmax⟩

/-- **`SourceCrossZero` at the ends of the heads free in both layouts of the pair.** -/
theorem pair_hsrcE : ∀ i ≤ 6,
    ¬ ((∃ a l, pairLarge a l ∧ a ≤ i ∧ i ≤ a + l) ∨
      (∃ a l, pairLargeRefl a l ∧ a ≤ i ∧ i ≤ a + l)) →
    SourceCrossZero (projOp (Prof.span pairSrc) (Prof.properPaddedInverse pairSrc) jtSeries)
      (projOp (Prof.span pairSrc) (antiT (Prof.properPaddedInverse pairSrc)) jtSeries)
      (i * 3 + (2 + 1)) 3 := by
  intro i hi hnc
  have hi06 : i = 0 ∨ i = 6 := by
    by_contra hno
    apply hnc
    by_cases h1 : i = 1
    · right
      exact ⟨1, 1, ⟨by norm_num, Or.inr rfl, rfl⟩, by omega, by omega⟩
    · left
      by_cases h2 : i ≤ 3
      · exact ⟨2, 1, ⟨Or.inl rfl, rfl⟩, by omega, by omega⟩
      · exact ⟨4, 1, ⟨Or.inr rfl, rfl⟩, by omega, by omega⟩
  have hsp := pairSrc_span
  have hc := pairMark_legal.isConnectedSkew_compose srcOuter_connected
  rcases hi06 with rfl | rfl
  · have hcut : IsCut (Prof.properPaddedInverse pairSrc) 3 := by
      refine isCut_properPadded_generic pairSrc (by norm_num) (by omega) ?_
      rw [heightB_pairSrc (by norm_num), heightB_eq hc (by rw [(src_words).1]; norm_num)]
      decide +kernel
    have hcut' : IsCut (antiT (Prof.properPaddedInverse pairSrc)) 3 := by
      refine Ribbon.isCut_antiT_of _ (by omega) ?_
      have e : Prof.span pairSrc + 1 - 3 = 18 := by omega
      rw [e]
      refine isCut_properPadded_generic pairSrc (by norm_num) (by omega) ?_
      rw [heightB_pairSrc (by norm_num), heightB_eq hc (by rw [(src_words).1]; norm_num)]
      decide +kernel
    intro a b ha hb _
    exact ⟨cutAt_projOp_of_isCut _ jtSeries hcut a b (by simpa using ha) hb,
      cutAt_projOp_of_isCut _ jtSeries hcut' a b (by simpa using ha) hb⟩
  · intro a b _ hb _
    have h2 : (b : ℕ) < Prof.span pairSrc + 1 := b.2
    omega

end SkewRestorationClock.Grid
