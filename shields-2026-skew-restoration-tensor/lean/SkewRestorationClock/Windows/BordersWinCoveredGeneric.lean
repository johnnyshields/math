/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinCoveredGeneric.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Windows.BordersWinL2CoveredP
import SkewRestorationClock.Windows.BordersWinCompBounds
import SkewRestorationClock.Windows.BordersWinMateWindowWords
import SkewRestorationClock.Windows.BordersWinSchurPos

/-!
# `CoveredHeadAtP` for the matched components with `l ≥ 2` of any `Setting`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`, first paragraph): a large component of span `l p + w`, `l ≥ 2`, of the mate has a
source component of the same function with a proper chart of area less than that of the source.

`card_comp_lt`: a positive component `[a, b]` of the proper flags of a profile has fewer cells than
the profile.

`coveredHeadAtP_of_setting`: for a `Setting` whose source is a composite over a proper legal chart,
with `s = l p + w`, `2 ≤ l`, the window agreement `hW` of the mate, a mate occurrence `i` and a
source occurrence `k` that opens on the pitch grid, every head `j ∈ [a, a + l]` of the mate
component is a `CoveredHeadAtP` head (the `l ≥ 2` clause), with the chart of the source component
from `exists_proper_composite_comp'`, equal Schur functions from `cellSchur_comp_occ_eq` and the
area from `card_comp_lt`.

The hypothesis `hW` (`WindowsAgree` for every large interval of the mate) is the conclusion of
`lem:windows`; `windows_of_ends` obtains it from `ParentCuts` and `SourceEnds`.  `ParentCuts` (the
cuts of the mate at `p` and `span + 1 - p`) is the paper's hypothesis that the profile of the mate
is that of a composition with a row strip; it is not derivable from the flags of an arbitrary mate,
so it stays a named input here.  The source occurrence is assumed to open on the pitch grid
(`S.O₁.a (k + 1) = a₁ * p`); the mate's grid opening is proved (`opens_on_grid`).

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock

/-- **A positive component has fewer cells than its profile.** -/
theorem card_comp_lt {n : ℕ} (P : Profile n) {a b : ℕ}
    (h : IsPosComp (profRows P, profCols P) a b) (hb : b < Prof.span P) :
    (compProfile h).cells.card < P.cells.card := by
  have hPc := P.isConnectedSkew_cells
  have hYc := isConnectedSkew_compProfile h
  have hsY : span (compProfile h).cells = b - a := by
    rw [Prof.span_cells]; exact span_compProfile h
  have hsP : span P.cells = Prof.span P := Prof.span_cells
  have cw := closedWord_wordX_wordY hPc
  have hab : a < b := h.1
  have hY : ((compProfile h).cells.card : ℤ) = ∑ k ∈ Finset.range (b - a),
      (heightB P.cells (a + k) - 1) := by
    rw [card_eq_sum_heightB hYc, hsY]
    refine Finset.sum_congr rfl fun k hk => ?_
    exact Cell.heightB_compProfile P h hb (Finset.mem_range.mp hk)
  have hP : (P.cells.card : ℤ) = ∑ k ∈ Finset.range (Prof.span P), heightB P.cells k := by
    rw [card_eq_sum_heightB hPc, hsP]
  have hsub : ∑ k ∈ Finset.range (b - a), heightB P.cells (a + k) ≤
      ∑ k ∈ Finset.range (Prof.span P), heightB P.cells k := by
    rw [← Finset.sum_Ico_eq_sum_range (fun x => heightB P.cells x) a b]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => by
        have := Finset.mem_Ico.1 hx
        exact Finset.mem_range.2 (by omega))
      (fun x hx _ => (cw.height_pos x (by rw [← hsP] at *; exact Finset.mem_range.1 hx)).le)
  have hsum : ∑ k ∈ Finset.range (b - a), (heightB P.cells (a + k) - 1) =
      ∑ k ∈ Finset.range (b - a), heightB P.cells (a + k) - ((b - a : ℕ) : ℤ) := by
    rw [Finset.sum_sub_distrib]; simp
  have : ((compProfile h).cells.card : ℤ) < (P.cells.card : ℤ) := by
    rw [hY, hP, hsum]; omega
  exact_mod_cast this

/-- **`CoveredHeadAtP` at the heads of a matched component with `l ≥ 2`, for any `Setting`.** -/
theorem coveredHeadAtP_of_setting {n₁ n₂ p w s : ℕ} {f : Lambda} {P₁ : Profile n₁}
    {P₂ : Profile n₂} (S : Setting p w s f P₁ P₂) {ω : MarkedInner} {A : Diagram} {v : ℤ × ℤ}
    (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hA : IsConnectedSkew A)
    (hχ : (Chart.mk A ω).IsProperLegal) (hcells : P₁.cells = translate v (ω.compose A))
    {l : ℕ} (hl : 2 ≤ l) (hs : s = l * p + w) (hwid : ω.width = w)
    (hW : ∀ k ≤ S.O₂.r, WindowsAgree p (S.cellOf k) P₂.cells) {i k a₁ : ℕ} (hi : i < S.O₂.r)
    (hk : k < S.O₁.r) (ha₁ : S.O₁.a (k + 1) = a₁ * p) :
    ∃ a : ℕ, S.O₂.a (i + 1) = a * p ∧ ∀ j, a ≤ j → j ≤ a + l →
      CoveredHeadAtP (Chart.mk A ω).parent.card ω.E P₂.cells p w j := by
  have hps : p ≤ s := by
    have : p ≤ l * p := Nat.le_mul_of_pos_left p (by omega)
    omega
  obtain ⟨a, ha, he, hcomp, -⟩ := S.mateWindowWords_of_windows hW hps hi
  refine ⟨a, ha, fun j haj hjl => ?_⟩
  have hc := S.O₂.flags.comp i hi
  have hb : S.O₂.e i - a * p = l * p + w := by omega
  -- the matched component of the mate
  have hcell : S.cellOf (i + 1) = (compProfile hc).cells := by
    simp only [Setting.cellOf, hi, dite_true]
  have hcong : (compProfile hc).cells = (compProfile hcomp).cells :=
    compProfile_cells_congr hc ha rfl hcomp
  have hWA : WindowsAgree p (compProfile hc).cells P₂.cells := by
    have := hW (i + 1) (by omega)
    rwa [hcell] at this
  have hbspan : S.O₂.e i < Prof.span P₂ := rows_lt_span P₂ (posComp_b hc).1
  -- the source component and its chart
  have hc₁ := S.O₁.flags.comp k hk
  have he₁ : S.O₁.e k = (a₁ + l) * p + ω.width := by
    have := S.O₁.e_eq k hk
    have h2 : (a₁ + l) * p = a₁ * p + l * p := by ring
    omega
  obtain ⟨D, u, hD, hu⟩ := exists_proper_composite_comp' P₁ hω hp hf hA hχ hcells hl hc₁ ha₁ he₁
  have hFc : IsConnectedSkew (Chart.mk D ω).parent := by
    have := isConnectedSkew_compProfile hc₁
    rw [hu] at this
    exact (isConnectedSkew_translate_iff u).mp this
  have hb₁ : S.O₁.e k < Prof.span P₁ := rows_lt_span P₁ (posComp_b hc₁).1
  have hspan₁ := span_profile_composite P₁ hω hp hA hcells
  refine ⟨(compProfile hc).cells, a, l, haj, hjl, by omega, isConnectedSkew_compProfile _, ?_, hWA,
    ?_, Or.inr ⟨hl, (Chart.mk D ω).parent, Chart.mk D ω, hD,
      ⟨0, SkewGluing.translate_zero.symm⟩, ?_, ?_⟩⟩
  · rw [Prof.span_cells]; exact (span_compProfile hc).trans (by omega)
  · rw [hcong]
    exact headSupp_covered_eq P₂ hcomp (by rw [he]; omega) haj hjl
  · have hcard : (Chart.mk D ω).parent.card = (compProfile hc₁).cells.card := by
      rw [hu, card_translate]
    have hlt := card_comp_lt P₁ hc₁ hb₁
    have hpc : (Chart.mk A ω).parent.card = P₁.cells.card := by
      have : (Chart.mk A ω).parent = ω.compose A := rfl
      obtain ⟨t, ht⟩ : ∃ t, P₁.cells = translate t (Chart.mk A ω).parent := ⟨v, hcells⟩
      rw [ht, card_translate]
    rw [hcard, hpc]
    exact hlt
  · have := cellSchur_comp_occ_eq S.O₂ S.O₁ hi hk
    calc cellSchur (compProfile hc).cells = cellSchur (compProfile hc₁).cells := this
      _ = cellSchur (translate u (Chart.mk D ω).parent) := by rw [hu]
      _ = cellSchur (Chart.mk D ω).parent := cellSchur_translate _ _

/-- The only positive component of span `8` of `l2Src` starts at `6`. -/
theorem l2Src_span8 (a : ℕ) (h : IsPosComp (profRows l2Src, profCols l2Src) a (a + 8)) : a = 6 := by
  have hb := rows_lt_span l2Src (posComp_b h).1
  rw [l2Src_span] at hb
  rw [l2Src_rows, l2Src_cols, Cell.isPosComp_iff_bdd] at h
  have key : ∀ a < 17, (a < a + 8 ∧ hAt (({2, 3, 5, 8, 9, 11, 12, 14, 15} : Finset ℕ),
      ({1, 3, 4, 6, 7, 9, 10, 12, 15} : Finset ℕ)) a = 0 ∧
      (∀ j < a + 8, a ≤ j → 0 < hAt (({2, 3, 5, 8, 9, 11, 12, 14, 15} : Finset ℕ),
        ({1, 3, 4, 6, 7, 9, 10, 12, 15} : Finset ℕ)) (j + 1)) ∧
      hAt (({2, 3, 5, 8, 9, 11, 12, 14, 15} : Finset ℕ),
        ({1, 3, 4, 6, 7, 9, 10, 12, 15} : Finset ℕ)) (a + 8 + 1) = 0) → a = 6 := by
    decide +kernel
  exact key a (by omega) h

/-- **The generic producer at the `l = 2` pair**: the hypotheses of `coveredHeadAtP_of_setting` are
met by the `Setting` of the pair, whatever the mate and source occurrences. -/
theorem l2_coveredHeadsP_of_setting :
    ∃ S : Setting 3 2 8 (compProfile l2Mate_comp).schur l2Src l2Mate,
      ∃ a : ℕ, S.O₂.a (0 + 1) = a * 3 ∧ ∀ j, a ≤ j → j ≤ a + 2 →
        CoveredHeadAtP (Chart.mk l2OuterS pairMark).parent.card pairMark.E l2Mate.cells 3 2 j := by
  obtain ⟨S, hW⟩ := l2_windows
  obtain ⟨v, hv⟩ := exists_translate_of_normalize_eq l2Src_composite
  have hk : 0 < S.O₁.r := S.O₁.r_pos
  have hi : 0 < S.O₂.r := S.O₂.r_pos
  have hc₁ := S.O₁.flags.comp 0 hk
  have he₁ := S.O₁.e_eq 0 hk
  have h8 : IsPosComp (profRows l2Src, profCols l2Src) (S.O₁.a (0 + 1)) (S.O₁.a (0 + 1) + 8) := by
    have := hc₁
    rw [he₁] at this
    simpa using this
  have ha₁ : S.O₁.a (0 + 1) = 2 * 3 := l2Src_span8 _ h8
  exact ⟨S, coveredHeadAtP_of_setting S (ω := pairMark) (A := l2OuterS) pairMark_legal
    pairMark_period (by norm_num) l2OuterS_connected l2ChartS_proper.1 hv (l := 2) (by norm_num)
    (by norm_num) pairMark_width hW hi hk ha₁⟩

end SkewRestorationClock.Windows
