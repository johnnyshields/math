/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Probes.W0Reading
import SkewRestorationClock.Probes.Q4Setting
import SkewRestorationClock.Strip.WordsLargeSource
import SkewRestorationClock.Grid.SettingOfComponent

/-!
# The `Setting` of the width-zero pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows» (`lem:windows`), at
`w = 0`.

For profiles `P₁`, `P₂` with `cellProfile w0S = ⟨n₁, P₁⟩` and `cellProfile w0B = ⟨n₂, P₂⟩` (the source and the mate of
the width-zero pair) this builds `Windows.Setting 2 0 (4 - 2)` for the prime of the component `[2, 4]` of the mate
(`w0_setting`): the equal Schur functions (`w0_schur`), the flags (`w0_cols2`, `w0_rows2`), the source condition `hsrc`
from `LargeHeights`, the single occurrence (`w0_setting_facts`), `hocc` and the chart of the occurrence cell.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Grid SkewRestorationClock.Cell PowerSeries

theorem w0_S_connected : IsConnectedSkew w0S :=
  w0Mark_legal.isConnectedSkew_compose w0_facts.2.1

theorem cellSchur_of_hv {n : ℕ} {P : Profile n} {B : Diagram} (h : ∃ v, B = translate v P.cells) :
    cellSchur B = P.schur := by
  obtain ⟨v, rfl⟩ := h
  rw [cellSchur_translate, cellSchur_cells]

section Abstract

variable {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂}
  (h₁ : cellProfile w0S = ⟨n₁, P₁⟩) (h₂ : cellProfile w0B = ⟨n₂, P₂⟩)

include h₂ in
theorem w0_span2 : Prof.span P₂ = 8 := by
  have := span_cellProfile w0_B_connected
  rw [h₂] at this
  rw [this]; exact w0_facts.2.2.2.2.1

include h₁ in
theorem w0_span1 : Prof.span P₁ = 8 := by
  have := span_cellProfile w0_S_connected
  rw [h₁] at this
  rw [this]; exact w0_facts.2.2.2.2.2.2.1

include h₂ in
theorem w0_hv2 : ∃ v, w0B = translate v P₂.cells := by
  obtain ⟨v, hv⟩ := w0_B_connected.exists_translate_cells
  rw [h₂] at hv
  exact ⟨v, hv⟩

include h₁ in
theorem w0_hv1 : ∃ v, w0S = translate v P₁.cells := by
  obtain ⟨v, hv⟩ := w0_S_connected.exists_translate_cells
  rw [h₁] at hv
  exact ⟨v, hv⟩

include h₁ h₂ in
theorem w0_schur : P₁.schur = P₂.schur := by
  have e1 := cellSchur_of_hv (w0_hv1 h₁)
  have e2 := cellSchur_of_hv (w0_hv2 h₂)
  rw [← e1, ← e2]
  exact cellSchur_compose_eq w0Mark_legal w0_facts.2.1 w0_facts.1 q4_outer_cellSchur

include h₁ h₂ in
theorem w0_xi : P₁.xi 0 = P₂.xi 0 := by
  have a1 := w0_span1 h₁
  have a2 := w0_span2 h₂
  have p1 := P₁.xi_pos 0
  have p2 := P₂.xi_pos 0
  unfold Prof.span at a1 a2
  omega

/-- The proper columns of the profile of a connected board are the positions `y ≥ 1` of `wordY = 1`. -/
theorem profCols_eq_of_words {B : Diagram} (hB : IsConnectedSkew B) {n : ℕ} {P : Profile n}
    (h : cellProfile B = ⟨n, P⟩) {N : ℕ} (hs : span B = N) (T : Finset ℕ)
    (key : ∀ y, y < N → 1 ≤ y → (wordY B y = 1 ↔ y ∈ T)) (hT : ∀ y ∈ T, 1 ≤ y ∧ y < N) :
    profCols P = T := by
  have hsp : Prof.span P = N := by
    have := span_cellProfile hB
    rw [h] at this
    rw [this]; exact hs
  ext y
  by_cases hy : y < N
  · by_cases hy0 : y = 0
    · subst hy0
      constructor
      · intro hh; have := Windows.cols_pos _ hh; omega
      · intro hh; have := hT 0 hh; omega
    · rw [mem_profCols_iff_word _ (by omega), (words_of_cellProfile hB h y).2]
      exact key y hy (by omega)
  · constructor
    · intro hh; have := Windows.cols_lt_span _ hh; omega
    · intro hh; have := hT y hh; omega

/-- The proper rows of the profile of a connected board are the positions `1 ≤ y < N` of `wordX = 1`. -/
theorem profRows_eq_of_words {B : Diagram} (hB : IsConnectedSkew B) {n : ℕ} {P : Profile n}
    (h : cellProfile B = ⟨n, P⟩) {N : ℕ} (hs : span B = N) (T : Finset ℕ)
    (key : ∀ y, y < N → 1 ≤ y → (wordX B y = 1 ↔ y ∈ T)) (hT : ∀ y ∈ T, 1 ≤ y ∧ y < N) :
    profRows P = T := by
  have hsp : Prof.span P = N := by
    have := span_cellProfile hB
    rw [h] at this
    rw [this]; exact hs
  ext y
  by_cases hy : y < N
  · by_cases hy0 : y = 0
    · subst hy0
      constructor
      · intro hh; exact absurd hh (profRows_zero_notMem _)
      · intro hh; have := hT 0 hh; omega
    · rw [mem_profRows_iff_word _ (by omega) (by omega), (words_of_cellProfile hB h y).1]
      exact key y hy (by omega)
  · constructor
    · intro hh; have := Windows.rows_lt_span _ hh; omega
    · intro hh; have := hT y hh; omega

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem w0_keys :
    (∀ y, y < 8 → 1 ≤ y → (wordY w0B y = 1 ↔ y ∈ ({2} : Finset ℕ))) ∧
    (∀ y, y < 8 → 1 ≤ y → (wordX w0B y = 1 ↔ y ∈ ({4} : Finset ℕ))) ∧
    (∀ y, y < 8 → 1 ≤ y → (wordY w0S y = 1 ↔ y ∈ ({4} : Finset ℕ))) ∧
    (∀ y, y < 8 → 1 ≤ y → (wordX w0S y = 1 ↔ y ∈ ({6} : Finset ℕ))) := by
  decide +kernel

include h₂ in
theorem w0_cols2 : profCols P₂ = {2} :=
  profCols_eq_of_words w0_B_connected h₂ w0_facts.2.2.2.2.1 _ w0_keys.1 (by decide)

include h₂ in
theorem w0_rows2 : profRows P₂ = {4} :=
  profRows_eq_of_words w0_B_connected h₂ w0_facts.2.2.2.2.1 _ w0_keys.2.1 (by decide)

include h₁ in
theorem w0_cols1 : profCols P₁ = {4} :=
  profCols_eq_of_words w0_S_connected h₁ w0_facts.2.2.2.2.2.2.1 _ w0_keys.2.2.1 (by decide)

include h₁ in
theorem w0_rows1 : profRows P₁ = {6} :=
  profRows_eq_of_words w0_S_connected h₁ w0_facts.2.2.2.2.2.2.1 _ w0_keys.2.2.2 (by decide)

include h₂ in
theorem w0_n2 : n₂ = 1 := by
  have := profCols_card P₂
  rw [w0_cols2 h₂] at this
  simpa using this.symm

include h₁ in
theorem w0_n1 : n₁ = 1 := by
  have := profCols_card P₁
  rw [w0_cols1 h₁] at this
  simpa using this.symm

include h₂ in
theorem w0_comp2 : IsPosComp (profRows P₂, profCols P₂) 2 4 := by
  rw [w0_rows2 h₂, w0_cols2 h₂, isPosComp_iff_bdd]; decide +kernel

set_option synthInstance.maxSize 16384 in
set_option synthInstance.maxHeartbeats 3200000 in
theorem w0_largeKey : LargeKey w0S 2 0 8 := by decide +kernel

include h₁ h₂ in
/-- **The `Setting` of the width-zero pair**: `p = 2`, `w = 0`, span `2`, prime of the component `[2, 4]` of the mate. -/
theorem w0_setting :
    ∃ S : Windows.Setting 2 0 (4 - 2) (compProfile (w0_comp2 h₂)).schur P₁ P₂,
      (∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = 2) ∧
      ∀ A', IsPosComp (profRows P₂, profCols P₂) A' (A' + (4 - 2)) →
        bd toep (window (profRows P₂) A' (A' + (4 - 2) + 1))
          (window (profCols P₂) A' (A' + (4 - 2) + 1)) = (compProfile (w0_comp2 h₂)).schur →
        ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = A' :=
  by
  have e1 := w0_n1 h₁
  have e2 := w0_n2 h₂
  subst e1 e2
  exact Grid.setting_of_component (by norm_num) (w0_schur h₁ h₂)
    (properDet_eq_of_schur_eq (w0_schur h₁ h₂) (w0_xi h₁ h₂)) (w0_comp2 h₂) (by norm_num)
    (by norm_num)
    (fun O j hj => hsrc_of_largeHeights (w := 0) (M := 4) w0Mark_legal w0Mark_period w0Mark_width
      (by norm_num) w0_facts.2.1 w0_facts.2.2.2.1 (w0_hv1 h₁)
      (by rw [w0_span1 h₁]; exact largeHeights_of_key w0_largeKey) (by norm_num) (by norm_num) O j hj)

set_option synthInstance.maxSize 16384 in
set_option synthInstance.maxHeartbeats 3200000 in
theorem w0_classify_heights :
    ∀ a < 8, ∀ b < 8, 1 ≤ a → a < b → 2 ≤ b - a → heightB w0B (a - 1) = 1 →
      (∀ j < 8, a ≤ j → j < b → 2 ≤ heightB w0B j) → heightB w0B b = 1 → a = 2 ∧ b = 4 := by
  decide +kernel

include h₂ in
theorem w0_classify {A B : ℕ} (hc : IsPosComp (profRows P₂, profCols P₂) A B) (hspan : 2 ≤ B - A) :
    A = 2 ∧ B = 4 := by
  have hA : 1 ≤ A := cols_pos _ (posComp_a hc).1
  have hB : B < Prof.span P₂ := rows_lt_span _ (posComp_b hc).1
  obtain ⟨h0, hpos, hend⟩ := heights_of_isPosComp P₂ (B := w0B) (w0_hv2 h₂) hA hB hc
  have hs := w0_span2 h₂
  exact w0_classify_heights A (by omega) B (by omega) hA hc.1 hspan h0
    (fun j hj hAj hjB => hpos j hAj hjB) hend

include h₂ in
/-- The occurrence list of the width-zero `Setting`: one occurrence, at `2`. -/
theorem w0_setting_facts {f : Lambda} (S : Windows.Setting 2 0 (4 - 2) f P₁ P₂)
    (h : ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = 2) : S.O₂.r = 1 ∧ S.O₂.a 1 = 2 := by
  have hs : ∀ k, 1 ≤ k → k ≤ S.O₂.r → S.O₂.a k = 2 := by
    intro k hk1 hk2
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    have hc := S.O₂.flags.comp i (by omega)
    rw [S.O₂.e_eq i (by omega)] at hc
    exact (w0_classify h₂ hc (by omega)).1
  obtain ⟨i0, hi0, -⟩ := h
  have hr1 : 1 ≤ S.O₂.r := by omega
  have hr : S.O₂.r = 1 := by
    by_contra hne
    have l := S.O₂.flags.a_lt (i := 1) (j := 2) (by omega) (by omega)
    have h1 := hs 1 le_rfl hr1
    have h2 := hs 2 (by omega) (by omega)
    omega
  exact ⟨hr, hs 1 le_rfl hr1⟩

include h₂ in
theorem w0_hocc {f : Lambda} (S : Windows.Setting 2 0 (4 - 2) f P₁ P₂)
    (hr : S.O₂.r = 1) (h1 : S.O₂.a 1 = 2) : LargeAreOccurrences S := by
  intro A B hc hspan
  have he0 := S.O₂.e_eq 0 (by omega)
  simp only [zero_add] at he0
  obtain ⟨rfl, rfl⟩ := w0_classify h₂ hc (by omega)
  exact ⟨0, by omega, h1.symm, by omega⟩

include h₂ in
/-- **The occurrence cell is the composite of the child**: `hchart`. -/
theorem w0_chart {f : Lambda} (S : Windows.Setting 2 0 (4 - 2) f P₁ P₂)
    (hr : S.O₂.r = 1) (h1 : S.O₂.a 1 = 2) :
    ∀ i, i < 1 → ∃ v, S.cellOf (i + 1) = translate v (w0Mark.compose cellD) := by
  intro i hi
  obtain rfl : i = 0 := by omega
  have hir : 0 < S.O₂.r := by omega
  have hC := w0Mark_legal.isConnectedSkew_compose cellD_connected
  have hcell : S.cellOf (0 + 1) = (compProfile (S.O₂.flags.comp 0 hir)).cells := by
    simp only [Windows.Setting.cellOf, dif_pos hir]
  have hK' : IsConnectedSkew (S.cellOf (0 + 1)) := by
    rw [hcell]; exact Profile.isConnectedSkew_cells _
  have hsK : span (w0Mark.compose cellD) = 2 + 0 := by
    rw [Strip.span_compose_nat w0Mark_legal w0Mark_period cellD_connected, cellD_span, w0Mark_width]
  have hsK' : span (S.cellOf (0 + 1)) = 2 + 0 := by
    have := S.span_cellOf (0 + 1) (by omega)
    rw [if_neg (by omega)] at this
    rw [this]
  obtain ⟨-, -, -, -, -, -, -, hw, -⟩ := w0_facts
  have hw' : ∀ k, 1 ≤ k → k < 2 + 0 →
      wordX (w0Mark.compose cellD) k = wordX (S.cellOf (0 + 1)) k ∧
        wordY (w0Mark.compose cellD) k = wordY (S.cellOf (0 + 1)) k := by
    intro k hk1 hk
    obtain ⟨c1, c2⟩ := S.words_cellOf_eq hir hk1 (by omega : k ≤ 4 - 2)
    obtain ⟨d1, d2⟩ := words_of_cellProfile w0_B_connected h₂ (S.O₂.a (0 + 1) + k)
    rw [h1] at c1 c2 d1 d2
    obtain ⟨m1, m2⟩ := hw k (by omega)
    exact ⟨m1.symm.trans (d1.symm.trans c1.symm), m2.symm.trans (d2.symm.trans c2.symm)⟩
  obtain ⟨v, hv⟩ := eq_translate_of_window_words hC hK' (p := 2) (w := 0) (by norm_num) hsK hsK'
    (fun k hk1 hk => hw' k hk1 (by omega)) (fun k hk1 hk => hw' k (by omega) hk)
  exact ⟨v, hv⟩

end Abstract

end SkewRestorationClock.Probes
