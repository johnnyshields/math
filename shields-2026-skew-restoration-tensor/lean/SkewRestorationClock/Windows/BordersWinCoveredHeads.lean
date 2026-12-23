/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinCoveredHeads.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Windows.BordersWinMateWindowWords
import SkewRestorationClock.Windows.BordersWinCompositeSupport
import SkewRestorationClock.Windows.BordersWinOccExcursion
import SkewRestorationClock.Compensation.Comp2ComponentWindows

/-!
# The covered heads of the one-cell components of a composite mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`) and the first internal head of «The whole cell» (`lem:cell-blocks`): at a large
interval of span `p + w` the terminal support is contained in the initial support (`lem:admit-test`).

* `hT_of_isPosComp_one`: for a profile `P` whose cells are a translate of `ω ∘ A` and a positive
  component `[a p, (a + 1) p + width]`, `1 ≤ a`, the support inclusion `hT` of
  `terminalInInitial_of_mate_words` holds with no condition on the outer bits beyond the component:
  the shifted outer words form a closed word of span one (`closedWord_of_isPosComp`), so the bits at
  `a` are `(x, y) = (0, 1)` and at `a + 1` are `(1, 0)`.
* `Setting.coveredHeads_of_composite_mate`: with `MateWindowWords` (`hF`, `hL`), every head `j` of
  every one-cell component of a composite mate has `CoveredHeadAt' P₂.cells p w j`
  (`coveredHeadAt_of_mate_words`).
* The instances `m6_coveredHeads`, `p3_coveredHeads`, `q4_coveredHeads`, `n6_coveredHeads`,
  `p4_coveredHeads`, `p4Flip_coveredHeads`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Strip SkewRestorationClock.Cell

variable {n : ℕ} {ω : MarkedInner} {p w : ℕ}

/-- **`hT` for a one-cell component of a composite.** -/
theorem hT_of_isPosComp_one (P : Profile n) (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    {A : Diagram} (hA : IsConnectedSkew A) (hv : ∃ v, ω.compose A = translate v P.cells)
    (hwid : ω.width = w) {a : ℕ} (ha1 : 1 ≤ a) (hal : a + 1 < span A)
    (hc : IsPosComp (profRows P, profCols P) (a * p) ((a + 1) * p + ω.width)) :
    ∀ (ℓ : Label) r, r ≤ w →
      support (wordX P.cells) (wordY P.cells) ℓ (a * p + (p + r)) = 1 →
        support (wordX P.cells) (wordY P.cells) ℓ (a * p + r) = 1 := by
  obtain ⟨v, hv'⟩ := hv
  have hcl := closedWord_of_isPosComp P hω hp hf hA ⟨v, hv'⟩ ha1 (l := 1) one_pos hal hc
  have h0 : wordY A (a + 0) = 1 ∧ wordX A (a + 0) = 0 := hcl.cap_zero
  have h1 : wordY A (a + 1) = 0 ∧ wordX A (a + 1) = 1 := hcl.cap_span
  exact hT_of_composite hω hp hf hA (eq_translate_symm hv') hwid (a := a) (by omega)
    (fun hx => by omega) (fun hy => by omega)

namespace Setting

variable {n₁ n₂ : ℕ} {s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

/-- **`CoveredHeadAt'` at both heads of every one-cell component of a composite mate.** -/
theorem coveredHeads_of_composite_mate (S : Setting p w s f P₁ P₂) (hω : ω.IsLegal)
    (hp : ω.period = p) (hf : 2 ≤ p) {A : Diagram} (hA : IsConnectedSkew A)
    (hv : ∃ v, ω.compose A = translate v P₂.cells) (hwid : ω.width = w) (hs : s = 1 * p + w)
    (hW : ∀ k ≤ S.O₂.r, WindowsAgree p (S.cellOf k) P₂.cells) {i : ℕ} (hi : i < S.O₂.r) :
    ∃ a : ℕ, S.O₂.a (i + 1) = a * p ∧ ∀ j, a ≤ j → j ≤ a + 1 →
      Ribbon.CoveredHeadAt' P₂.cells p w j := by
  have hps : p ≤ s := by have := S.hp; omega
  obtain ⟨a, ha, he, hc, hF, hL⟩ := S.mateWindowWords_of_windows hW hps hi
  refine ⟨a, ha, fun j haj hjl => ?_⟩
  have hb : S.O₂.e i - a * p = 1 * p + w := by omega
  have hspan : Prof.span P₂ = span A * p + ω.width := by
    obtain ⟨v, hv'⟩ := hv
    have hspA := span_compose_nat hω hp hA
    rw [hv', SkewGluing.span_translate, Prof.span_cells] at hspA
    exact hspA
  have hbl := rows_lt_span P₂ (posComp_b hc).1
  have hd1 := cols_pos P₂ (posComp_a hc).1
  have hp0 : 0 < p := by omega
  have ha1 : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with rfl | h
    · simp at hd1
    · exact h
  have hal : a + 1 < span A := by
    by_contra hcon
    have : span A * p ≤ (a + 1) * p := Nat.mul_le_mul_right p (by omega)
    have h2 : (a + 1) * p = a * p + p := by ring
    omega
  have hcw : S.O₂.e i = (a + 1) * p + ω.width := by
    have h2 : (a + 1) * p = a * p + p := by ring
    omega
  have hT := hT_of_isPosComp_one P₂ hω hp hf hA hv hwid ha1 hal (by rw [← hcw]; exact hc)
  have hpP : p ≤ Prof.span P₂ := by omega
  exact coveredHeadAt_of_mate_words P₂ hc hb hpP hF hL hT haj hjl

end Setting


theorem m6_coveredHeads : ∃ S : Setting 4 1 5 (compProfile m6Mate_comp2).schur m6Src m6Mate,
    S.O₂.r = 2 ∧ ∀ i, i < S.O₂.r → ∃ a : ℕ, S.O₂.a (i + 1) = a * 4 ∧
      ∀ j, a ≤ j → j ≤ a + 1 → Ribbon.CoveredHeadAt' m6Mate.cells 4 1 j := by
  obtain ⟨S, hr, hW⟩ := m6_windows_two
  exact ⟨S, hr, fun i hi => S.coveredHeads_of_composite_mate markP4W1_legal markP4W1_period
    (by norm_num) m6_outers.2.1 m6Mate_hv markP4W1_width (by norm_num) hW hi⟩

theorem p3_coveredHeads : ∃ S : Setting 3 1 4 (compProfile p3Mate_comp).schur p3Src p3Mate,
    ∀ i, i < S.O₂.r → ∃ a : ℕ, S.O₂.a (i + 1) = a * 3 ∧
      ∀ j, a ≤ j → j ≤ a + 1 → Ribbon.CoveredHeadAt' p3Mate.cells 3 1 j := by
  obtain ⟨S, hW⟩ := SkewRestorationClock.Windows.p3_windows
  exact ⟨S, fun i hi => S.coveredHeads_of_composite_mate markP3W1_legal markP3W1_period
    (by norm_num) outers_connected.2.2.2.1 p3Mate_hv markP3W1_width (by norm_num) hW hi⟩

theorem q4_coveredHeads : ∃ S : Setting 4 2 6 (compProfile q4Mate_comp).schur q4Src q4Mate,
    ∀ i, i < S.O₂.r → ∃ a : ℕ, S.O₂.a (i + 1) = a * 4 ∧
      ∀ j, a ≤ j → j ≤ a + 1 → Ribbon.CoveredHeadAt' q4Mate.cells 4 2 j := by
  obtain ⟨S, hW⟩ := SkewRestorationClock.Windows.q4_windows
  exact ⟨S, fun i hi => S.coveredHeads_of_composite_mate markP4W2_legal markP4W2_period
    (by norm_num) outers_connected.2.1 q4Mate_hv markP4W2_width (by norm_num) hW hi⟩

theorem n6_coveredHeads : ∃ S : Setting 4 2 6 (compProfile n6Mate_comp2).schur n6Src n6Mate,
    S.O₂.r = 2 ∧ ∀ i, i < S.O₂.r → ∃ a : ℕ, S.O₂.a (i + 1) = a * 4 ∧
      ∀ j, a ≤ j → j ≤ a + 1 → Ribbon.CoveredHeadAt' n6Mate.cells 4 2 j := by
  obtain ⟨S, hr, hW⟩ := SkewRestorationClock.Windows.n6_windows_two
  exact ⟨S, hr, fun i hi => S.coveredHeads_of_composite_mate markP4W2_legal markP4W2_period
    (by norm_num) m6_outers.2.1 n6Mate_hv markP4W2_width (by norm_num) hW hi⟩

theorem p4_coveredHeads : ∃ S : Setting 4 1 5 (compProfile p4Mate_comp).schur p4Src p4Mate,
    ∀ i, i < S.O₂.r → ∃ a : ℕ, S.O₂.a (i + 1) = a * 4 ∧
      ∀ j, a ≤ j → j ≤ a + 1 → Ribbon.CoveredHeadAt' p4Mate.cells 4 1 j := by
  obtain ⟨S, hW⟩ := SkewRestorationClock.Strip.p4_windows
  exact ⟨S, fun i hi => S.coveredHeads_of_composite_mate p4Mark'_legal p4Mark'_period
    (by norm_num) p4OuterM_connected ⟨0, by rw [translate_zero]; exact p4Mate_cells.symm⟩
    p4Mark'_width (by norm_num) hW hi⟩

theorem p4Flip_coveredHeads : ∃ S : Setting 4 1 5 (compProfile p4Src_comp).schur p4Mate p4Src,
    ∀ i, i < S.O₂.r → ∃ a : ℕ, S.O₂.a (i + 1) = a * 4 ∧
      ∀ j, a ≤ j → j ≤ a + 1 → Ribbon.CoveredHeadAt' p4Src.cells 4 1 j := by
  obtain ⟨S, hW⟩ := p4Flip_windows
  exact ⟨S, fun i hi => S.coveredHeads_of_composite_mate p4Mark'_legal p4Mark'_period
    (by norm_num) p4OuterS_connected ⟨0, by rw [translate_zero]; exact p4Src_cells.symm⟩
    p4Mark'_width (by norm_num) hW hi⟩

end SkewRestorationClock.Windows
