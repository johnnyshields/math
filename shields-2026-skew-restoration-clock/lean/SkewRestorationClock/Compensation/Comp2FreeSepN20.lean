/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2FreeSepHead
import SkewRestorationClock.Grid.ChartSourceWitness20
import SkewRestorationClock.Probes.N20Setting

/-!
# `eq:normal-border` at the head `a = t` of the `N = 20` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, the case `a = t`).

The chart source `pairSrc = pairMark' ∘ srcOuter` (`p = 3`, `w = 2`) and the mate `pairMate` have
the two large components `[6, 11]`, `[12, 17]` of span `s = 5 = p + w`, so `t = 1`, and the first
maximum opens at `b = 6 = (t + 1) p`.  The head `J_1 = [3, 5]` is free and `a = t = 1`:
`m = a p + w = 5 = s`.
`n20_border_ends_head` instantiates `border_small_ends_head` there, with every hypothesis proved.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Grid SkewRestorationClock.Cell SkewRestorationClock.Probes PowerSeries

theorem n20_largeHeights_src : LargeHeights (pairMark'.compose srcOuter) 3 2 20 :=
  largeHeights_of_key (by decide +kernel)

theorem n20_border_ends_head :
    ∃ (f : Lambda) (S : Setting 3 2 5 f pairSrc pairMate) (i : ℕ) (DL DR : Diagram),
      i ≤ S.O₁.r ∧ IsConnectedSkew DL ∧ IsConnectedSkew DR ∧
      (i = 0 ∧ DL = srcOuter ∨ ∃ (k : ℕ) (hk : k < S.O₁.r), i = k + 1 ∧ ∃ u : ℤ × ℤ,
        (compProfile (S.O₁.flags.comp k hk)).cells = translate u (pairMark'.compose DL)) ∧
      (i = S.O₁.r ∧ DR = srcOuter ∨ ∃ (k : ℕ) (hk : k < S.O₁.r), i = k ∧ ∃ u : ℤ × ℤ,
        (compProfile (S.O₁.flags.comp k hk)).cells = translate u (pairMark'.compose DR)) ∧
      ∃ AK : Diagram, IsConnectedSkew AK ∧
      SmallSeries f (1 * 3 + 2)
        (unitU (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries *
            diagU (pairMark'.rotate.compose (rotate AK)) -
          diagU (pairMark'.compose DL) * diagU (pairMark'.rotate.compose (rotate DR))) := by
  obtain ⟨S, hocc⟩ := Grid.pair_setting_largeAreOccurrences
  obtain ⟨hr, h1, -⟩ := Probes.pr_occ S hocc
  have hws : (11 - 6 : ℕ) = 1 * 3 + pairMark'.width := by rw [pairMark'_width]
  have hocc₁ : ∀ (k : ℕ) (hk : k < S.O₁.r), ∃ (Dk : Diagram) (u : ℤ × ℤ), IsConnectedSkew Dk ∧
      (compProfile (S.O₁.flags.comp k hk)).cells = translate u (pairMark'.compose Dk) := by
    intro k hk
    obtain ⟨D, hD, -, u, hu⟩ := exists_composite_occ pairSrc S.O₁ pairMark'_legal
      pairMark'_period (by norm_num) srcOuter_connected (v := 0)
      (by rw [SkewGluing.translate_zero]; exact pairSrc_cells)
      (by rw [pairSrc_span, pairMark'_width]; exact n20_largeHeights_src)
      (t := 1) (by norm_num) hws hk
    exact ⟨D, u, hD, hu⟩
  obtain ⟨-, -, -, -, hw1, -⟩ := Probes.pr_facts
  obtain ⟨v₀, hv₀⟩ := Probes.pr_chart S (k := 0) (a0 := 6) S.O₂.r_pos h1 hw1
  have hocc₂ : (compProfile (S.O₂.flags.comp 0 S.O₂.r_pos)).cells =
      translate v₀ (pairMark'.compose cellD) := by
    simpa [Windows.Setting.cellOf, S.O₂.r_pos] using hv₀
  obtain ⟨i, DL, DR, hi, hDL, hDR, hL, hR, hsm⟩ := border_small_ends_head S.hf S.hfs S.hs S.hd
    S.O₁ S.O₂ S.hM S.hMne S.hP (occ_of_profile S.O₁) (occ_of_profile S.O₂)
    (p := 3) (w := 2) (t := 1) (a := 1) (by norm_num) (by norm_num) (by norm_num)
    (by rw [h1]; norm_num) (by rw [h1]; exact ⟨2, rfl⟩) (Or.inl rfl)
    (by rw [h1]; norm_num) pairMark'_legal srcOuter_connected
    (v := 0) (by rw [SkewGluing.translate_zero]; exact pairSrc_cells) hocc₁
    pairMark'_legal cellD_connected hocc₂
  exact ⟨_, S, i, DL, DR, hi, hDL, hDR, hL, hR, cellD, cellD_connected, hsm⟩

end SkewRestorationClock.Compensation
