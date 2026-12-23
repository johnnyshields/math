/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2FreeSepHnb
import SkewRestorationClock.Grid.T2Instance

/-!
# `eq:normal-border` with separate source ends at the pair with `t = 2`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`) at the pair `t2Mate`, `t2Src` of `Grid/T2Pair` (`p = 3`, `w = 2`, span `17`),
with the roles exchanged: the source is the chart `pairMark ∘ t2OuterM` (profile `t2Mate`, one
occurrence of the prime of span `8` at `[3, 11]`) and the mate is `t2Src = pairMark ∘ t2OuterS`,
whose maximum starts at `6 > p + w`.  The head `a = 1 < t = 2` has `m = a p + w = 5 < min (s, a_1)`.

`t2_border_ends`: every hypothesis of `border_small_ends` holds, and the conclusion is the
congruence at `m = 5` for the matched border.  The numeric check
(`Compensation/scripts/b1_t2_ends.py`) shows that the matched border is `i = 1`: the left end is the
occurrence and the right end is the half-turned parent, `D_L ≠ D_R`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Grid PowerSeries

theorem t2Src_occ_r {f : Lambda} (O : ProfileOcc t2Src f 8) : O.r ≤ 1 :=
  occ_r_le_one_of_unique (B := pairMark.compose t2OuterS) (a₀ := 6) t2Src_hv
    (by rw [t2Src_span]; decide +kernel) O

theorem t2Mate_hsrc (O : ProfileOcc t2Mate (compProfile t2Src_comp).schur (14 - 6)) :
    ∀ j, j ≤ O.r → ((3 : ℕ) : ℤ) ∣ ((O.e j : ℤ) - O.a j - 2) :=
  hsrc_of_largeHeights (w := 2) (M := 5) (A := t2OuterM) pairMark_legal pairMark_period
    pairMark_width (by norm_num) t2OuterM_connected t2OuterM_span t2Mate_hv
    (by rw [t2Mate_span]; exact t2_largeHeights_mate) (by norm_num) (by norm_num) O

/-- **The `Setting` with the pair exchanged**: source `t2Mate`, mate `t2Src`, prime of the component
`[6, 14]` of the mate. -/
theorem t2_setting_swapped :
    ∃ S : Setting 3 2 (14 - 6) (compProfile t2Src_comp).schur t2Mate t2Src,
      ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = 6 := by
  obtain ⟨S, h, -⟩ := Grid.setting_of_component (by norm_num) t2Schur
    (Cell.properDet_eq_of_schur_eq t2Schur t2_xi_zero.symm) t2Src_comp (by norm_num) (by norm_num)
    t2Mate_hsrc
  exact ⟨S, h⟩

theorem t2_border_ends :
    ∃ (f : Lambda) (S : Setting 3 2 8 f t2Mate t2Src), ∃ (i : ℕ) (DL DR : Diagram),
      i ≤ S.O₁.r ∧ IsConnectedSkew DL ∧ IsConnectedSkew DR ∧
      (i = 0 ∧ DL = t2OuterM ∨ ∃ (k : ℕ) (hk : k < S.O₁.r), i = k + 1 ∧ ∃ u : ℤ × ℤ,
        (compProfile (S.O₁.flags.comp k hk)).cells = translate u (pairMark.compose DL)) ∧
      (i = S.O₁.r ∧ DR = t2OuterM ∨ ∃ (k : ℕ) (hk : k < S.O₁.r), i = k ∧ ∃ u : ℤ × ℤ,
        (compProfile (S.O₁.flags.comp k hk)).cells = translate u (pairMark.compose DR)) ∧
      ∃ AK : Diagram, IsConnectedSkew AK ∧
      SmallSeries f (1 * 3 + 2)
        (unitU (Prof.span t2Src) (Prof.properPaddedInverse t2Src) jtSeries *
            diagU (pairMark.rotate.compose (rotate AK)) -
          diagU (pairMark.compose DL) * diagU (pairMark.rotate.compose (rotate DR))) := by
  obtain ⟨S, hS⟩ := t2_setting_swapped
  have hr := t2Src_occ_r S.O₂
  have ha1 : S.O₂.a 1 = 6 := by
    obtain ⟨i, hi, hai⟩ := hS
    have : i = 0 := by omega
    subst this; simpa using hai
  obtain ⟨vS, hvS⟩ := t2Src_hv
  obtain ⟨vM, hvM⟩ := t2Mate_hv
  have hws : (14 - 6 : ℕ) = 2 * 3 + pairMark.width := by rw [pairMark_width]
  have hocc₁ : ∀ (k : ℕ) (hk : k < S.O₁.r), ∃ (Dk : Diagram) (u : ℤ × ℤ), IsConnectedSkew Dk ∧
      (compProfile (S.O₁.flags.comp k hk)).cells = translate u (pairMark.compose Dk) := by
    intro k hk
    obtain ⟨D, hD, -, u, hu⟩ := exists_composite_occ t2Mate S.O₁ pairMark_legal pairMark_period
      (by norm_num) t2OuterM_connected (eq_translate_symm hvM)
      (by rw [t2Mate_span]; exact t2_largeHeights_mate) (t := 2) (by norm_num) hws hk
    exact ⟨D, u, hD, hu⟩
  have hk0 : 0 < S.O₂.r := S.O₂.r_pos
  obtain ⟨AK, hAK, -, u₀, hu₀⟩ := exists_composite_occ t2Src S.O₂ pairMark_legal pairMark_period
    (by norm_num) t2OuterS_connected (eq_translate_symm hvS)
    (by rw [t2Src_span]; exact t2_largeHeights_src) (t := 2) (by norm_num) hws hk0
  obtain ⟨i, DL, DR, hi, hDL, hDR, hL, hR, hsm⟩ := border_small_ends S.hf S.hfs S.hs S.hd S.O₁ S.O₂
    S.hM S.hMne S.hP (occ_of_profile S.O₁) (occ_of_profile S.O₂) (m := 1 * 3 + 2)
    (by norm_num) (by rw [ha1]; norm_num) pairMark_legal t2OuterM_connected
    (eq_translate_symm hvM) hocc₁ pairMark_legal hAK hu₀
  exact ⟨_, S, i, DL, DR, hi, hDL, hDR, hL, hR, AK, hAK, hsm⟩

end SkewRestorationClock.Compensation
