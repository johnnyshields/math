/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinMateWindowWords.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Windows.BordersWinWindowsP4Flip
import SkewRestorationClock.Windows.BordersWinStripEndsP3
import SkewRestorationClock.Windows.BordersWinWindowsM6
import SkewRestorationClock.Windows.BordersWinStripEndsW2
import SkewRestorationClock.Windows.BordersWinWindowsWords

/-!
# The window words of the mate at a `Setting`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "Their first and last `p`-diagonal windows agree in order with those of `H`."

`MateWindowWords P p d b` is the pair of word identities of the mate `P` at the component `[d, b]`
(the inputs `hF`, `hL` of `Grid.coveredHeadAt_of_component_pitch`): the words of `P.cells` at
`d + k` are those at `k`, and at `b - k` those at `span P - k`, `1 ≤ k < p`.
`Setting.mateWindowWords_of_windows`: from `WindowsAgree` of every component and `p ≤ s`, each
component `i` opens at `a p` for some `a`, has `b = a p + s`, and satisfies `MateWindowWords`.
The instances: `m6_mateWords`, `p3_mateWords`, `q4_mateWords`, `n6_mateWords`, `p4_mateWords`,
`p4Flip_mateWords`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Strip SkewRestorationClock.Cell

/-- The word identities of the mate at the component `[d, b]` of the pitch grid. -/
def MateWindowWords {n : ℕ} (P : Profile n) (p d b : ℕ) : Prop :=
  (∀ k, 1 ≤ k → k < p →
    wordX P.cells (d + k) = wordX P.cells k ∧ wordY P.cells (d + k) = wordY P.cells k) ∧
  ∀ k, 1 ≤ k → k < p →
    wordX P.cells (b - k) = wordX P.cells (Prof.span P - k) ∧
      wordY P.cells (b - k) = wordY P.cells (Prof.span P - k)

namespace Setting

variable {n₁ n₂ : ℕ} {p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

/-- **The window words of every component of the mate, from `WindowsAgree`.** -/
theorem mateWindowWords_of_windows (S : Setting p w s f P₁ P₂)
    (hW : ∀ k ≤ S.O₂.r, WindowsAgree p (S.cellOf k) P₂.cells) (hps : p ≤ s) {i : ℕ}
    (hi : i < S.O₂.r) :
    ∃ a : ℕ, S.O₂.a (i + 1) = a * p ∧ S.O₂.e i = a * p + s ∧
      IsPosComp (profRows P₂, profCols P₂) (a * p) (S.O₂.e i) ∧
        MateWindowWords P₂ p (a * p) (S.O₂.e i) := by
  obtain ⟨a, ha⟩ := S.opens_on_grid S.matchingC (k := i + 1) (by omega)
  have hc := S.O₂.flags.comp i hi
  have he := S.O₂.e_eq i hi
  refine ⟨a, ha, by omega, ⟨by rw [← ha]; exact hc, ?_⟩⟩
  have hcell : S.cellOf (i + 1) = (compProfile hc).cells := by
    simp only [cellOf, dif_pos hi]
  have hW' := hW (i + 1) (by omega)
  rw [hcell] at hW'
  have hb := (posComp_b hc).1
  have hbs := rows_lt_span P₂ hb
  have hd := cols_pos P₂ (posComp_a hc).1
  have hpP : p ≤ Prof.span P₂ := by omega
  have key := windowsAgree_words P₂ hc S.hp (by omega) hpP hW'
  rw [ha] at key
  exact key

end Setting

theorem m6_mateWords : ∃ S : Setting 4 1 5 (compProfile m6Mate_comp2).schur m6Src m6Mate,
    S.O₂.r = 2 ∧ ∀ i, i < S.O₂.r → ∃ a : ℕ, S.O₂.a (i + 1) = a * 4 ∧
      IsPosComp (profRows m6Mate, profCols m6Mate) (a * 4) (S.O₂.e i) ∧
        MateWindowWords m6Mate 4 (a * 4) (S.O₂.e i) := by
  obtain ⟨S, hr, hW⟩ := m6_windows_two
  exact ⟨S, hr, fun i hi => by
    obtain ⟨a, ha, -, h⟩ := S.mateWindowWords_of_windows hW (by norm_num) hi
    exact ⟨a, ha, h⟩⟩

theorem p3_mateWords : ∃ S : Setting 3 1 4 (compProfile p3Mate_comp).schur p3Src p3Mate,
    ∀ i, i < S.O₂.r → ∃ a : ℕ, S.O₂.a (i + 1) = a * 3 ∧
      IsPosComp (profRows p3Mate, profCols p3Mate) (a * 3) (S.O₂.e i) ∧
        MateWindowWords p3Mate 3 (a * 3) (S.O₂.e i) := by
  obtain ⟨S, hW⟩ := SkewRestorationClock.Windows.p3_windows
  exact ⟨S, fun i hi => by
    obtain ⟨a, ha, -, h⟩ := S.mateWindowWords_of_windows hW (by norm_num) hi
    exact ⟨a, ha, h⟩⟩

theorem q4_mateWords : ∃ S : Setting 4 2 6 (compProfile q4Mate_comp).schur q4Src q4Mate,
    ∀ i, i < S.O₂.r → ∃ a : ℕ, S.O₂.a (i + 1) = a * 4 ∧
      IsPosComp (profRows q4Mate, profCols q4Mate) (a * 4) (S.O₂.e i) ∧
        MateWindowWords q4Mate 4 (a * 4) (S.O₂.e i) := by
  obtain ⟨S, hW⟩ := SkewRestorationClock.Windows.q4_windows
  exact ⟨S, fun i hi => by
    obtain ⟨a, ha, -, h⟩ := S.mateWindowWords_of_windows hW (by norm_num) hi
    exact ⟨a, ha, h⟩⟩

theorem n6_mateWords : ∃ S : Setting 4 2 6 (compProfile n6Mate_comp2).schur n6Src n6Mate,
    S.O₂.r = 2 ∧ ∀ i, i < S.O₂.r → ∃ a : ℕ, S.O₂.a (i + 1) = a * 4 ∧
      IsPosComp (profRows n6Mate, profCols n6Mate) (a * 4) (S.O₂.e i) ∧
        MateWindowWords n6Mate 4 (a * 4) (S.O₂.e i) := by
  obtain ⟨S, hr, hW⟩ := SkewRestorationClock.Windows.n6_windows_two
  exact ⟨S, hr, fun i hi => by
    obtain ⟨a, ha, -, h⟩ := S.mateWindowWords_of_windows hW (by norm_num) hi
    exact ⟨a, ha, h⟩⟩

theorem p4_mateWords : ∃ S : Setting 4 1 5 (compProfile p4Mate_comp).schur p4Src p4Mate,
    ∀ i, i < S.O₂.r → ∃ a : ℕ, S.O₂.a (i + 1) = a * 4 ∧
      IsPosComp (profRows p4Mate, profCols p4Mate) (a * 4) (S.O₂.e i) ∧
        MateWindowWords p4Mate 4 (a * 4) (S.O₂.e i) := by
  obtain ⟨S, hW⟩ := SkewRestorationClock.Strip.p4_windows
  exact ⟨S, fun i hi => by
    obtain ⟨a, ha, -, h⟩ := S.mateWindowWords_of_windows hW (by norm_num) hi
    exact ⟨a, ha, h⟩⟩

theorem p4Flip_mateWords : ∃ S : Setting 4 1 5 (compProfile p4Src_comp).schur p4Mate p4Src,
    ∀ i, i < S.O₂.r → ∃ a : ℕ, S.O₂.a (i + 1) = a * 4 ∧
      IsPosComp (profRows p4Src, profCols p4Src) (a * 4) (S.O₂.e i) ∧
        MateWindowWords p4Src 4 (a * 4) (S.O₂.e i) := by
  obtain ⟨S, hW⟩ := p4Flip_windows
  exact ⟨S, fun i hi => by
    obtain ⟨a, ha, -, h⟩ := S.mateWindowWords_of_windows hW (by norm_num) hi
    exact ⟨a, ha, h⟩⟩

end SkewRestorationClock.Windows
