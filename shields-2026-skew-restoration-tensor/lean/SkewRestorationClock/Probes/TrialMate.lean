/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/TrialMate.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Probes.TrialBoard
import SkewRestorationClock.Windows.BordersWinWordsCell

/-!
# The words of the mate on a large block, from its occurrence flags

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`eq:borders`) and «Calibration on the pitch grid»: the large components of the mate are the whole
substituted components `D_i ∘_ω E` on `[a_i p, (a_i + l_i) p + w]`.

`word_open_of_flags`: an opening `a ∈ P_c ∖ P_r` below the span has the words `(X, Y) = (0, 1)` of a
profile.  `hmate_of_setting` is the hypothesis `hmate` of `trialBoard_of_mate`: if the occurrence cell
`i + 1` of the mate is a translate of `ω.compose (D i)` (`hchart`), of span `s = l p + w`, opening at
`a' p`, then the words of the mate at `a' p + j`, `0 ≤ j ≤ s`, are those of `ω.compose (D i)` at `j`.
The case `j = 0` is `word_open_of_flags`; `1 ≤ j` is `Windows.Setting.words_cellOf_eq`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows

theorem word_open_of_flags {n : ℕ} (P : Profile n) {a : ℕ} (ha : 0 < a) (hlt : a < Prof.span P)
    (hc : a ∈ profCols P) (hr : a ∉ profRows P) :
    wordX P.cells a = 0 ∧ wordY P.cells a = 1 := by
  rw [Prof.wordX_cells, Prof.wordY_cells]
  have h1 : ¬ ∃ i : Fin (n + 1), P.xi i = (a : ℤ) := by
    rw [exists_xi_iff_mem P a ha]; rintro (h | h)
    · exact hr h
    · omega
  have h2 : ∃ i : Fin (n + 1), P.zeta i = (a : ℤ) := (exists_zeta_iff_mem P a ha).2 hc
  rw [if_neg h1, if_pos h2]
  exact ⟨rfl, rfl⟩

variable {n₁ n₂ : ℕ} {p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

theorem hmate_of_setting (S : Setting p w s f P₁ P₂) {ω : MarkedInner} {D : Diagram}
    (hD : IsConnectedSkew D) (hω : ω.IsLegal) (hp : ω.period = p)
    {i : ℕ} (hi : i < S.O₂.r) {v : ℤ × ℤ} (hchart : S.cellOf (i + 1) = translate v (ω.compose D))
    (hs : span D * p + ω.width = s) {a' : ℕ} (ha : S.O₂.a (i + 1) = a' * p) {j : ℕ} (hj : j ≤ s) :
    wordX P₂.cells (a' * p + j) = wordX (ω.compose D) j ∧
      wordY P₂.cells (a' * p + j) = wordY (ω.compose D) j := by
  have hC := hω.isConnectedSkew_compose hD
  have hspC : span (ω.compose D) = s := by rw [Strip.span_compose_nat hω hp hD, hs]
  rw [← ha]
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · rw [Nat.add_zero, SkewRestorationClock.Words.wordX_zero, SkewRestorationClock.Words.wordY_zero]
    have hfl := S.O₂.flags
    obtain ⟨hmc, hmr⟩ := hfl.a_mem hi
    have hlt : S.O₂.a (i + 1) < Prof.span P₂ :=
      lt_trans (hfl.comp i hi).1 (hfl.rows_lt _ (hfl.e_mem hi).1)
    exact word_open_of_flags P₂ (hfl.cols_pos _ hmc) hlt hmc hmr
  · obtain ⟨h1, h2⟩ := S.words_cellOf_eq hi hj1 (by omega)
    rw [hchart] at h1 h2
    exact ⟨h1.symm.trans (SkewRestorationClock.Words.wordX_translate hC v (by omega)),
      h2.symm.trans (SkewRestorationClock.Words.wordY_translate hC v (by omega))⟩

end SkewRestorationClock.Probes
