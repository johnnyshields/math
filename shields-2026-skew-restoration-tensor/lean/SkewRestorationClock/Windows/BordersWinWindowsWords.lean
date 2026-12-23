/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinWindowsWords.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Compensation.Comp2SettingWindows
import SkewRestorationClock.Windows.BordersWinEndSelWords
import SkewRestorationClock.Windows.BordersWinTrailing
import SkewRestorationClock.Grid.WindowWords

/-!
# The windows of a component are the word periodicity of the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "Their first and last `p`-diagonal windows agree in order with those of `H`."

For a positive component `[d, b]` of the flags of a profile `P`:
* `windowsAgree_words`: `WindowsAgree p (compProfile h).cells P.cells` gives the words of `P` at
  `d + k` and `b - k` equal to those at `k` and `span P - k`, `1 ≤ k < p`
  (`Grid.words_eq_of_firstWindow` for the first window and for the half-turn of the last, then
  `trailing_window_words`).
* `windowsAgree_iff_words`: with `Ribbon.windowsAgree_of_mate_words` it is an equivalence.
* `Setting.endSelAgree_cell_of_chainSource`: for a `Setting`, `ParentCuts` and `ChainSource` give
  `EndSelAgree (compProfile comp) P₂ w'` for `w' < p` through the words.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words

variable {n : ℕ}

/-- **The windows of a component, as words of the mate.** -/
theorem windowsAgree_words (P : Profile n) {d b p : ℕ}
    (h : IsPosComp (profRows P, profCols P) d b) (hp : 0 < p) (hpb : p ≤ b - d)
    (hpP : p ≤ Prof.span P) (hW : WindowsAgree p (compProfile h).cells P.cells) :
    (∀ k, 1 ≤ k → k < p →
      wordX P.cells (d + k) = wordX P.cells k ∧ wordY P.cells (d + k) = wordY P.cells k) ∧
    (∀ k, 1 ≤ k → k < p →
      wordX P.cells (b - k) = wordX P.cells (Prof.span P - k) ∧
        wordY P.cells (b - k) = wordY P.cells (Prof.span P - k)) := by
  have hY := isConnectedSkew_compProfile h
  have hP := Profile.isConnectedSkew_cells P
  have hsY : span (compProfile h).cells = b - d := by
    rw [Prof.span_cells]; exact span_compProfile (h := h)
  have hsP : span P.cells = Prof.span P := Prof.span_cells
  have hbd := h.1
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hW
  refine ⟨fun k hk1 hk2 => ?_, fun k hk1 hk2 => ?_⟩
  · have a := Grid.words_eq_of_firstWindow hY hP hp (by omega) (by omega) hu k hk1 hk2
    have t := trailing_window_words P h (j := k) (by omega)
    rw [t.1, t.2]
    exact a
  · have e1 := lastWindowP_eq_rotate_firstWindow hY.2.1 p
    have e2 := lastWindowP_eq_rotate_firstWindow hP.2.1 p
    rw [e1, e2] at hv
    have hv' : firstWindow p (rotate (compProfile h).cells) =
        translate (-v) (firstWindow p (rotate P.cells)) := by
      have := congrArg rotate hv
      rw [rotate_rotate, rotate_translate_eq, rotate_rotate] at this
      exact this
    have a := Grid.words_eq_of_firstWindow (isConnectedSkew_rotate hY) (isConnectedSkew_rotate hP)
      hp (by rw [span_rotate]; omega) (by rw [span_rotate]; omega) hv' k hk1 hk2
    rw [wordX_rotate hY (by omega), wordY_rotate hY (by omega), wordX_rotate hP (by omega),
      wordY_rotate hP (by omega), hsY, hsP] at a
    have t := trailing_window_words P h (j := b - d - k) (by omega)
    have e : d + (b - d - k) = b - k := by omega
    rw [e] at t
    rw [t.1, t.2]
    exact ⟨a.2, a.1⟩

/-- **`WindowsAgree` of a component is the word periodicity of the mate.** -/
theorem windowsAgree_iff_words (P : Profile n) {d b p : ℕ}
    (h : IsPosComp (profRows P, profCols P) d b) (hp : 0 < p) (hpb : p ≤ b - d)
    (hpP : p ≤ Prof.span P) :
    WindowsAgree p (compProfile h).cells P.cells ↔
      ((∀ k, 1 ≤ k → k < p →
        wordX P.cells (d + k) = wordX P.cells k ∧ wordY P.cells (d + k) = wordY P.cells k) ∧
      (∀ k, 1 ≤ k → k < p →
        wordX P.cells (b - k) = wordX P.cells (Prof.span P - k) ∧
          wordY P.cells (b - k) = wordY P.cells (Prof.span P - k))) :=
  ⟨windowsAgree_words P h hp hpb hpP, fun ⟨hF, hL⟩ =>
    windowsAgree_of_mate_words P h hpb hpP hF hL⟩

variable {n₁ n₂ : ℕ} {p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

/-- **The end selections of an occurrence of a `Setting` from `ParentCuts` and `ChainSource`**,
through the words: `windowsAgree_of_setting`, `windowsAgree_words`, `endSelAgree_comp_of_words`. -/
theorem Setting.endSelAgree_cell_of_chainSource (S : Setting p w s f P₁ P₂) (hcuts : S.ParentCuts)
    (hsrc : S.ChainSource) {i : ℕ} (hi : i < S.O₂.r) {w' : ℕ} (hw' : w' < p) :
    EndSelAgree (compProfile (S.O₂.flags.comp i hi)) P₂ w' := by
  have hps : p ≤ s := hcuts.1
  have hpP : p ≤ Prof.span P₂ := hcuts.2.1
  have hbd : S.O₂.e i - S.O₂.a (i + 1) = s := by have := S.O₂.e_eq i hi; omega
  have hW := windowsAgree_of_setting S hcuts hsrc hi
  have hp0 := S.hp
  obtain ⟨hF, hL⟩ := windowsAgree_words P₂ (S.O₂.flags.comp i hi) hp0 (by omega) hpP hW
  exact endSelAgree_comp_of_words P₂ (S.O₂.flags.comp i hi) (w := w') hw' (by omega) (by omega)
    (fun k h1 h2 => hF k h1 (by omega)) (fun k h1 h2 => hL k h1 (by omega))

end SkewRestorationClock.Windows
