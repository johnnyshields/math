/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/WindowEndWords.lean (dependency closure of the cell admission)
import SkewRestorationClock.Windows.BordersWinFirst
import SkewRestorationClock.Words.Transform

/-!
# The words on both end windows from `WindowsAgree`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`, clause 2), as consumed in «Calibration on the pitch grid» (`lem:private-return`):
"the two end private blocks on the mate agree separately in each read: they are the same private
word of `K`".

`Grid.words_eq_of_firstWindow` gives the words on the first window.  `words_eq_of_lastWindow` is its
mirror: if the last `p`-diagonal windows of `K` and `H` are translates, the words agree at the
distances `1, …, p - 1` from the end.  `endWords_of_windowsAgree` combines both clauses of
`WindowsAgree`.  The words, not the projection blocks of the padded inverse, are what these
statements give.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Windows SkewRestorationClock.Grid

/-- **The words of two diagrams with translate last windows agree at the distances `1, …, p - 1`
from the end.** -/
theorem words_eq_of_lastWindow {K H : Diagram} (hK : IsConnectedSkew K) (hH : IsConnectedSkew H)
    {p : ℕ} (hp : 0 < p) (hpK : p ≤ span K) (hpH : p ≤ span H) {v : ℤ × ℤ}
    (h : lastWindowP p K = translate v (lastWindowP p H)) :
    ∀ k, 1 ≤ k → k < p →
      wordX K (span K - k) = wordX H (span H - k) ∧
        wordY K (span K - k) = wordY H (span H - k) := by
  have hrK := isConnectedSkew_rotate hK
  have hrH := isConnectedSkew_rotate hH
  have hsK : span (rotate K) = span K := span_rotate
  have hsH : span (rotate H) = span H := span_rotate
  have e : translate v (rotate (firstWindow p (rotate H))) =
      rotate (translate (-v) (firstWindow p (rotate H))) := by
    rw [rotate_translate_eq, neg_neg]
  rw [lastWindowP_eq_rotate_firstWindow hK.2.1, lastWindowP_eq_rotate_firstWindow hH.2.1, e] at h
  have h' := congrArg rotate h
  rw [rotate_rotate, rotate_rotate] at h'
  intro k hk1 hk2
  have := words_eq_of_firstWindow hrK hrH hp (by omega) (by omega) h' k hk1 hk2
  rw [wordX_rotate hK (by omega), wordX_rotate hH (by omega), wordY_rotate hK (by omega),
    wordY_rotate hH (by omega)] at this
  exact ⟨this.2, this.1⟩

/-- **Both end windows of `WindowsAgree` carry the words of `K`.** -/
theorem endWords_of_windowsAgree {K H : Diagram} (hK : IsConnectedSkew K) (hH : IsConnectedSkew H)
    {p : ℕ} (hp : 0 < p) (hpK : p ≤ span K) (hpH : p ≤ span H) (hw : WindowsAgree p K H) :
    (∀ k, 1 ≤ k → k < p → wordX K k = wordX H k ∧ wordY K k = wordY H k) ∧
    (∀ k, 1 ≤ k → k < p →
      wordX K (span K - k) = wordX H (span H - k) ∧
        wordY K (span K - k) = wordY H (span H - k)) := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hw
  exact ⟨words_eq_of_firstWindow hK hH hp hpK hpH hu, words_eq_of_lastWindow hK hH hp hpK hpH hv⟩

end SkewRestorationClock.Probes
