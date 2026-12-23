/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/WindowWords.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Grid.PrivateBitsChain
import SkewRestorationClock.Windows.Statement
import SkewRestorationClock.Operators.WordLink

/-!
# Words on the first window

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`) as consumed in «Calibration on the pitch grid» (`lem:private-return`): "the same
private word of `K`".

If the first `p`-diagonal windows of two connected diagrams `K`, `H` are translates of each other
(`Windows.WindowsAgree`), the words `X`, `Y` of `K` and `H` agree at the positions `1, …, p - 1`
(`words_eq_of_firstWindow`).  The bits at the position `k` read the first rows of the diagonals of
content `m + k - 1` and `m + k` (`m` the least content), which lie in the first window.

`firstPrivate_of_windowsAgree` is the form for `FirstPrivateIsK`: if `K` agrees with the mate `H`
in the sense of `WindowsAgree p K H`, then `H` carries the words of `K` on the first private
interval `w < r < p`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Windows

variable {D : Diagram}

theorem diagRows_firstWindow {p : ℕ} {c : ℤ} (hc : c < minContent D + p) :
    diagRows (firstWindow p D) c = diagRows D c := by
  ext i
  simp only [mem_diagRows, firstWindow, Finset.mem_filter]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    have : content (i, i + c) = c := content_mk_add i c
    rw [this]; exact hc

theorem diagLo_firstWindow {p : ℕ} {c : ℤ} (hc : c < minContent D + p) :
    diagLo (firstWindow p D) c = diagLo D c := by
  unfold diagLo
  rw [diagRows_firstWindow hc]

theorem diagHi_firstWindow {p : ℕ} {c : ℤ} (hc : c < minContent D + p) :
    diagHi (firstWindow p D) c = diagHi D c := by
  unfold diagHi
  rw [diagRows_firstWindow hc]

theorem minContent_firstWindow (hD : IsConnectedSkew D) {p : ℕ} (hp : 0 < p) (hps : p ≤ span D) :
    minContent (firstWindow p D) = minContent D := by
  have hne := nonempty_diagRows_of_lt hD (j := 0) (by omega)
  have hmem : minContent D ∈ contents (firstWindow p D) := by
    rw [mem_contents, diagRows_firstWindow (by omega)]
    simpa using hne
  refine minContent_eq_of hmem fun k' hk' => ?_
  obtain ⟨i, hi⟩ := mem_contents_iff.mp hk'
  have hiD : (i, i + k') ∈ D := (Finset.mem_filter.mp hi).1
  exact minContent_le (mem_contents_iff.mpr ⟨i, hiD⟩)

/-- **The words of two diagrams with translate first windows agree at `1, …, p - 1`.** -/
theorem words_eq_of_firstWindow {K H : Diagram} (hK : IsConnectedSkew K) (hH : IsConnectedSkew H)
    {p : ℕ} (hp : 0 < p) (hpK : p ≤ span K) (hpH : p ≤ span H) {u : ℤ × ℤ}
    (h : firstWindow p K = translate u (firstWindow p H)) :
    ∀ k, 1 ≤ k → k < p → wordX K k = wordX H k ∧ wordY K k = wordY H k := by
  have hneF : (firstWindow p H).Nonempty := by
    have := nonempty_diagRows_of_lt hH (j := 0) (by omega)
    rw [← diagRows_firstWindow (p := p) (by omega : minContent H + ((0 : ℕ) : ℤ) <
      minContent H + p)] at this
    obtain ⟨i, hi⟩ := this
    exact ⟨_, (mem_diagRows.mp hi)⟩
  have hm : minContent K = minContent H + (u.2 - u.1) := by
    have := congrArg minContent h
    rw [minContent_firstWindow hK hp hpK, minContent_translate hneF,
      minContent_firstWindow hH hp hpH] at this
    exact this
  have hLo : ∀ j : ℕ, j < p → diagLo K (minContent K + j) = diagLo H (minContent H + j) + u.1 := by
    intro j hj
    have hne := nonempty_diagRows_of_lt hH (j := j) (by omega)
    have e1 : diagLo K (minContent K + j) = diagLo (firstWindow p K) (minContent K + j) :=
      (diagLo_firstWindow (by omega)).symm
    rw [e1, h, hm, show minContent H + (u.2 - u.1) + (j : ℤ) =
      (minContent H + j) + (u.2 - u.1) by ring]
    have hne' : (diagRows (firstWindow p H) (minContent H + j)).Nonempty := by
      rwa [diagRows_firstWindow (by omega)]
    rw [diagLo_translate u hne', diagLo_firstWindow (by omega)]
  have hHi : ∀ j : ℕ, j < p → diagHi K (minContent K + j) = diagHi H (minContent H + j) + u.1 := by
    intro j hj
    have hne := nonempty_diagRows_of_lt hH (j := j) (by omega)
    have e1 : diagHi K (minContent K + j) = diagHi (firstWindow p K) (minContent K + j) :=
      (diagHi_firstWindow (by omega)).symm
    rw [e1, h, hm, show minContent H + (u.2 - u.1) + (j : ℤ) =
      (minContent H + j) + (u.2 - u.1) by ring]
    have hne' : (diagRows (firstWindow p H) (minContent H + j)).Nonempty := by
      rwa [diagRows_firstWindow (by omega)]
    rw [diagHi_translate u hne', diagHi_firstWindow (by omega)]
  intro k hk1 hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e1 : minContent K + ((j + 1 : ℕ) : ℤ) - 1 = minContent K + (j : ℤ) := by push_cast; ring
  have e1' : minContent H + ((j + 1 : ℕ) : ℤ) - 1 = minContent H + (j : ℤ) := by push_cast; ring
  constructor
  · rw [wordX_internal hk1 (by omega), wordX_internal hk1 (by omega)]
    unfold bitB
    rw [e1, e1', hHi j (by omega), hHi (j + 1) (by omega)]
    push_cast
    ring
  · rw [wordY_internal hk1 (by omega), wordY_internal hk1 (by omega)]
    unfold bitA
    rw [e1, e1', hLo j (by omega), hLo (j + 1) (by omega)]
    push_cast
    ring

/-- **`FirstPrivateIsK` from `lem:windows`.**  If the first window of the inner `K` is a translate
of that of the mate `H`, the mate carries the words of `K` on the first private interval. -/
theorem firstPrivate_of_windowsAgree {K H : Diagram} (hK : IsConnectedSkew K)
    (hH : IsConnectedSkew H) {p w : ℕ} (hp : 0 < p) (hpK : p ≤ span K) (hpH : p ≤ span H)
    (hw : WindowsAgree p K H) :
    ∀ r, w < r → r < p → wordX H r = wordX K r ∧ wordY H r = wordY K r := by
  obtain ⟨⟨u, hu⟩, -⟩ := hw
  intro r hr1 hr2
  have := words_eq_of_firstWindow hK hH hp hpK hpH hu r (by omega) hr2
  exact ⟨this.1.symm, this.2.symm⟩

/-- **`FirstPrivateIsK` for a mate given by a profile.**  If the mate is a translate of the cells of
the profile `P`, and the windows of `K` agree with those of the mate, the profile carries the words
of `K` on the first private interval. -/
theorem firstPrivateIsK_of_windowsAgree {n : ℕ} (P : Profile n) {K : Diagram} (v : ℤ × ℤ)
    (hK : IsConnectedSkew K) {p w : ℕ} (hp : 0 < p) (hpK : p ≤ span K)
    (hpH : p ≤ span P.cells) (hw : WindowsAgree p K (translate v P.cells)) :
    FirstPrivateIsK P p w K := by
  have hP := P.isConnectedSkew_cells
  have hT : IsConnectedSkew (translate v P.cells) := by
    exact SkewGluing.isConnectedSkew_translate v hP
  have hsp : span (translate v P.cells) = span P.cells := SkewGluing.span_translate v
  intro r hr1 hr2
  have := firstPrivate_of_windowsAgree hK hT (w := w) hp hpK (by rw [hsp]; exact hpH) hw r hr1 hr2
  rw [Operators.wordX_translate v hP, Operators.wordY_translate v hP] at this
  exact ⟨this.1, this.2⟩

end SkewRestorationClock.Grid
