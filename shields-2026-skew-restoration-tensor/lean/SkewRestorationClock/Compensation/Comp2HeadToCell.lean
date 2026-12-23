/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2HeadToCell.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2PairAdmit
import SkewRestorationClock.Compensation.Comp2FlagLayout

/-!
# From `FirstHeadBetween` of the mate to `TerminalInInitial` of the cell

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`): "It suffices that the first internal head in one read lie between its actual
caps."  `Cell.FirstHeadBetween` for the proper board of the mate at the windows `a` and `b = M p`
(initial inclusion `Incl w a`, the terminal column and row clauses) gives, with the two windows of
`lem:windows` (the first `w + 1` words of the mate are those of the cell `K`, the last `w + 1`
words of the mate are the last `w + 1` words of `K`), the inclusion of the terminal support pair of
`K` in its initial pair.

* `terminalInInitial_of_firstHeadBetween`: the translation, with the window identifications `hini`,
  `hterm` as hypotheses.
* `exists_first_stop`: the dichotomy "`X_1 = 0`, or a first `k ≥ 2` with `X_k = 0`" from the
  vanishing at the start index.
* `pair_terminalInInitial_via_firstHead`: the translation at the `N = 20` pair, from
  `pairMate_firstHeadBetween_one`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **`FirstHeadBetween` of the mate and the two windows give `TerminalInInitial` of the cell.** -/
theorem terminalInInitial_of_firstHeadBetween {n k : ℕ} (Pm : Profile n) (K : Profile k)
    {a b p w : ℕ} (hb1 : 1 ≤ b) (hbm : b + w = Prof.span Pm)
    (hw0 : 0 + (w + 1) ≤ Prof.span Pm + 1) (hws : a + (w + 1) ≤ Prof.span Pm + 1)
    (hFH : FirstHeadBetween (Finset.univ.image (Prof.properCol Pm))
      (Finset.univ.image (Prof.properRow Pm)) a b w hbm hw0 hws)
    (hspK : Prof.span K = p + w)
    (hini : ∀ j, j ≤ w → wordX Pm.cells j = wordX K.cells j ∧ wordY Pm.cells j = wordY K.cells j)
    (hterm : ∀ j, j ≤ w →
      wordX Pm.cells (b + j) = wordX K.cells (p + j) ∧
        wordY Pm.cells (b + j) = wordY K.cells (p + j)) :
    TerminalInInitial p w K.cells := by
  obtain ⟨⟨hI, hC⟩, hTc, hTr⟩ := hFH
  have hKc := Profile.isConnectedSkew_cells K
  have hKs : span K.cells = p + w := by rw [Prof.span_cells]; exact hspK
  intro ℓ r hr hsup
  cases ℓ with
  | Y =>
    simp only [support] at hsup ⊢
    have h1 : wordY Pm.cells (b + r) = 1 := by rw [(hterm r hr).2]; exact hsup
    have hmem : (⟨b + r, by omega⟩ : Fin (Prof.span Pm + 1)) ∈
        Finset.univ.image (Prof.properCol Pm) := by
      rw [Domino.mem_properCol_iff]
      exact ⟨by simpa using h1, fun e => by have := congrArg Fin.val e; simp at this; omega⟩
    have h2 := hTc r hr hmem
    rw [Domino.mem_properCol_iff] at h2
    have h3 : (⟨r, by omega⟩ : Fin (w + 1)) ∈
        winSel a w hws (Finset.univ.image (Prof.properCol Pm)) := by
      rw [mem_winSel_cols]
      exact ⟨by simpa using h2.1, by simpa using h2.2⟩
    have h4 := hC h3
    rw [Finset.mem_insert] at h4
    rcases h4 with h4 | h4
    · have : r = 0 := by simpa [Fin.ext_iff] using h4
      subst this
      rw [wordY_zero]
    · rw [mem_winSel_cols] at h4
      have := (hini r hr).2
      simp only [zero_add] at h4
      rw [← this]; exact h4.1
  | X =>
    simp only [support] at hsup ⊢
    have hX0 : wordX K.cells (p + r) = 0 := by omega
    have hrw : r < w := by
      by_contra hge
      have : r = w := by omega
      subst this
      have e : p + r = span K.cells := by rw [hKs]
      rw [e, wordX_span hKc] at hX0
      exact absurd hX0 (by norm_num)
    by_contra hne
    have h1 : wordX K.cells r = 1 := by
      rcases wordX_binary K r with h | h
      · exfalso; apply hne; rw [h]; norm_num
      · exact h
    have h2 : wordX Pm.cells r = 1 := by rw [(hini r hr).1]; exact h1
    have h3 : (⟨r, by omega⟩ : Fin (w + 1)) ∈
        winSel 0 w hw0 (Finset.univ.image (Prof.properRow Pm)) := by
      rw [mem_winSel_rows]
      exact ⟨by simpa using h2, by simp; omega⟩
    have h4 := hI h3
    rw [mem_winSel_rows] at h4
    have hnot : (⟨b + r, by omega⟩ : Fin (Prof.span Pm + 1)) ∉
        Finset.univ.image (Prof.properRow Pm) := by
      rw [Domino.mem_properRow_iff]
      intro h
      have := (hterm r hr).1
      rw [this] at h
      have h5 := h.1
      omega
    have h6 := hTr r hrw hnot
    apply h6
    rw [Domino.mem_properRow_iff]
    exact ⟨by simpa using h4.1, fun e => h4.2 (by have := congrArg Fin.val e; simpa using this)⟩

/-- **The dichotomy of the free first heads, from the vanishing at the start index**: either
`X_1 = 0`, or there is a first `k ≥ 2`, at most the start index `a`, with `X_k = 0` and every
earlier deviation nonzero. -/
theorem exists_first_stop {α : Type*} [Zero α] (X : ℕ → α) {a : ℕ} (ha : 2 ≤ a) (hXa : X a = 0) :
    X 1 = 0 ∨ ∃ k, 2 ≤ k ∧ k ≤ a ∧ X k = 0 ∧ ∀ j, 1 ≤ j → j < k → X j ≠ 0 := by
  classical
  by_cases h1 : X 1 = 0
  · exact Or.inl h1
  right
  have hex : ∃ k, 2 ≤ k ∧ X k = 0 := ⟨a, ha, hXa⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, Nat.find_min' hex ⟨ha, hXa⟩,
    (Nat.find_spec hex).2, fun j hj1 hjk => ?_⟩
  rcases Nat.eq_or_lt_of_le hj1 with rfl | hj2
  · exact h1
  · intro hj
    exact Nat.find_min hex hjk ⟨hj2, hj⟩

theorem pairMate_word20 :
    wordX pairMate.cells 20 = 1 ∧ wordY pairMate.cells 20 = 0 := by
  have hX := wordX_cells_span pairMate
  have hY := wordY_cells_span pairMate
  rw [pairMate_span] at hX hY
  exact ⟨hX, hY⟩

/-- **The translation at the `N = 20` pair**: `FirstHeadBetween` of the mate at the head `1`
(`pairMate_firstHeadBetween_one`) and the two windows of the cell `[6, 11]` give
`TerminalInInitial 3 2` of the cell. -/
theorem pair_terminalInInitial_via_firstHead : TerminalInInitial 3 2 pairCell.cells := by
  have hsp : Prof.span pairMate = 20 := pairMate_span
  have hbm : 6 * 3 + 2 = Prof.span pairMate := by omega
  have hw0 : 0 + (2 + 1) ≤ Prof.span pairMate + 1 := by omega
  have hws : 1 * 3 + (2 + 1) ≤ Prof.span pairMate + 1 := by omega
  have hFH := Ribbon.pairMate_firstHeadBetween_one pairMate 0 (by simp [translate_zero]) hw0 hws hbm
  obtain ⟨hF, -, -, -⟩ := Ribbon.pairMate_words_checks
  have tw : ∀ j, j ≤ 5 → wordX pairMate.cells (6 + j) = wordX pairCell.cells j ∧
      wordY pairMate.cells (6 + j) = wordY pairCell.cells j := fun j hj =>
    trailing_window_words pairMate pairMate_comp1 (j := j) (by norm_num; omega)
  refine terminalInInitial_of_firstHeadBetween pairMate pairCell (a := 1 * 3) (b := 6 * 3)
    (p := 3) (w := 2) (by norm_num) hbm.symm hw0 hws hFH (by rw [pairCell_span]) ?_ ?_
  · intro j hj
    interval_cases j
    · rw [wordX_zero, wordX_zero, wordY_zero, wordY_zero]; exact ⟨rfl, rfl⟩
    · have h := hF 1 (by norm_num) (by norm_num)
      have h2 := tw 1 (by norm_num)
      exact ⟨h.1.symm.trans h2.1, h.2.symm.trans h2.2⟩
    · have h := hF 2 (by norm_num) (by norm_num)
      have h2 := tw 2 (by norm_num)
      exact ⟨h.1.symm.trans h2.1, h.2.symm.trans h2.2⟩
  · intro j hj
    have h2 := tw (3 + j) (by omega)
    have e : 6 + (3 + j) = 9 + j := by omega
    rw [e] at h2
    rw [← h2.1, ← h2.2]
    interval_cases j
    · simp (disch := omega) only [Ribbon.pairMate_wordX_eq, Ribbon.pairMate_wordY_eq, pairMate_rows,
        pairMate_cols]
      decide
    · simp (disch := omega) only [Ribbon.pairMate_wordX_eq, Ribbon.pairMate_wordY_eq, pairMate_rows,
        pairMate_cols]
      decide
    · obtain ⟨h20x, h20y⟩ := pairMate_word20
      have e1 : 6 * 3 + 2 = 20 := by norm_num
      rw [e1, h20x, h20y]
      simp (disch := omega) only [Ribbon.pairMate_wordX_eq, Ribbon.pairMate_wordY_eq, pairMate_rows,
        pairMate_cols]
      decide

end SkewRestorationClock.Cell
