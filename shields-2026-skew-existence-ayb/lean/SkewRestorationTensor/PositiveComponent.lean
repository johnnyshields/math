/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/PositiveComponent.lean (cited tensor)
import SkewRestorationTensor.ProjectionFlags

/-!
# Positive components between cuts

A positive component of the weak proper word is the full word of a connected diagram.
Subtracting the baseline height one turns the component endpoints into the two true caps.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Words

/-- A positive component between two height-one cuts is a closed word on its own interval. -/
theorem closed_word_of_positive_component {N a b : ℕ} {X Y : ℕ → ℤ}
    (h : ClosedWord N X Y) (ha : 0 < a) (hab : a < b) (hb : b < N)
    (hlow : wordHeight X Y (a - 1) = 1) (hhigh : wordHeight X Y b = 1)
    (hpos : ∀ k, a ≤ k → k < b → 1 < wordHeight X Y k) :
    ClosedWord (b - a) (fun k => X (a + k)) (fun k => Y (a + k)) := by
  let X' (k : ℕ) := X (a + k)
  let Y' (k : ℕ) := Y (a + k)
  have height (k : ℕ) : wordHeight X' Y' k = wordHeight X Y (a + k) - 1 := by
    have hw := sum_window X Y (a - 1) (k + 1)
    rw [show a - 1 + 1 = a by omega, show a - 1 + (k + 1) = a + k by omega, hlow] at hw
    exact hw
  change ClosedWord (b - a) X' Y'
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · have haH := hpos a le_rfl hab
    have haD := (height 0).symm
    rw [wordHeight_zero] at haD
    simp only [X', Y', add_zero] at haD ⊢
    obtain ⟨hX, hY⟩ := h.binary_le (k := a) (by omega)
    rcases hX with hX | hX <;> rcases hY with hY | hY <;> constructor <;> omega
  · have hprev := hpos (b - 1) (by omega) (by omega)
    have he := wordHeight_succ X Y (b - 1)
    rw [show b - 1 + 1 = b by omega, hhigh] at he
    change Y (a + (b - a)) = 0 ∧ X (a + (b - a)) = 1
    rw [show a + (b - a) = b by omega]
    obtain ⟨hX, hY⟩ := h.binary_le (k := b) hb.le
    rcases hX with hX | hX <;> rcases hY with hY | hY <;> constructor <;> omega
  · intro k _ hk
    exact h.binary_le (k := a + k) (by omega)
  · intro k hk
    rw [height]
    have hp := hpos (a + k) (by omega) (by omega)
    omega
  · rw [height, show a + (b - a) = b by omega, hhigh, sub_self]

/-- The window of a positive component is realized by an actual connected skew diagram. -/
theorem exists_diagram_of_positive_component {N a b : ℕ} {X Y : ℕ → ℤ}
    (h : ClosedWord N X Y) (ha : 0 < a) (hab : a < b) (hb : b < N)
    (hlow : wordHeight X Y (a - 1) = 1) (hhigh : wordHeight X Y b = 1)
    (hpos : ∀ k, a ≤ k → k < b → 1 < wordHeight X Y k) :
    ∃ B : Diagram, IsConnectedSkew B ∧ span B = b - a ∧
      ∀ k, k ≤ b - a → wordX B k = X (a + k) ∧ wordY B k = Y (a + k) := by
  obtain ⟨B, hB, hspan, hword, -⟩ :=
    exists_connectedSkew_of_closedWord
      (closed_word_of_positive_component h ha hab hb hlow hhigh hpos)
  exact ⟨B, hB, hspan, hword⟩

open SkewRestorationClock.Operators

/-- An internal interval with no height-one cut lies in a positive component. The nearest
height-one cuts supply the connected diagram of that component. -/
theorem enclosed_positive_component {n : ℕ} (P : Profile n) {r c : Fin (Prof.span P + 1)}
    (hr : 0 < (r : ℕ)) (hrc : r < c) (hc : (c : ℕ) < Prof.span P)
    (noCut : ∀ k : ℕ, (r : ℕ) ≤ k → k < (c : ℕ) → heightB P.cells k ≠ 1) :
    ∃ a b, 0 < a ∧ a ≤ (r : ℕ) ∧ (c : ℕ) ≤ b ∧ b < Prof.span P ∧
      heightB P.cells (a - 1) = 1 ∧ heightB P.cells b = 1 ∧
      (∀ k, a ≤ k → k < b → 1 < heightB P.cells k) ∧
      ∃ B : Diagram, IsConnectedSkew B ∧ span B = b - a ∧
        ∀ k, k ≤ b - a →
          wordX B k = wordX P.cells (a + k) ∧ wordY B k = wordY P.cells (a + k) := by
  let m := Prof.span P
  have hs : span P.cells = m := by simpa [m, Prof.span] using congrArg Int.toNat P.span_cells
  have hword : ClosedWord m (wordX P.cells) (wordY P.cells) := hs ▸
    closedWord_wordX_wordY P.isConnectedSkew_cells
  let left := (Finset.range (r : ℕ)).filter (fun k => heightB P.cells k = 1)
  let right := (Finset.Ico (c : ℕ) m).filter (fun k => heightB P.cells k = 1)
  have hleft : left.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hr, hword.height_first⟩⟩
  have hright : right.Nonempty := ⟨m - 1, Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hword.height_pred⟩⟩
  let a := left.max' hleft
  let b := right.min' hright
  have ha := Finset.mem_filter.mp (Finset.max'_mem left hleft)
  have hb := Finset.mem_filter.mp (Finset.min'_mem right hright)
  have har : a < (r : ℕ) := Finset.mem_range.mp ha.1
  have hb' : (c : ℕ) ≤ b ∧ b < m := Finset.mem_Ico.mp hb.1
  have hlow : heightB P.cells (a + 1 - 1) = 1 := by simpa using ha.2
  have hpositive : ∀ k, a + 1 ≤ k → k < b → 1 < heightB P.cells k := by
    intro k hk hkb
    have hkpos : 0 < heightB P.cells k := hword.height_pos k (hkb.trans hb'.2)
    suffices he : heightB P.cells k ≠ 1 by omega
    intro he
    by_cases hl : k < (r : ℕ)
    · have hm : k ∈ left := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl, he⟩
      exact (Nat.not_le_of_lt hk) (Finset.le_max' left _ hm)
    · by_cases hg : (c : ℕ) ≤ k
      · have hm : k ∈ right :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hg, hkb.trans hb'.2⟩, he⟩
        exact (Nat.not_le_of_lt hkb) (Finset.min'_le right _ hm)
      · exact noCut k (Nat.le_of_not_gt hl) (Nat.lt_of_not_ge hg) he
  have ha' : a + 1 < b := by
    have := Fin.lt_def.mp hrc
    omega
  exact ⟨a + 1, b, by omega, by omega, hb'.1, hb'.2, hlow, hb.2, hpositive,
    exists_diagram_of_positive_component hword (by omega) ha' hb'.2 hlow hb.2 hpositive⟩

/-- Every nonzero internal upper entry of the actual proper projection lies in a positive
component. -/
theorem proper_entry_positive_component {n : ℕ} (P : Profile n) {r c : Fin (Prof.span P + 1)}
    (hr : 0 < (r : ℕ)) (hrc : r < c) (hc : (c : ℕ) < Prof.span P)
    (hne : projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries r c ≠ 0) :
    ∃ a b, 0 < a ∧ a ≤ (r : ℕ) ∧ (c : ℕ) ≤ b ∧ b < Prof.span P ∧
      heightB P.cells (a - 1) = 1 ∧ heightB P.cells b = 1 ∧
      (∀ k, a ≤ k → k < b → 1 < heightB P.cells k) ∧
      ∃ B : Diagram, IsConnectedSkew B ∧ span B = b - a ∧
        ∀ k, k ≤ b - a →
          wordX B k = wordX P.cells (a + k) ∧ wordY B k = wordY P.cells (a + k) := by
  apply enclosed_positive_component P hr hrc hc
  intro k hk hk' he
  exact hne (proper_proj_crossing_zero P (hk'.trans hc) he hk hk')

end SkewRestorationTensor
