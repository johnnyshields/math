/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/WindowProfile.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.ProfileWindow
import SkewRestorationClock.Operators.HeadBlocks

/-!
# The head of a window as a profile

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`): a spanning head with no start inside is the full padded inverse of a
profile, and its window selection is the selection of that profile.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon

/-- The selection of a board seen in the window `[a, a + w]`. -/
def winSel {m : ℕ} (a w : ℕ) (hw : a + (w + 1) ≤ m + 1) (C : Finset (Fin (m + 1))) :
    Finset (Fin (w + 1)) :=
  Finset.univ.filter fun j => winEmb a w hw j ∈ C

/-- No column after `0` starts a component, for the sorted pairing of the two selections. -/
def NoStart {w : ℕ} (C I : Finset (Fin (w + 1))) : Prop :=
  ∀ e : C ≃ I, (∀ c d : C, ((c : Fin (w + 1)) : ℕ) < (d : Fin (w + 1)) →
      ((e c : Fin (w + 1)) : ℕ) < ((e d : Fin (w + 1)) : ℕ)) →
    ∀ s : C, 0 < ((s : Fin (w + 1)) : ℕ) → ¬ IsStart e s

/-- **The head of a spanning window with one positive component is a profile.**  If the window
selection of a padded inverse (cut on both sides of the window `[a, a + w]`) contains the column
`0` and the row `w`, and no column after `0` starts a component, then the head block is
`fullPaddedInverse P` for a profile `P` of span `w`, and the window selection is the selection of
`P`. -/
theorem window_profile {m a w : ℕ} (hw0 : 0 < w) (hw : a + (w + 1) ≤ m + 1)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (hc1 : IsCut L a)
    (hc2 : IsCut L (a + (w + 1)))
    (h0 : (0 : Fin (w + 1)) ∈ Finset.univ.filter fun j => winEmb a w hw j ∈ C)
    (hl : Fin.last w ∈ Finset.univ.filter fun j => winEmb a w hw j ∈ I)
    (hstart : ∀ e : (Finset.univ.filter fun j => winEmb a w hw j ∈ C) ≃
        (Finset.univ.filter fun j => winEmb a w hw j ∈ I),
      (∀ c d : (Finset.univ.filter fun j => winEmb a w hw j ∈ C),
        ((c : Fin (w + 1)) : ℕ) < (d : Fin (w + 1)) →
        ((e c : Fin (w + 1)) : ℕ) < ((e d : Fin (w + 1)) : ℕ)) →
      ∀ s : (Finset.univ.filter fun j => winEmb a w hw j ∈ C),
        0 < ((s : Fin (w + 1)) : ℕ) → ¬ IsStart e s) :
    ∃ (n : ℕ) (P : Profile n) (hs : Prof.span P = w),
      blk L a a (w + 1) = hs ▸ Prof.fullPaddedInverse P ∧
      (Finset.univ.filter fun j => winEmb a w hw j ∈ C) = insert 0 (Prof.selC P w) ∧
      (Finset.univ.filter fun j => winEmb a w hw j ∈ I) =
        insert (Fin.last w) (Prof.selI P w) := by
  have hb := isPaddedInverse_blk hL hw hc1 hc2
  obtain ⟨e, he⟩ := exists_sorted_pairing (padded_card_eq hb)
  obtain ⟨n, P, hs, hLh, hCs, hIs⟩ := head_eq_full_of_sorted hw0 hb e he h0 hl (hstart e he)
  exact ⟨n, P, hs, hLh, Prof.head_sets_window P hs _ _ hCs hIs⟩

/-- The selection of a padded inverse is determined by the matrix. -/
theorem padded_sel_unique {m : ℕ} {M L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I C' I' : Finset (Fin (m + 1))} (h : IsPaddedInverse M L C I)
    (h' : IsPaddedInverse M L C' I') : C = C' ∧ I = I' := by
  have key : ∀ {C I C' I' : Finset (Fin (m + 1))}, IsPaddedInverse M L C I →
      IsPaddedInverse M L C' I' → C ⊆ C' ∧ I ⊆ I' := by
    intro C I C' I' h h'
    constructor
    · intro c hc
      by_contra hn
      have h1 := h.left c hc c hc
      simp only [ite_true] at h1
      have : ∑ i ∈ I, L c i * M i c = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [h'.row_eq_zero c hn i, zero_mul]
      rw [this] at h1
      exact zero_ne_one h1
    · intro i hi
      by_contra hn
      have h1 := h.right i hi i hi
      simp only [ite_true] at h1
      have : ∑ c ∈ C, M i c * L c i = 0 :=
        Finset.sum_eq_zero fun c _ => by rw [h'.col_eq_zero c i hn, mul_zero]
      rw [this] at h1
      exact zero_ne_one h1
  exact ⟨(key h h').1.antisymm (key h' h).1, (key h h').2.antisymm (key h' h).2⟩

end SkewRestorationClock.Operators
