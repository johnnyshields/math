/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/WordCut.lean (cited clock)
import SkewRestorationClock.Operators.WordLink
import SkewRestorationClock.Domino.Cut

/-!
# The cut condition from the height of the closed word

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, `lem:strip`, "the strip has a cut after each band") through the closed words of
`sec:clock`.

For a profile `P` of span `m` and `p < m`, the proper square has equally many selected rows and
columns in `[0, p]` exactly when the height of the closed word at `p` is `1`
(`cut_iff_heightB`).  Together with `Cut.stripEquivariant_of_cut` this gives translation
equivariance of the strip projection from a cut in the word.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators Finset

variable {n : ℕ} (P : Profile n)

private theorem word_01 (k : ℕ) :
    (wordX P.cells k = 0 ∨ wordX P.cells k = 1) ∧ (wordY P.cells k = 0 ∨ wordY P.cells k = 1) := by
  constructor
  · rw [Prof.wordX_cells]; split_ifs <;> simp
  · rw [Prof.wordY_cells]; split_ifs <;> simp

/-- The proper selected rows are the positions `k ≠ m` with `X_B k = 1`. -/
theorem mem_properRow_iff (i : Fin (Prof.span P + 1)) :
    i ∈ Finset.univ.image (Prof.properRow P) ↔
      wordX P.cells i = 1 ∧ i ≠ Fin.last (Prof.span P) := by
  have h1 := Prof.image_rowIdx P
  have h2 := Prof.image_rowIdx_eq_wordX P
  have hl := Prof.properPadded_last_notMem P
  constructor
  · intro h
    have : i ∈ Finset.univ.image (Prof.rowIdx P) := by rw [h1]; exact Finset.mem_insert_of_mem h
    rw [h2] at this
    exact ⟨(Finset.mem_filter.mp this).2, fun e => hl (e ▸ h)⟩
  · rintro ⟨hx, hne⟩
    have : i ∈ Finset.univ.image (Prof.rowIdx P) := by
      rw [h2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    rw [h1] at this
    exact (Finset.mem_insert.mp this).resolve_left hne

/-- The proper selected columns are the positions `k ≠ 0` with `Y_B k = 1`. -/
theorem mem_properCol_iff (i : Fin (Prof.span P + 1)) :
    i ∈ Finset.univ.image (Prof.properCol P) ↔ wordY P.cells i = 1 ∧ i ≠ 0 := by
  have h1 := Prof.image_colIdx P
  have h2 := Prof.image_colIdx_eq_wordY P
  have hl := Prof.properPadded_zero_notMem P
  constructor
  · intro h
    have : i ∈ Finset.univ.image (Prof.colIdx P) := by rw [h1]; exact Finset.mem_insert_of_mem h
    rw [h2] at this
    exact ⟨(Finset.mem_filter.mp this).2, fun e => hl (e ▸ h)⟩
  · rintro ⟨hx, hne⟩
    have : i ∈ Finset.univ.image (Prof.colIdx P) := by
      rw [h2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    rw [h1] at this
    exact (Finset.mem_insert.mp this).resolve_left hne

/-- Counting the selected rows in `[0, p]`. -/
theorem card_rows_le {p : ℕ} (hp : p < Prof.span P) :
    ((Finset.univ.image (Prof.properRow P)).filter fun i : Fin (Prof.span P + 1) =>
        (i : ℕ) ≤ p).card =
      ((Finset.range (p + 1)).filter fun k => wordX P.cells k = 1).card := by
  refine Finset.card_bij (fun a _ => (a : ℕ)) ?_ ?_ ?_
  · intro a ha
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ((mem_properRow_iff P a).mp h1).1⟩
  · intro a _ b _ h; exact Fin.ext h
  · intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_filter.mp hk
    have hk' : k < Prof.span P + 1 := by have := Finset.mem_range.mp hk1; omega
    refine ⟨⟨k, hk'⟩, Finset.mem_filter.mpr ⟨(mem_properRow_iff P _).mpr ⟨hk2, ?_⟩, ?_⟩, rfl⟩
    · intro e; have := congrArg Fin.val e; simp at this; have := Finset.mem_range.mp hk1; omega
    · exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk1)

/-- Counting the selected columns in `[0, p]`, the position `0` being excluded. -/
theorem card_cols_le {p : ℕ} (hp : p < Prof.span P) :
    ((Finset.univ.image (Prof.properCol P)).filter fun i : Fin (Prof.span P + 1) =>
        (i : ℕ) ≤ p).card =
      ((Finset.range (p + 1)).filter fun k => wordY P.cells k = 1 ∧ k ≠ 0).card := by
  refine Finset.card_bij (fun a _ => (a : ℕ)) ?_ ?_ ?_
  · intro a ha
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ha
    obtain ⟨hy, hne⟩ := (mem_properCol_iff P a).mp h1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hy,
      fun e => hne (Fin.ext e)⟩
  · intro a _ b _ h; exact Fin.ext h
  · intro k hk
    obtain ⟨hk1, hk2, hk3⟩ := Finset.mem_filter.mp hk
    have hk' : k < Prof.span P + 1 := by have := Finset.mem_range.mp hk1; omega
    refine ⟨⟨k, hk'⟩, Finset.mem_filter.mpr ⟨(mem_properCol_iff P _).mpr ⟨hk2, ?_⟩, ?_⟩, rfl⟩
    · intro e; exact hk3 (congrArg Fin.val e)
    · exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk1)

/-- **The cut condition is the height `1` of the closed word.**  For `p < m`, the proper square
of `P` has equally many selected rows and columns in `[0, p]` exactly when `H_B(p) = 1`. -/
theorem cut_iff_heightB {p : ℕ} (hp : p < Prof.span P) :
    ((Finset.univ.image (Prof.properRow P)).filter fun i : Fin (Prof.span P + 1) =>
        (i : ℕ) ≤ p).card =
      ((Finset.univ.image (Prof.properCol P)).filter fun i : Fin (Prof.span P + 1) =>
        (i : ℕ) ≤ p).card ↔ heightB P.cells p = 1 := by
  rw [card_rows_le P hp, card_cols_le P hp]
  set a := ((Finset.range (p + 1)).filter fun k => wordX P.cells k = 1).card with ha
  set c := ((Finset.range (p + 1)).filter fun k => wordY P.cells k = 1 ∧ k ≠ 0).card with hc
  have hY : ∑ k ∈ Finset.range (p + 1), wordY P.cells k = c + 1 := by
    have e1 : ∑ k ∈ Finset.range (p + 1), wordY P.cells k =
        ((Finset.range (p + 1)).filter fun k => wordY P.cells k = 1).card := by
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      rcases (word_01 P k).2 with h | h <;> simp [h]
    have e2 : (Finset.range (p + 1)).filter (fun k => wordY P.cells k = 1) =
        insert 0 ((Finset.range (p + 1)).filter fun k => wordY P.cells k = 1 ∧ k ≠ 0) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hk : k = 0
        · exact Or.inl hk
        · exact Or.inr ⟨h1, h2, hk⟩
      · rintro (rfl | ⟨h1, h2, h3⟩)
        · exact ⟨by omega, by simp [wordY_zero]⟩
        · exact ⟨h1, h2⟩
    rw [e1, e2, Finset.card_insert_of_notMem (by simp)]
    push_cast; ring
  have hX : ∑ k ∈ Finset.range (p + 1), wordX P.cells k = a := by
    rw [ha, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases (word_01 P k).1 with h | h <;> simp [h]
  have hH : heightB P.cells p = ((c : ℤ) + 1) - a := by
    unfold heightB wordHeight
    rw [Finset.sum_sub_distrib, hY, hX]
  rw [hH]
  omega

/-- **Translation equivariance of the neutral projection of a profile from the cut in its word.**
If `H_B(p) = 1` and `p < m`, the projection `P = M_{1/U} L M_V` of the proper padded inverse of the
profile satisfies `StripEquivariant`. -/
theorem stripEquivariant_of_heightB {p : ℕ} (hp : p < Prof.span P) (hh : heightB P.cells p = 1) :
    StripEquivariant (Prof.span P) p hp.le
      (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) :=
  stripEquivariant_of_cut hp.le (Prof.isPaddedInverse_properPaddedInverse P)
    (Prof.properPadded_zero_notMem P) ((cut_iff_heightB P hp).mpr hh) _

end SkewRestorationClock.Domino
