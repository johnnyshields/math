-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/SeamWindowSets.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/SeamWindowSets.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/SeamWindowSets.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Contacts.Leading.Assembly

/-!
# The standing data of two windows with one core

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps and zero span remainder"
(`app:empty`, `prop:empty-exit`, case `μ = 1`): "They share a literal core."

A window of span `m` is read off two `0/1` words `a`, `b` on `[1, m)`: its row labels are
`{m} ∪ {b = 1}` and its column labels `{0} ∪ {a = 1}`.  Its zero-free core is
`X = {m} ∪ {a - b = -1}`, `Y = {0} ∪ {a - b = 1}`, and its restored set is `{a = b = 1}`.  Two
windows whose words have the same difference `a - b` share the core; if moreover every partial
sum of `a - b` ending at `m` is at most `0` and the total is `0` (the window heights are at least
those at its end), the two restored sets satisfy the standing data of `thm:contact-rigidity` at
`r = m`, `t = 0` (`window_standing`).  Equal restored sets then give equal words
(`words_eq_of_restored_eq`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset Contacts

/-- The row labels of a window. -/
def winRows (b : ℤ → ℤ) (m : ℤ) : Finset ℤ := insert m ((Ico 1 m).filter (fun k => b k = 1))

/-- The column labels of a window. -/
def winCols (a : ℤ → ℤ) (m : ℤ) : Finset ℤ := insert 0 ((Ico 1 m).filter (fun k => a k = 1))

/-- Two words with values in `{0, 1}` on `[1, m)`. -/
def Bits01 (a b : ℤ → ℤ) (m : ℤ) : Prop :=
  ∀ k ∈ Ico 1 m, (a k = 0 ∨ a k = 1) ∧ (b k = 0 ∨ b k = 1)

variable {a b a' b' : ℤ → ℤ} {m : ℤ}

theorem mem_winRows {k : ℤ} : k ∈ winRows b m ↔ k = m ∨ (1 ≤ k ∧ k < m ∧ b k = 1) := by
  simp [winRows, mem_Ico, and_assoc]

theorem mem_winCols {k : ℤ} : k ∈ winCols a m ↔ k = 0 ∨ (1 ≤ k ∧ k < m ∧ a k = 1) := by
  simp [winCols, mem_Ico, and_assoc]

theorem core_rows_eq (hm : 1 ≤ m) (h : Bits01 a b m) (h' : Bits01 a' b' m)
    (hd : ∀ k ∈ Ico 1 m, a k - b k = a' k - b' k) :
    winRows b m \ winCols a m = winRows b' m \ winCols a' m := by
  ext k
  simp only [mem_sdiff, mem_winRows, mem_winCols]
  by_cases hk : 1 ≤ k ∧ k < m
  · have e := hd k (mem_Ico.2 hk)
    obtain ⟨⟨ha | ha, hb | hb⟩, ⟨ha' | ha', hb' | hb'⟩⟩ := And.intro (h k (mem_Ico.2 hk))
      (h' k (mem_Ico.2 hk)) <;> rw [ha, hb] at e <;> rw [ha', hb'] at e <;> simp_all <;> omega
  · constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact ⟨Or.inl h1, by omega⟩
      · exact absurd ⟨h1.1, h1.2.1⟩ hk
    · rintro ⟨h1 | h1, h2⟩
      · exact ⟨Or.inl h1, by omega⟩
      · exact absurd ⟨h1.1, h1.2.1⟩ hk

theorem core_cols_eq (hm : 1 ≤ m) (h : Bits01 a b m) (h' : Bits01 a' b' m)
    (hd : ∀ k ∈ Ico 1 m, a k - b k = a' k - b' k) :
    winCols a m \ winRows b m = winCols a' m \ winRows b' m := by
  ext k
  simp only [mem_sdiff, mem_winRows, mem_winCols]
  by_cases hk : 1 ≤ k ∧ k < m
  · have e := hd k (mem_Ico.2 hk)
    obtain ⟨⟨ha | ha, hb | hb⟩, ⟨ha' | ha', hb' | hb'⟩⟩ := And.intro (h k (mem_Ico.2 hk))
      (h' k (mem_Ico.2 hk)) <;> rw [ha, hb] at e <;> rw [ha', hb'] at e <;> simp_all <;> omega
  · constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact ⟨Or.inl h1, by omega⟩
      · exact absurd ⟨h1.1, h1.2.1⟩ hk
    · rintro ⟨h1 | h1, h2⟩
      · exact ⟨Or.inl h1, by omega⟩
      · exact absurd ⟨h1.1, h1.2.1⟩ hk

theorem restored_sub (hm : 1 ≤ m) {k : ℤ} (hk : k ∈ winRows b m ∩ winCols a m) : 1 ≤ k ∧ k < m := by
  rw [mem_inter, mem_winRows, mem_winCols] at hk
  rcases hk with ⟨h1 | h1, h2 | h2⟩ <;> omega

/-- The number of labels of a `0/1` word on an interval is the sum of the word. -/
theorem card_filter_eq_sum {s : Finset ℤ} {c : ℤ → ℤ} (h : ∀ k ∈ s, c k = 0 ∨ c k = 1) :
    ((s.filter (fun k => c k = 1)).card : ℤ) = ∑ k ∈ s, c k := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rcases h k hk with e | e <;> simp [e]

theorem filter_Ico_ge {x : ℤ} (hx : 1 ≤ x) (p : ℤ → Prop) [DecidablePred p] :
    ((Ico 1 m).filter p).filter (fun y => x ≤ y) = (Ico x m).filter p := by
  ext y; simp only [mem_filter, mem_Ico]; constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨⟨h4, h2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨by omega, h2⟩, h3⟩, h1⟩

theorem cnt_winRows {x : ℤ} (hx : 1 ≤ x) (hxm : x ≤ m) (h : Bits01 a b m) :
    (cnt (winRows b m) x : ℤ) = 1 + ∑ k ∈ Ico x m, b k := by
  unfold cnt winRows
  rw [filter_insert]
  simp only [hxm, ↓reduceIte]
  rw [card_insert_of_notMem (by simp), filter_Ico_ge hx]
  push_cast
  rw [card_filter_eq_sum fun k hk => (h k (by rw [mem_Ico] at hk ⊢; omega)).2]
  ring

theorem cnt_winCols {x : ℤ} (hx : 1 ≤ x) (h : Bits01 a b m) :
    (cnt (winCols a m) x : ℤ) = ∑ k ∈ Ico x m, a k := by
  unfold cnt winCols
  have hx0 : ¬ x ≤ 0 := by omega
  rw [filter_insert]
  simp only [hx0, ↓reduceIte]
  rw [filter_Ico_ge hx]
  rw [card_filter_eq_sum fun k hk => (h k (by rw [mem_Ico] at hk ⊢; omega)).1]

theorem card_winRows (hm : 1 ≤ m) (h : Bits01 a b m) :
    ((winRows b m).card : ℤ) = 1 + ∑ k ∈ Ico 1 m, b k := by
  have : (winRows b m).filter (fun y => 1 ≤ y) = winRows b m := by
    rw [filter_eq_self]; intro y hy; rw [mem_winRows] at hy; omega
  have e := cnt_winRows (le_refl 1) hm h
  unfold cnt at e; rwa [this] at e

theorem card_winCols (h : Bits01 a b m) :
    ((winCols a m).card : ℤ) = 1 + ∑ k ∈ Ico 1 m, a k := by
  unfold winCols
  rw [card_insert_of_notMem (by simp)]
  push_cast
  rw [card_filter_eq_sum fun k hk => (h k hk).1]
  ring

theorem cnt_union_disj {S T : Finset ℤ} (hd : Disjoint S T) (x : ℤ) :
    cnt (S ∪ T) x = cnt S x + cnt T x := by
  unfold cnt; rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hd)]

/-- **The standing data of two windows with one core.** -/
theorem window_standing (hm : 1 ≤ m) (h : Bits01 a b m) (h' : Bits01 a' b' m)
    (hd : ∀ k ∈ Ico 1 m, a k - b k = a' k - b' k)
    (hpos : ∀ x, 1 ≤ x → x ≤ m → ∑ k ∈ Ico x m, (a k - b k) ≤ 0)
    (htot : ∑ k ∈ Ico 1 m, (a k - b k) = 0) :
    StandingF (winRows b m \ winCols a m) (winCols a m \ winRows b m)
        (winRows b m ∩ winCols a m) (winRows b' m ∩ winCols a' m) m m 0 ∧
      (∀ z ∈ (winRows b m ∩ winCols a m) \ (winRows b' m ∩ winCols a' m) ∪
          (winRows b' m ∩ winCols a' m) \ (winRows b m ∩ winCols a m), 0 < z ∧ z < m) ∧
      (winRows b m \ winCols a m) ∪ (winRows b m ∩ winCols a m) = winRows b m ∧
      (winCols a m \ winRows b m) ∪ (winRows b m ∩ winCols a m) = winCols a m ∧
      (winRows b m \ winCols a m) ∪ (winRows b' m ∩ winCols a' m) = winRows b' m ∧
      (winCols a m \ winRows b m) ∪ (winRows b' m ∩ winCols a' m) = winCols a' m := by
  set R := winRows b m
  set C := winCols a m
  set R' := winRows b' m
  set C' := winCols a' m
  have eX : R \ C = R' \ C' := core_rows_eq hm h h' hd
  have eY : C \ R = C' \ R' := core_cols_eq hm h h' hd
  have u1 : R \ C ∪ R ∩ C = R := sdiff_union_inter R C
  have u2 : C \ R ∪ R ∩ C = C := by rw [inter_comm]; exact sdiff_union_inter C R
  have u3 : R \ C ∪ R' ∩ C' = R' := by rw [eX]; exact sdiff_union_inter R' C'
  have u4 : C \ R ∪ R' ∩ C' = C' := by rw [eY, inter_comm]; exact sdiff_union_inter C' R'
  have hmR : ∀ {b : ℤ → ℤ}, m ∈ winRows b m := fun {_} => mem_winRows.2 (Or.inl rfl)
  have h0C : ∀ {a : ℤ → ℤ}, (0 : ℤ) ∈ winCols a m := fun {_} => mem_winCols.2 (Or.inl rfl)
  have dXY : Disjoint (R \ C) (C \ R) := by
    rw [disjoint_left]; intro x h1 h2; exact (mem_sdiff.1 h2).2 (mem_sdiff.1 h1).1
  have dZ : ∀ (R C : Finset ℤ), Disjoint (R ∩ C) (R \ C ∪ C \ R) := by
    intro R C
    rw [disjoint_left]; intro x h1 h2
    rcases mem_union.1 h2 with h2 | h2
    · exact (mem_sdiff.1 h2).2 (mem_inter.1 h1).2
    · exact (mem_sdiff.1 h2).2 (mem_inter.1 h1).1
  -- the heights of the core
  have hH : Heights (R \ C) (C \ R) m := by
    have dR : Disjoint (R \ C) (R ∩ C) := disjoint_sdiff_inter R C
    have dC : Disjoint (C \ R) (R ∩ C) := by rw [inter_comm]; exact disjoint_sdiff_inter C R
    refine ⟨?_, fun x hx => ?_, fun y hy => ?_, fun x h1 h2 => ?_⟩
    · have c1 := card_union_of_disjoint dR
      have c2 := card_union_of_disjoint dC
      rw [u1] at c1
      rw [u2] at c2
      have r1 := card_winRows hm h
      have r2 := card_winCols (b := b) h
      have s : ∑ k ∈ Ico 1 m, (a k - b k) = ∑ k ∈ Ico 1 m, a k - ∑ k ∈ Ico 1 m, b k :=
        sum_sub_distrib ..
      change ((winRows b m).card : ℤ) = _ at r1
      change ((winCols a m).card : ℤ) = _ at r2
      have : (R.card : ℤ) = C.card := by
        change ((winRows b m).card : ℤ) = (winCols a m).card; rw [r1, r2]; linarith
      omega
    · have := (mem_sdiff.1 hx).1; rw [mem_winRows] at this; omega
    · have := (mem_sdiff.1 hy).1; rw [mem_winCols] at this; omega
    · have c1 := cnt_union_disj dR x
      have c2 := cnt_union_disj dC x
      rw [u1] at c1
      rw [u2] at c2
      have r1 := cnt_winRows h1 h2 h
      have r2 := cnt_winCols (b := b) h1 h
      have s : ∑ k ∈ Ico x m, (a k - b k) = ∑ k ∈ Ico x m, a k - ∑ k ∈ Ico x m, b k :=
        sum_sub_distrib ..
      have hp := hpos x h1 h2
      change (cnt (winRows b m) x : ℤ) = _ at r1
      change (cnt (winCols a m) x : ℤ) = _ at r2
      have e1 : (cnt R x : ℤ) = cnt (R \ C) x + cnt (R ∩ C) x := by exact_mod_cast c1
      have e2 : (cnt C x : ℤ) = cnt (C \ R) x + cnt (R ∩ C) x := by exact_mod_cast c2
      change (cnt (winRows b m) x : ℤ) = _ at e1
      change (cnt (winCols a m) x : ℤ) = _ at e2
      have : (cnt (C \ R) x : ℤ) + 1 ≤ cnt (R \ C) x := by linarith
      exact_mod_cast this
  refine ⟨⟨⟨hH, dXY, dZ R C, le_rfl, by omega, le_rfl, by rw [u1]; exact hmR,
      by rw [u2]; exact h0C⟩, by rw [eX, eY]; exact dZ R' C', by rw [u3]; exact hmR,
      by rw [u4]; exact h0C⟩, fun z hz => ?_, u1, u2, u3, u4⟩
  rcases mem_union.1 hz with hz | hz
  · have := restored_sub hm (mem_sdiff.1 hz).1; omega
  · have := restored_sub hm (mem_sdiff.1 hz).1; omega

/-- **Equal restored sets give equal words.** -/
theorem words_eq_of_restored_eq (h : Bits01 a b m) (h' : Bits01 a' b' m)
    (hd : ∀ k ∈ Ico 1 m, a k - b k = a' k - b' k)
    (hZ : winRows b m ∩ winCols a m = winRows b' m ∩ winCols a' m) :
    ∀ k ∈ Ico 1 m, a k = a' k ∧ b k = b' k := by
  intro k hk
  have e := hd k hk
  have hz : k ∈ winRows b m ∩ winCols a m ↔ k ∈ winRows b' m ∩ winCols a' m := by rw [hZ]
  rw [mem_Ico] at hk
  simp only [mem_inter, mem_winRows, mem_winCols] at hz
  obtain ⟨⟨ha | ha, hb | hb⟩, ⟨ha' | ha', hb' | hb'⟩⟩ := And.intro (h k (mem_Ico.2 hk))
    (h' k (mem_Ico.2 hk)) <;> rw [ha, hb, ha', hb'] at e ⊢ <;> rw [ha, hb, ha', hb'] at hz <;>
    first | (constructor <;> rfl) | omega

end SkewRibbonPeriod
