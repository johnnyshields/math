/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2PrivShift
import SkewRestorationClock.Compensation.Comp2PrivCount
import SkewRestorationClock.Compensation.Comp2PrivIntExt

/-!
# `prop:private-period`, (3) implies (2), for a reading with period `d = p`

A neutral reading with `|C| = |I|` and the cut before `p` (`0 ∈ C ↔ 0 ∈ I`; this is exactly the
template at `d = p`, `template_p_iff_cut`) has period `p` at every signed reach on the private rows:

* `reading_entry_zero`: `P(i, 0) = 0`;
* `reading_entry_shift`: `P(i, j + p) = P(i - p, j)` for `j > 0` (zero for `i < p`);
* `reading_entry_p`: `P(i, p) = [0 ∈ C][i = p]`;
* `cond2_of_cut`: `Cond2 p g p P` for every `g ∣ p`.

The proof uses the padded-inverse structure of the prefix `m = M p` of the reading
(`Comp2PrivShift`) and the translation lemma for the integer extension (`Comp2PrivIntExt`).
The general template at `d ∣ p` is `Comp2PrivFold`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Domino

section Selections

/-- The selected input positions `k ≠ 0` with `k mod p ∈ C` on the prefix `[0, m]`. -/
def selCols (D : NeutralReading) (m : ℕ) : Finset (Fin (m + 1)) :=
  Finset.univ.filter fun k : Fin (m + 1) => k ≠ 0 ∧ (k : ℕ) % D.p ∈ D.C

/-- The prohibited output positions `k ≠ 0` with `k mod p ∈ I` on the prefix `[0, m]`. -/
def selRows (D : NeutralReading) (m : ℕ) : Finset (Fin (m + 1)) :=
  Finset.univ.filter fun k : Fin (m + 1) => k ≠ 0 ∧ (k : ℕ) % D.p ∈ D.I

variable (D : NeutralReading) (m : ℕ)

theorem mem_selCols {k : Fin (m + 1)} : k ∈ selCols D m ↔ k ≠ 0 ∧ (k : ℕ) % D.p ∈ D.C := by
  simp [selCols]

theorem mem_selRows {k : Fin (m + 1)} : k ∈ selRows D m ↔ k ≠ 0 ∧ (k : ℕ) % D.p ∈ D.I := by
  simp [selRows]

theorem selCols_shift : ∀ c ∈ selCols D m, ∀ k : Fin (m + 1), (k : ℕ) = c + D.p →
    k ∈ selCols D m := by
  intro c hc k hk
  rw [mem_selCols] at hc ⊢
  refine ⟨?_, ?_⟩
  · intro h
    have h1 : (k : ℕ) = 0 := by simp [h]
    have hp := D.hp
    omega
  · rw [hk, Nat.add_mod_right]; exact hc.2

theorem selRows_shift : ∀ k ∈ selRows D m, ∀ k' : Fin (m + 1), (k' : ℕ) + D.p = k →
    k' ≠ 0 → k' ∈ selRows D m := by
  intro k hk k' h hk'
  rw [mem_selRows] at hk ⊢
  refine ⟨hk', ?_⟩
  have := hk.2
  rw [← h, Nat.add_mod_right] at this
  exact this

theorem selCols_p (h : 0 ∈ D.C) : ∀ k : Fin (m + 1), (k : ℕ) = D.p → k ∈ selCols D m := by
  intro k hk
  rw [mem_selCols]
  refine ⟨?_, ?_⟩
  · intro h0
    have h1 : (k : ℕ) = 0 := by simp [h0]
    have hp := D.hp
    omega
  · rw [hk, Nat.mod_self]; exact h

theorem selRows_p_not (h : 0 ∉ D.I) : ∀ k : Fin (m + 1), (k : ℕ) = D.p → k ∉ selRows D m := by
  intro k hk hmem
  rw [mem_selRows] at hmem
  rw [hk, Nat.mod_self] at hmem
  exact h hmem.2

theorem selections_balanced (hbal : D.C.card = D.I.card) (M : ℕ) :
    (selCols D (M * D.p)).card = (selRows D (M * D.p)).card := by
  unfold selCols selRows
  rw [card_filter_periodic D.hp D.C D.hC M, card_filter_periodic D.hp D.I D.hI M, hbal]

/-- The data of a reading at a large balanced prefix. -/
theorem reading_at (hbal : D.C.card = D.I.card) (N : ℕ) :
    ∃ m, N ≤ m ∧ ∃ (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (u : LambdaField⟦X⟧),
      IsPaddedInverse (mulMat m jtSeries) L (selCols D m) (selRows D m) ∧
      IsStripSignal m (selCols D m) (selRows D m) jtSeries u ∧
      ∀ i j : Fin (m + 1), D.P i j = projOpOf L jtSeries u i j := by
  refine ⟨(N + 1) * D.p, ?_, ?_⟩
  · have := D.hp
    nlinarith
  · exact D.spec _ (selections_balanced D hbal (N + 1))

/-- The data of a reading at a large balanced prefix `m`, a multiple of the period. -/
theorem reading_at' (hbal : D.C.card = D.I.card) (N : ℕ) :
    ∃ m, N ≤ m ∧ D.p ∣ m ∧
      ∃ (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (u : LambdaField⟦X⟧),
      IsPaddedInverse (mulMat m jtSeries) L (selCols D m) (selRows D m) ∧
      IsStripSignal m (selCols D m) (selRows D m) jtSeries u ∧
      ∀ i j : Fin (m + 1), D.P i j = projOpOf L jtSeries u i j := by
  refine ⟨(N + 1) * D.p, ?_, dvd_mul_left _ _, ?_⟩
  · have := D.hp
    nlinarith
  · exact D.spec _ (selections_balanced D hbal (N + 1))

end Selections

section Entries

variable (D : NeutralReading)

/-- `P(i, 0) = 0`. -/
theorem reading_entry_zero (hbal : D.C.card = D.I.card) (i : ℕ) : D.P i 0 = 0 := by
  obtain ⟨m, hm, L, u, hL, hs, hrel⟩ := reading_at D hbal i
  have h := hrel ⟨i, by omega⟩ 0
  rw [projOpOf_entry_zero hL hs] at h
  simpa using h

/-- `P(i, j + p) = P(i - p, j)` for `j > 0`, zero for `i < p`. -/
theorem reading_entry_shift (hbal : D.C.card = D.I.card) (i j : ℕ) (hj : 0 < j) :
    D.P i (j + D.p) = if D.p ≤ i then D.P (i - D.p) j else 0 := by
  obtain ⟨m, hm, L, u, hL, hs, hrel⟩ := reading_at D hbal (i + j + D.p)
  have h := projOpOf_entry_shift hL hs D.p (selCols_shift D m) (selRows_shift D m)
    ⟨j, by omega⟩ ⟨j + D.p, by omega⟩ hj rfl ⟨i, by omega⟩
  have e1 := hrel ⟨i, by omega⟩ ⟨j + D.p, by omega⟩
  by_cases hip : D.p ≤ i
  · rw [dif_pos hip] at h
    rw [if_pos hip]
    have e2 := hrel ⟨i - D.p, by omega⟩ ⟨j, by omega⟩
    exact e1.trans (h.trans e2.symm)
  · rw [dif_neg hip] at h
    rw [if_neg hip]
    exact e1.trans h

/-- `P(i, p) = [0 ∈ C][i = p]` (given the cut `0 ∈ C ↔ 0 ∈ I`). -/
theorem reading_entry_p (hbal : D.C.card = D.I.card) (hcut : 0 ∈ D.C ↔ 0 ∈ D.I) (i : ℕ) :
    D.P i D.p = if 0 ∈ D.C then (if i = D.p then 1 else 0) else 0 := by
  obtain ⟨m, hm, L, u, hL, hs, hrel⟩ := reading_at D hbal (i + D.p)
  have e1 := hrel ⟨i, by omega⟩ ⟨D.p, by omega⟩
  by_cases h0 : 0 ∈ D.C
  · have h := projOpOf_entry_shift_zero_of_mem hL hs D.p (selCols_shift D m)
      (selCols_p D m h0) ⟨D.p, by omega⟩ rfl ⟨i, by omega⟩
    rw [if_pos h0]
    rw [e1, h]
    simp [Fin.ext_iff]
  · have h0I : 0 ∉ D.I := fun h => h0 (hcut.mpr h)
    have h := projOpOf_entry_shift_zero_of_not_mem hL hs D.p (selRows_shift D m)
      (selRows_p_not D m h0I) ⟨D.p, by omega⟩ rfl ⟨i, by omega⟩
    rw [if_neg h0]
    exact e1.trans h

/-- **(3) implies (2) at `d = p`:** a balanced reading with the cut before `p` has period `p` on the
private rows at every signed reach. -/
theorem cond2_of_cut (hbal : D.C.card = D.I.card) (hcut : 0 ∈ D.C ↔ 0 ∈ D.I) (g : ℕ)
    (hg : g ∣ D.p) : Cond2 D.p g D.p D.P := by
  refine cond2_of_period D.hp D.P ?_ ?_ ?_ g hg
  · intro a b hb
    rw [reading_entry_shift D hbal (a + D.p) b hb, if_pos (by omega), Nat.add_sub_cancel]
  · intro a ha
    rw [reading_entry_p D hbal hcut (a + D.p), reading_entry_zero D hbal a]
    split_ifs with h0 h1
    · exact absurd (by omega : a = 0) (fun h => ha (h ▸ dvd_zero _))
    · rfl
    · rfl
  · intro r c hr hc
    obtain ⟨b, rfl⟩ : ∃ b, c = b + D.p := ⟨c - D.p, by omega⟩
    by_cases hb : b = 0
    · subst hb
      rw [Nat.zero_add, reading_entry_p D hbal hcut r]
      have : r ≠ D.p := by omega
      simp [this]
    · rw [reading_entry_shift D hbal r b (Nat.pos_of_ne_zero hb), if_neg (by omega)]

end Entries

section TemplateCut

variable (D : NeutralReading)

theorem template_p_card :
    (maskIn D D.p).card + (maskOut D D.p).card =
      D.C.card + (if 0 ∈ D.C then 0 else 1) + (D.p - D.I.card) + (if 0 ∈ D.I then 1 else 0) := by
  have hC : D.C.image (fun r => r % D.p) = D.C := by
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨r, hr, rfl⟩
      rw [Nat.mod_eq_of_lt (D.hC r hr)]; exact hr
    · intro hx; exact ⟨x, hx, Nat.mod_eq_of_lt (D.hC x hx)⟩
  have hI : (Finset.range D.p \ D.I).image (fun r => r % D.p) = Finset.range D.p \ D.I := by
    ext x
    simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_range]
    constructor
    · rintro ⟨r, ⟨hr, hr'⟩, rfl⟩
      rw [Nat.mod_eq_of_lt hr]; exact ⟨hr, hr'⟩
    · intro hx; exact ⟨x, hx, Nat.mod_eq_of_lt hx.1⟩
  have hsub : D.I ⊆ Finset.range D.p := fun r hr => Finset.mem_range.mpr (D.hI r hr)
  have hcard : (Finset.range D.p \ D.I).card = D.p - D.I.card := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_range]
  unfold maskIn maskOut
  rw [hC, hI, Finset.card_insert_eq_ite, Finset.card_insert_eq_ite, hcard]
  have hp := D.hp
  by_cases h0 : 0 ∈ D.C <;> by_cases h1 : 0 ∈ D.I <;>
    simp [h0, h1, Finset.mem_sdiff, hp] <;> omega

/-- **The template at `d = p` is the cut** (for a balanced reading). -/
theorem template_p_iff_cut (hbal : D.C.card = D.I.card) :
    Template D D.p ↔ (0 ∈ D.C ↔ 0 ∈ D.I) := by
  unfold Template
  rw [template_p_card]
  have hle : D.I.card ≤ D.p := by
    have : D.I ⊆ Finset.range D.p := fun r hr => Finset.mem_range.mpr (D.hI r hr)
    simpa using Finset.card_le_card this
  by_cases h0 : 0 ∈ D.C <;> by_cases h1 : 0 ∈ D.I <;> simp [h0, h1] <;> omega

/-- **`prop:private-period`, (3) implies (2), at `d = d_* = p`**: a balanced reading with a template at
`d = p` has period `p` at every signed reach on the private rows. -/
theorem cond2_of_template_p (hbal : D.C.card = D.I.card) (hT : Template D D.p) (g : ℕ)
    (hg : g ∣ D.p) : Cond2 D.p g D.p D.P :=
  cond2_of_cut D hbal ((template_p_iff_cut D hbal).mp hT) g hg

end TemplateCut

end SkewRestorationClock.Compensation
