/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsBitBoards
import SkewRestorationBash.Exit.CellsHeadFlags
import SkewRestorationBash.Exit.CellsZeroWords
import SkewRestorationBash.Exit.CellsRotateWords

/-!
# The native tables exist as boards

The slot facts of the native words and the closed-word heights of the lower copy give the
column-minus-row prefix sums of the zero table, the one table, the pin-zero cap and the minor of
the one table.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner
open SkewCoframeRigidity.Coframe (CohField)

theorem word_slot_facts {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) :
    ((η.case = .a ∨ η.case = .c) → Xw η.W s = 1) ∧
    ((η.case = .b ∨ η.case = .c) → Xw η.W t = 0) ∧
    ((η.case = .a ∨ η.case = .d) → Yw η.W t = 1) ∧
    ((η.case = .b ∨ η.case = .d) → Yw η.W s = 0) := by
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hWc : IsConnectedSkew η.W := hη.nonemptyMark.2.1
  have hEc : IsConnectedSkew η.E := hη.1.1.1
  have hspE : (span η.E : ℤ) = η.period + η.widthZ := hη.1.1.span_eq
  have hp := hη.1.period_pos
  have hsW : (span η.W : ℤ) = η.widthZ := rfl
  have key (x : ℤ) (h0 : 0 ≤ x) (h1 : x ≤ η.widthZ) :
      (η.case = .a ∨ η.case = .c → Xw η.W x = Xw η.E x + (if x = s then 1 else 0)) ∧
      (η.case = .b ∨ η.case = .c → Xw η.W x = Xw η.E (η.period + x) - (if x = t then 1 else 0)) ∧
      (η.case = .a ∨ η.case = .d → Yw η.W x = Yw η.E (η.period + x) + (if x = t then 1 else 0)) ∧
      (η.case = .b ∨ η.case = .d → Yw η.W x = Yw η.E x - (if x = s then 1 else 0)) := by
    have hd := terminal_dual_mark_words' hη hph h0 h1
    dsimp only at hd
    obtain ⟨⟨hA, hB⟩, hC, hD⟩ := hd
    refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_⟩ <;>
      rcases hc with hc | hc <;> simp [hc] at hA hB hC hD ⊢ <;> omega
  have bit (x : ℤ) (h0 : 0 ≤ x) (h1 : x ≤ η.widthZ) :
      (Xw η.W x = 0 ∨ Xw η.W x = 1) ∧ (Yw η.W x = 0 ∨ Yw η.W x = 1) ∧
      (Xw η.E x = 0 ∨ Xw η.E x = 1) ∧ (Yw η.E x = 0 ∨ Yw η.E x = 1) ∧
      (Xw η.E (η.period + x) = 0 ∨ Xw η.E (η.period + x) = 1) ∧
      (Yw η.E (η.period + x) = 0 ∨ Yw η.E (η.period + x) = 1) :=
    ⟨Xw_bit hWc h0 (by omega), Yw_bit hWc h0 (by omega), Xw_bit hEc h0 (by omega),
      Yw_bit hEc h0 (by omega), Xw_bit hEc (by omega) (by omega), Yw_bit hEc (by omega) (by omega)⟩
  have ks := key s (by omega) hs2
  have kt := key t ht1 (by omega)
  have bs := bit s (by omega) hs2
  have bt := bit t ht1 (by omega)
  refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_⟩
  · have := ks.1 hc; simp at this; omega
  · have := kt.2.1 hc; simp at this; omega
  · have := kt.2.2.1 hc; simp at this; omega
  · have := ks.2.2.2 hc; simp at this; omega

/-- The column-minus-row prefix sum of the native table of `η` at ports `(a, b)`. -/
noncomputable def tableSum (η : MarkedInner) (s t a b c : ℤ) : ℤ :=
  ∑ x ∈ Finset.Icc (0 : ℤ) c, (nativeGridColWord η s t x a b - nativeGridRowWord η s t x a b)

theorem tableSum_succ (η : MarkedInner) (s t a b : ℤ) {k : ℤ} (hk : 0 ≤ k) :
    tableSum η s t a b (k + 1) = tableSum η s t a b k +
      (nativeGridColWord η s t (k + 1) a b - nativeGridRowWord η s t (k + 1) a b) := by
  unfold tableSum
  have e : Finset.Icc (0 : ℤ) (k + 1) = insert (k + 1) (Finset.Icc (0 : ℤ) k) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [e, Finset.sum_insert (by simp)]
  ring

theorem tableSum_zero (η : MarkedInner) (s t a b : ℤ) :
    tableSum η s t a b 0 = nativeGridColWord η s t 0 a b - nativeGridRowWord η s t 0 a b := by
  simp [tableSum]

/-- Case (a): the prefix sum of the table at ports `(a, b)`. -/
theorem tableSum_a {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ} (hph : η.IsPhases s t)
    (hc : η.case = .a) (a b c : ℤ) (hc0 : 0 ≤ c) :
    tableSum η s t a b c = hwd η.W c + (if t ≤ c then b - 1 else 0) - (if s ≤ c then a - 1 else 0) := by
  obtain ⟨hXs, -, hYt, -⟩ := word_slot_facts hη hph
  have hXs := hXs (Or.inl hc)
  have hYt := hYt (Or.inl hc)
  obtain ⟨hs1, -, ht1, -, -, -⟩ := id hph
  induction c, hc0 using Int.le_induction with
  | base =>
    rw [tableSum_zero, hwd_zero]
    simp only [nativeGridRowWord, nativeGridColWord, hc, Xw_zero, Yw_zero]
    split_ifs <;> omega
  | succ k hk ih =>
    rw [tableSum_succ η s t a b hk, ih, hwd_succ η.W hk]
    have e1 : (if t ≤ k + 1 then b - 1 else 0) =
        (if t ≤ k then b - 1 else 0) + (if k + 1 = t then b - 1 else 0) := by
      split_ifs <;> omega
    have e2 : (if s ≤ k + 1 then a - 1 else 0) =
        (if s ≤ k then a - 1 else 0) + (if k + 1 = s then a - 1 else 0) := by
      split_ifs <;> omega
    have e3 : nativeGridColWord η s t (k + 1) a b =
        Yw η.W (k + 1) + (if k + 1 = t then b - 1 else 0) := by
      simp only [nativeGridColWord, hc]
      by_cases h : k + 1 = t
      · subst h; simp [hYt]
      · simp [h]
    have e4 : nativeGridRowWord η s t (k + 1) a b =
        Xw η.W (k + 1) + (if k + 1 = s then a - 1 else 0) := by
      simp only [nativeGridRowWord, hc]
      by_cases h : k + 1 = s
      · subst h; simp [hXs]
      · simp [h]
    rw [e1, e2, e3, e4]
    ring

theorem tableSum_b {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ} (hph : η.IsPhases s t)
    (hc : η.case = .b) (a b c : ℤ) (hc0 : 0 ≤ c) :
    tableSum η s t a b c = hwd η.W c + (if s ≤ c then 1 - a else 0) - (if t ≤ c then 1 - b else 0) := by
  obtain ⟨-, hXt, -, hYs⟩ := word_slot_facts hη hph
  have hXt := hXt (Or.inl hc)
  have hYs := hYs (Or.inl hc)
  obtain ⟨hs1, -, ht1, -, -, -⟩ := id hph
  induction c, hc0 using Int.le_induction with
  | base =>
    rw [tableSum_zero, hwd_zero]
    simp only [nativeGridRowWord, nativeGridColWord, hc, Xw_zero, Yw_zero]
    split_ifs <;> omega
  | succ k hk ih =>
    rw [tableSum_succ η s t a b hk, ih, hwd_succ η.W hk]
    have e1 : (if t ≤ k + 1 then 1 - b else 0) =
        (if t ≤ k then 1 - b else 0) + (if k + 1 = t then 1 - b else 0) := by
      split_ifs <;> omega
    have e2 : (if s ≤ k + 1 then 1 - a else 0) =
        (if s ≤ k then 1 - a else 0) + (if k + 1 = s then 1 - a else 0) := by
      split_ifs <;> omega
    have e3 : nativeGridColWord η s t (k + 1) a b =
        Yw η.W (k + 1) + (if k + 1 = s then 1 - a else 0) := by
      simp only [nativeGridColWord, hc]
      by_cases h : k + 1 = s
      · subst h; simp [hYs]
      · simp [h]
    have e4 : nativeGridRowWord η s t (k + 1) a b =
        Xw η.W (k + 1) + (if k + 1 = t then 1 - b else 0) := by
      simp only [nativeGridRowWord, hc]
      by_cases h : k + 1 = t
      · subst h; simp [hXt]
      · simp [h]
    rw [e1, e2, e3, e4]
    ring

theorem tableSum_c {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ} (hph : η.IsPhases s t)
    (hne : s ≠ t) (hc : η.case = .c) (a b c : ℤ) (hc0 : 0 ≤ c) :
    tableSum η s t a b c = hwd η.W c - (if s ≤ c then a - 1 else 0) - (if t ≤ c then 1 - b else 0) := by
  obtain ⟨hXs, hXt, -, -⟩ := word_slot_facts hη hph
  have hXs := hXs (Or.inr hc)
  have hXt := hXt (Or.inr hc)
  obtain ⟨hs1, -, ht1, -, -, -⟩ := id hph
  induction c, hc0 using Int.le_induction with
  | base =>
    rw [tableSum_zero, hwd_zero]
    simp only [nativeGridRowWord, nativeGridColWord, hc, Xw_zero, Yw_zero]
    split_ifs <;> omega
  | succ k hk ih =>
    rw [tableSum_succ η s t a b hk, ih, hwd_succ η.W hk]
    have e1 : (if t ≤ k + 1 then 1 - b else 0) =
        (if t ≤ k then 1 - b else 0) + (if k + 1 = t then 1 - b else 0) := by
      split_ifs <;> omega
    have e2 : (if s ≤ k + 1 then a - 1 else 0) =
        (if s ≤ k then a - 1 else 0) + (if k + 1 = s then a - 1 else 0) := by
      split_ifs <;> omega
    have e4 : nativeGridRowWord η s t (k + 1) a b =
        Xw η.W (k + 1) + (if k + 1 = s then a - 1 else 0) + (if k + 1 = t then 1 - b else 0) := by
      simp only [nativeGridRowWord, hc]
      by_cases h : k + 1 = s
      · have h' : ¬ k + 1 = t := fun h2 => hne (h.symm.trans h2)
        subst h; simp [hXs, h']
      · by_cases h2 : k + 1 = t
        · subst h2; simp [h, hXt]
        · simp [h, h2]
    have e3 : nativeGridColWord η s t (k + 1) a b = Yw η.W (k + 1) := by
      simp [nativeGridColWord, hc]
    rw [e1, e2, e3, e4]
    ring

theorem tableSum_d {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ} (hph : η.IsPhases s t)
    (hne : s ≠ t) (hc : η.case = .d) (a b c : ℤ) (hc0 : 0 ≤ c) :
    tableSum η s t a b c = hwd η.W c + (if s ≤ c then 1 - a else 0) + (if t ≤ c then b - 1 else 0) := by
  obtain ⟨-, -, hYt, hYs⟩ := word_slot_facts hη hph
  have hYt := hYt (Or.inr hc)
  have hYs := hYs (Or.inr hc)
  obtain ⟨hs1, -, ht1, -, -, -⟩ := id hph
  induction c, hc0 using Int.le_induction with
  | base =>
    rw [tableSum_zero, hwd_zero]
    simp only [nativeGridRowWord, nativeGridColWord, hc, Xw_zero, Yw_zero]
    split_ifs <;> omega
  | succ k hk ih =>
    rw [tableSum_succ η s t a b hk, ih, hwd_succ η.W hk]
    have e1 : (if t ≤ k + 1 then b - 1 else 0) =
        (if t ≤ k then b - 1 else 0) + (if k + 1 = t then b - 1 else 0) := by
      split_ifs <;> omega
    have e2 : (if s ≤ k + 1 then 1 - a else 0) =
        (if s ≤ k then 1 - a else 0) + (if k + 1 = s then 1 - a else 0) := by
      split_ifs <;> omega
    have e3 : nativeGridColWord η s t (k + 1) a b =
        Yw η.W (k + 1) + (if k + 1 = s then 1 - a else 0) + (if k + 1 = t then b - 1 else 0) := by
      simp only [nativeGridColWord, hc]
      by_cases h : k + 1 = s
      · have h' : ¬ k + 1 = t := fun h2 => hne (h.symm.trans h2)
        subst h; simp [hYs, h']
      · by_cases h2 : k + 1 = t
        · subst h2; simp [h, hYt]
        · simp [h, h2]
    have e4 : nativeGridRowWord η s t (k + 1) a b = Xw η.W (k + 1) := by
      simp [nativeGridRowWord, hc]
    rw [e1, e2, e3, e4]
    ring

theorem one_le_hwd {W : Diagram} (hW : IsConnectedSkew W) {k : ℤ} (h0 : 0 ≤ k)
    (h1 : k < (span W : ℤ)) : 1 ≤ hwd W k := by
  rw [hwd_eq_height hW h0 h1]
  have := SkewRibbonPeriod.one_le_height_at hW (n := k.toNat) (by omega)
  rwa [show ((k.toNat : ℕ) : ℤ) = k by omega] at this

/-- The prefix sums of the native tables at equal ports are nonnegative and total zero. -/
theorem tableSum_ports_nonneg {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hne : (η.case = .c ∨ η.case = .d) → s ≠ t) (a : ℤ)
    (ha : a = 0 ∨ a = 1) (c : ℤ) (hc0 : 0 ≤ c) (hcw : c ≤ η.widthZ) :
    0 ≤ tableSum η s t a a c ∧ (c = η.widthZ → tableSum η s t a a c = 0) := by
  have hWc : IsConnectedSkew η.W := hη.nonemptyMark.2.1
  have hsp : (span η.W : ℤ) = η.widthZ := rfl
  have hlow : c < η.widthZ → 1 ≤ hwd η.W c := fun h => one_le_hwd hWc hc0 (by omega)
  have hw0 : c = η.widthZ → hwd η.W c = 0 := by
    intro h; rw [h, ← hsp]; exact hwd_span hWc
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hnn := hne
  rcases hcase : η.case with _ | _ | _ | _
  · rw [tableSum_a hη hph hcase a a c hc0]
    refine ⟨?_, ?_⟩ <;> [skip; intro hcw'] <;> split_ifs <;> omega
  · rw [tableSum_b hη hph hcase a a c hc0]
    refine ⟨?_, ?_⟩ <;> [skip; intro hcw'] <;> split_ifs <;> omega
  · have hst := hnn (Or.inl hcase)
    rw [tableSum_c hη hph hst hcase a a c hc0]
    refine ⟨?_, ?_⟩ <;> [skip; intro hcw'] <;> split_ifs <;> omega
  · have hst := hnn (Or.inr hcase)
    rw [tableSum_d hη hph hst hcase a a c hc0]
    refine ⟨?_, ?_⟩ <;> [skip; intro hcw'] <;> split_ifs <;> omega

theorem native_words_bit {η : MarkedInner} (hη : η.IsLegalNonempty) (s t : ℤ) (a : ℤ)
    (ha : a = 0 ∨ a = 1) {x : ℤ} (h0 : 0 ≤ x) (h1 : x ≤ η.widthZ) :
    (nativeGridRowWord η s t x a a = 0 ∨ nativeGridRowWord η s t x a a = 1) ∧
      (nativeGridColWord η s t x a a = 0 ∨ nativeGridColWord η s t x a a = 1) := by
  have hWc : IsConnectedSkew η.W := hη.nonemptyMark.2.1
  have hx : x ≤ (span η.W : ℤ) := h1
  have bx := Xw_bit hWc h0 hx
  have by' := Yw_bit hWc h0 hx
  unfold nativeGridRowWord nativeGridColWord
  cases η.case <;> simp only <;> split_ifs <;> omega

/-- The native table of `ω` at equal ports `(a, a)` is the flag list of a board. -/
theorem exists_table_board {ω : MarkedInner} (hω : ω.IsLegalNonempty) {s t : ℤ}
    (hph : ω.IsPhases s t) (hne : (ω.case = .c ∨ ω.case = .d) → s ≠ t) {w : ℕ}
    (hw : ω.width = w) (a : ℤ) (ha : a = 0 ∨ a = 1) :
    ∃ B : OrdinaryGapBoard (physicalRawMatrix (w + 1)), ∀ i : Fin (w + 1),
      (i ∈ B.rows ↔ nativeGridRowWord ω s t (i.val : ℤ) a a = 1) ∧
      (i ∈ B.cols ↔ nativeGridColWord ω s t (i.val : ℤ) a a = 1) := by
  subst hw
  refine exists_board_of_bit_words (w := ω.width) (fun x => nativeGridRowWord ω s t x a a)
    (fun x => nativeGridColWord ω s t x a a) (fun x h0 h1 => (native_words_bit hω s t a ha h0 h1).1)
    (fun x h0 h1 => (native_words_bit hω s t a ha h0 h1).2) (fun c h0 h1 => ?_) ?_
  · exact (tableSum_ports_nonneg hω hph hne a ha c h0 h1).1
  · exact (tableSum_ports_nonneg hω hph hne a ha ω.widthZ (Int.natCast_nonneg _) le_rfl).2 rfl

/-- Both bits of a native read exist as boards, with the prescribed gauge and initial block. -/
theorem exists_native_read {ω : MarkedInner} (hω : ω.IsLegalNonempty) {s t : ℤ}
    (hph : ω.IsPhases s t) (hne : (ω.case = .c ∨ ω.case = .d) → s ≠ t) {w : ℕ}
    (hw : ω.width = w) (g : (PowerSeries CohField)ˣ)
    (I : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) :
    ∃ N : H8NativeRead w, N.gauge = g ∧ N.initial = I ∧ NativeZeroTable ω s t N ∧
      NativeOneTable ω s t N := by
  obtain ⟨Z, hZ⟩ := exists_table_board hω hph hne hw 0 (Or.inl rfl)
  obtain ⟨O, hO⟩ := exists_table_board hω hph hne hw 1 (Or.inr rfl)
  exact ⟨⟨g, I, Z, O⟩, rfl, rfl, hZ, hO⟩

theorem tableSum_one {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hne : (η.case = .c ∨ η.case = .d) → s ≠ t) (c : ℤ) (hc0 : 0 ≤ c) :
    tableSum η s t 1 1 c = hwd η.W c := by
  have hnn := hne
  rcases hcase : η.case with _ | _ | _ | _
  · rw [tableSum_a hη hph hcase 1 1 c hc0]; split_ifs <;> omega
  · rw [tableSum_b hη hph hcase 1 1 c hc0]; split_ifs <;> omega
  · rw [tableSum_c hη hph (hnn (Or.inl hcase)) hcase 1 1 c hc0]; split_ifs <;> omega
  · rw [tableSum_d hη hph (hnn (Or.inr hcase)) hcase 1 1 c hc0]; split_ifs <;> omega

/-- The one table's two extreme flags: a column at position zero and a row at the last position. -/
theorem one_table_extremes {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) :
    nativeGridColWord η s t 0 1 1 = 1 ∧ nativeGridRowWord η s t (η.widthZ) 1 1 = 1 := by
  have hWc : IsConnectedSkew η.W := hη.nonemptyMark.2.1
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hx : Xw η.W η.widthZ = 1 := by
    have h1 : (1 : ℤ) ≤ span η.W := by have := span_pos hWc; exact this
    exact Xw_span h1
  unfold nativeGridRowWord nativeGridColWord
  cases η.case <;> simp [Yw_zero, hx] <;> (try omega)

/-- The minor of the one table that removes the last row and the column at position zero is a
board. -/
theorem exists_minor_board {ω : MarkedInner} (hω : ω.IsLegalNonempty) {s t : ℤ}
    (hph : ω.IsPhases s t) (hne : (ω.case = .c ∨ ω.case = .d) → s ≠ t) {w : ℕ}
    (hw : ω.width = w) :
    ∃ P : OrdinaryGapBoard (physicalRawMatrix (w + 1)), ∀ i : Fin (w + 1),
      (i ∈ P.rows ↔ (i.val : ℤ) ≠ (w : ℤ) ∧ nativeGridRowWord ω s t (i.val : ℤ) 1 1 = 1) ∧
      (i ∈ P.cols ↔ (i.val : ℤ) ≠ 0 ∧ nativeGridColWord ω s t (i.val : ℤ) 1 1 = 1) := by
  subst hw
  obtain ⟨hc0, hrw⟩ := one_table_extremes hω hph
  have hWc : IsConnectedSkew ω.W := hω.nonemptyMark.2.1
  have hsp : (span ω.W : ℤ) = ω.widthZ := rfl
  let f : ℤ → ℤ := fun x => if x = (ω.width : ℤ) then 0 else nativeGridRowWord ω s t x 1 1
  let g : ℤ → ℤ := fun x => if x = 0 then 0 else nativeGridColWord ω s t x 1 1
  have hw1 : 1 ≤ ω.width := by
    have := hω.width_pos
    change 0 < (ω.width : ℤ) at this
    omega
  have hrw' : nativeGridRowWord ω s t (ω.width : ℤ) 1 1 = 1 := hrw
  have hpt (x : ℤ) : g x - f x = (nativeGridColWord ω s t x 1 1 - nativeGridRowWord ω s t x 1 1) -
      (if x = 0 then 1 else 0) + (if x = (ω.width : ℤ) then 1 else 0) := by
    simp only [f, g]
    by_cases h0 : x = 0
    · have hw' : x ≠ (ω.width : ℤ) := by omega
      subst h0
      simp [hw', hc0]
    · by_cases hw' : x = (ω.width : ℤ)
      · rw [hw']
        simp [hrw', show ω.width ≠ 0 by omega]
      · simp [h0, hw']
  have hsum (c : ℤ) (hc : 0 ≤ c) : ∑ x ∈ Finset.Icc (0 : ℤ) c, (g x - f x) =
      tableSum ω s t 1 1 c - 1 + (if (ω.width : ℤ) ≤ c then 1 else 0) := by
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp [tableSum, Finset.sum_ite_eq', Finset.mem_Icc, hc]
  have hexists : ∃ B : OrdinaryGapBoard (physicalRawMatrix (ω.width + 1)), ∀ i : Fin (ω.width + 1),
      (i ∈ B.rows ↔ f (i.val : ℤ) = 1) ∧ (i ∈ B.cols ↔ g (i.val : ℤ) = 1) := by
    refine exists_board_of_bit_words (w := ω.width) f g (fun x h0 h1 => ?_) (fun x h0 h1 => ?_)
      (fun c h0 h1 => ?_) ?_
    · simp only [f]
      split_ifs
      · exact Or.inl rfl
      · exact (native_words_bit hω s t 1 (Or.inr rfl) h0 h1).1
    · simp only [g]
      split_ifs
      · exact Or.inl rfl
      · exact (native_words_bit hω s t 1 (Or.inr rfl) h0 h1).2
    · rw [hsum c h0, tableSum_one hω hph hne c h0]
      have hspw : (span ω.W : ℤ) = (ω.width : ℤ) := rfl
      have hlow : c < (ω.width : ℤ) → 1 ≤ hwd ω.W c := fun h => one_le_hwd hWc h0 (by omega)
      have hw0 : c = (ω.width : ℤ) → hwd ω.W c = 0 := by
        intro h; rw [h]; exact hwd_span hWc
      have hwz : ω.widthZ = (ω.width : ℤ) := rfl
      split_ifs <;> omega
    · rw [hsum _ (Int.natCast_nonneg _), tableSum_one hω hph hne _ (Int.natCast_nonneg _)]
      have : hwd ω.W (ω.width : ℤ) = 0 := hwd_span hWc
      split_ifs <;> omega
  obtain ⟨P, hP⟩ := hexists
  refine ⟨P, fun i => ?_⟩
  refine ⟨?_, ?_⟩
  · rw [(hP i).1]
    simp only [f]
    by_cases h : (i.val : ℤ) = (ω.width : ℤ) <;> simp [h]
  · rw [(hP i).2]
    simp only [g]
    have hi : (i = 0) ↔ ((i.val : ℤ) = 0) := by rw [Fin.ext_iff]; simp
    by_cases h : (i.val : ℤ) = 0
    · have h' : i = 0 := hi.mpr h
      simp [h, h']
    · have h' : ¬ i = 0 := fun h2 => h (hi.mp h2)
      simp [h, h']

/-- The live corner of the one table of a read is nonzero (Cramer: its minor is a board). -/
theorem one_table_corner_ne_zero {ω : MarkedInner} (hω : ω.IsLegalNonempty) {s t : ℤ}
    (hph : ω.IsPhases s t) (hne : (ω.case = .c ∨ ω.case = .d) → s ≠ t) {w : ℕ}
    (hw : ω.width = w) (N : H8NativeRead w) (hO : NativeOneTable ω s t N) :
    N.one.physicalInverse 0 (Fin.last w) ≠ 0 := by
  obtain ⟨P, hP⟩ := exists_minor_board hω hph hne hw
  have hext := one_table_extremes hω hph
  subst hw
  have hrow : Fin.last ω.width ∈ N.one.rows := by
    refine (hO (Fin.last ω.width)).1.mpr ?_
    have h2 : nativeGridRowWord ω s t (ω.width : ℤ) 1 1 = 1 := hext.2
    simpa using h2
  have hcol : (0 : Fin (ω.width + 1)) ∈ N.one.cols := by
    refine (hO 0).2.mpr ?_
    simpa using hext.1
  refine board_corner_ne_zero N.one P hrow hcol ?_ ?_
  · ext i
    rw [Finset.mem_erase, (hP i).1, (hO i).1]
    have : (i = Fin.last ω.width) ↔ ((i.val : ℤ) = (ω.width : ℤ)) := by
      rw [Fin.ext_iff]; simp
    simp only [ne_eq, this]
  · ext i
    rw [Finset.mem_erase, (hP i).2, (hO i).2]
    have : (i = 0) ↔ ((i.val : ℤ) = 0) := by rw [Fin.ext_iff]; simp
    simp only [ne_eq, this]

end SkewRestorationBash
