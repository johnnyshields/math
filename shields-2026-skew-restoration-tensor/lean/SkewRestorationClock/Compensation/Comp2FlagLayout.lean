/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2FlagLayout.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Compensation.Comp2PairFree
import SkewRestorationClock.Windows.BordersWinRot

/-!
# The head layout of a mate of span `20` from its flags

`lem:windows`, `lem:private-return`, `lem:native-pair`: for a profile `Q` of span `20 = 6 p + w`
with `p = 3`, `w = 2`, the covered and the free clauses of `NonribbonHeadLayout` at `H = Q.cells`
are statements about the flags `(profRows Q, profCols Q)`.

* `row_iff_flags`, `col_iff_flags`: the selections of the proper board in terms of the words.
* `FlagCov R C a`: the three word conditions of a one-cell component `[3 a, 3 a + 5]`.
* `FlagFree R C j`: the four selection conditions of `Cell.FirstHeadBetween` at the head `j`.
* `headLayout_of_flags`: the head layout of `Q.cells` from the positive components
  `[3 a, 3 a + 5]`, `a ∈ A`, with `FlagCov`, and `FlagFree` at the heads in no interval.
* `pairSrc_headLayout`, `pairMate_rotate_headLayout`, `pairSrc_rotate_headLayout`: the three other
  members of the `N = 20` family (the source and the half-turns of the source and of the mate), by
  a finite check.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Windows SkewRestorationClock.Cell

variable {n : ℕ}

/-- **The selected rows of the proper board are the words `X = 1` below the span.** -/
theorem row_iff_flags (Q : Profile n) {k : ℕ} (hk : k ≤ Prof.span Q) :
    (wordX Q.cells k = 1 ∧ k ≠ Prof.span Q) ↔ k ∈ profRows Q := by
  have h1 := Domino.mem_properRow_iff Q ⟨k, by omega⟩
  have h2 := mem_image_row Q ⟨k, by omega⟩
  have h3 := mem_profRows_iff Q k
  constructor
  · intro hx
    apply h3.2
    exact h2.1 (h1.2 ⟨hx.1, fun e => hx.2 (by simpa using congrArg Fin.val e)⟩)
  · intro hm
    have := h1.1 (h2.2 (h3.1 hm))
    exact ⟨this.1, fun e => this.2 (Fin.ext e)⟩

/-- **The selected columns of the proper board are the words `Y = 1` above `0`.** -/
theorem col_iff_flags (Q : Profile n) {k : ℕ} (hk : k ≤ Prof.span Q) :
    (wordY Q.cells k = 1 ∧ k ≠ 0) ↔ k ∈ profCols Q := by
  have h1 := Domino.mem_properCol_iff Q ⟨k, by omega⟩
  have h2 := mem_image_col Q ⟨k, by omega⟩
  have h3 := mem_profCols_iff Q k
  constructor
  · intro hx
    apply h3.2
    exact h2.1 (h1.2 ⟨hx.1, fun e => hx.2 (by simpa using congrArg Fin.val e)⟩)
  · intro hm
    have := h1.1 (h2.2 (h3.1 hm))
    exact ⟨this.1, fun e => this.2 (Fin.ext e)⟩

theorem wordX_binary (Q : Profile n) (k : ℕ) : wordX Q.cells k = 0 ∨ wordX Q.cells k = 1 := by
  rw [Prof.wordX_cells]; split_ifs <;> simp

theorem wordY_binary (Q : Profile n) (k : ℕ) : wordY Q.cells k = 0 ∨ wordY Q.cells k = 1 := by
  rw [Prof.wordY_cells]; split_ifs <;> simp

theorem wordX_flags (Q : Profile n) {m : ℕ} (h1 : 1 ≤ m) (h2 : m < Prof.span Q) :
    wordX Q.cells m = if m ∈ profRows Q then 1 else 0 := by
  have e := row_iff_flags Q (k := m) h2.le
  split_ifs with hm
  · exact (e.2 hm).1
  · rcases wordX_binary Q m with h | h
    · exact h
    · exact absurd (e.1 ⟨h, by omega⟩) hm

theorem wordY_flags (Q : Profile n) {m : ℕ} (h1 : 1 ≤ m) (h2 : m < Prof.span Q) :
    wordY Q.cells m = if m ∈ profCols Q then 1 else 0 := by
  have e := col_iff_flags Q (k := m) h2.le
  split_ifs with hm
  · exact (e.2 hm).1
  · rcases wordY_binary Q m with h | h
    · exact h
    · exact absurd (e.1 ⟨h, by omega⟩) hm

theorem support_X_flags (Q : Profile n) {m : ℕ} (h1 : 1 ≤ m) (h2 : m < Prof.span Q) :
    support (wordX Q.cells) (wordY Q.cells) .X m = 1 ↔ m ∉ profRows Q := by
  simp only [support, wordX_flags Q h1 h2]
  split_ifs with h <;> simp [h]

theorem support_Y_flags (Q : Profile n) {m : ℕ} (h1 : 1 ≤ m) (h2 : m < Prof.span Q) :
    support (wordX Q.cells) (wordY Q.cells) .Y m = 1 ↔ m ∈ profCols Q := by
  simp only [support, wordY_flags Q h1 h2]
  split_ifs with h <;> simp [h]

/-- **The word conditions of a one-cell component `[3 a, 3 a + 5]` of a mate of span `20`**
(`p = 3`, `w = 2`), on the flags. -/
def FlagCov (R C : Finset ℕ) (a : ℕ) : Prop :=
  (∀ k < 3, 1 ≤ k → ((a * 3 + k ∈ R ↔ k ∈ R) ∧ (a * 3 + k ∈ C ↔ k ∈ C))) ∧
  (∀ k < 3, 1 ≤ k →
    ((a * 3 + 5 - k ∈ R ↔ 20 - k ∈ R) ∧ (a * 3 + 5 - k ∈ C ↔ 20 - k ∈ C))) ∧
  (∀ r < 3, ((a * 3 + (3 + r) ∉ R → a * 3 + r ∉ R) ∧ (a * 3 + (3 + r) ∈ C → a * 3 + r ∈ C)))

set_option synthInstance.maxSize 1024 in
instance (R C : Finset ℕ) (a : ℕ) : Decidable (FlagCov R C a) := by
  unfold FlagCov; infer_instance

/-- **The selection conditions of `Cell.FirstHeadBetween`** at the head `j` of a mate of span `20`
(`p = 3`, `w = 2`, `M = 6`), on the flags. -/
def FlagFree (R C : Finset ℕ) (j : ℕ) : Prop :=
  (∀ x < 3, x ∈ R → j * 3 + x ∈ R) ∧ (∀ x < 3, j * 3 + x ∈ C → x = 0 ∨ x ∈ C) ∧
  (∀ i < 3, 18 + i ∈ C → j * 3 + i ∈ C) ∧ (∀ i < 2, 18 + i ∉ R → j * 3 + i ∉ R)

instance (R C : Finset ℕ) (j : ℕ) : Decidable (FlagFree R C j) := by
  unfold FlagFree; infer_instance

/-- A positive component `[a, b]`, with a bounded quantifier. -/
def PosCompB (R C : Finset ℕ) (a b : ℕ) : Prop :=
  a < b ∧ hAt (R, C) a = 0 ∧ (∀ j < b, a ≤ j → 0 < hAt (R, C) (j + 1)) ∧ hAt (R, C) (b + 1) = 0

instance (R C : Finset ℕ) (a b : ℕ) : Decidable (PosCompB R C a b) := by
  unfold PosCompB; infer_instance

theorem posCompB_iff (R C : Finset ℕ) (a b : ℕ) : PosCompB R C a b ↔ IsPosComp (R, C) a b :=
  (isPosComp_iff_bdd (R, C) a b).symm

/-- **`CoveredHeadAt'` at both heads of a one-cell component from the flags.** -/
theorem coveredHeadAt_of_flags (Q : Profile n) (hS : Prof.span Q = 20) {a : ℕ} (ha1 : 1 ≤ a)
    (ha4 : a ≤ 4) (h : PosCompB (profRows Q) (profCols Q) (a * 3) (a * 3 + 5))
    (hf : FlagCov (profRows Q) (profCols Q) a) {j : ℕ} (haj : a ≤ j) (hjl : j ≤ a + 1) :
    CoveredHeadAt' Q.cells 3 2 j := by
  obtain ⟨hF, hL, hT⟩ := hf
  refine coveredHeadAt_of_mate_words Q (a := a) (p := 3) (w := 2) (b := a * 3 + 5)
    ((posCompB_iff _ _ _ _).1 h) (by omega) (by omega) (fun k hk1 hk2 => ?_)
    (fun k hk1 hk2 => ?_) (fun ℓ r hr hs => ?_) haj hjl
  · have e := hF k hk2 hk1
    rw [wordX_flags Q (by omega) (by omega), wordX_flags Q (by omega) (by omega),
      wordY_flags Q (by omega) (by omega), wordY_flags Q (by omega) (by omega)]
    exact ⟨by rw [if_congr e.1 rfl rfl], by rw [if_congr e.2 rfl rfl]⟩
  · have e := hL k hk2 hk1
    rw [hS, wordX_flags Q (by omega) (by omega), wordX_flags Q (by omega) (by omega),
      wordY_flags Q (by omega) (by omega), wordY_flags Q (by omega) (by omega)]
    exact ⟨by rw [if_congr e.1 rfl rfl], by rw [if_congr e.2 rfl rfl]⟩
  · have e := hT r (by omega)
    cases ℓ
    · rw [support_X_flags Q (by omega) (by omega)] at hs
      rw [support_X_flags Q (by omega) (by omega)]
      exact e.1 hs
    · rw [support_Y_flags Q (by omega) (by omega)] at hs
      rw [support_Y_flags Q (by omega) (by omega)]
      exact e.2 hs

/-- **The free head `j` between its caps from the flags**, for every profile of the mate. -/
theorem firstHeadBetween_of_flags (Q : Profile n) (hS : Prof.span Q = 20) {j : ℕ} (hj1 : 1 ≤ j)
    (hj6 : j < 6) (hf : FlagFree (profRows Q) (profCols Q) j) {r : ℕ} (PH : Profile (r + 1))
    (v : ℤ × ℤ) (hH : Q.cells = translate v PH.cells)
    (hw0 : 0 + (2 + 1) ≤ Prof.span PH + 1) (hws : j * 3 + (2 + 1) ≤ Prof.span PH + 1)
    (hbm : 6 * 3 + 2 = Prof.span PH) :
    Cell.FirstHeadBetween (Finset.univ.image (Prof.properCol PH))
      (Finset.univ.image (Prof.properRow PH)) (j * 3) (6 * 3) 2 hbm hw0 hws := by
  obtain ⟨fI, fC, fTc, fTr⟩ := hf
  have hsp : Prof.span PH = 20 := by omega
  have hc := Profile.isConnectedSkew_cells PH
  have key : ∀ k, k ≤ 20 → wordX PH.cells k = wordX Q.cells k ∧
      wordY PH.cells k = wordY Q.cells k := fun k hk => by
    rw [hH]
    have hs : k ≤ span PH.cells := by rw [Prof.span_cells]; unfold Prof.span at hsp; omega
    exact ⟨(wordX_translate hc v hs).symm, (wordY_translate hc v hs).symm⟩
  have hR : ∀ k, k ≤ 20 → ((wordX PH.cells k = 1 ∧ k ≠ Prof.span PH) ↔ k ∈ profRows Q) :=
    fun k hk => by rw [hsp, (key k hk).1, ← hS]; exact row_iff_flags Q (by omega)
  have hC : ∀ k, k ≤ 20 → ((wordY PH.cells k = 1 ∧ k ≠ 0) ↔ k ∈ profCols Q) :=
    fun k hk => by rw [(key k hk).2]; exact col_iff_flags Q (by omega)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    rw [mem_winSel_rows] at hx ⊢
    have h1 := (hR (0 + x) (by omega)).1 hx
    have hx3 := x.isLt
    refine (hR (j * 3 + x) (by omega)).2 ?_
    exact fI x hx3 (by simpa using h1)
  · intro x hx
    rw [mem_winSel_cols] at hx
    have h1 := (hC (j * 3 + x) (by omega)).1 hx
    have hx3 := x.isLt
    rw [Finset.mem_insert, mem_winSel_cols]
    rcases fC x hx3 h1 with h | h
    · left; exact Fin.ext h
    · right; exact (hC (0 + x) (by omega)).2 (by simpa using h)
  · intro i hi hmem
    rw [Domino.mem_properCol_iff] at hmem ⊢
    have h1 := (hC (6 * 3 + i) (by omega)).1 (by simpa using hmem)
    refine ⟨?_, by simp [Fin.ext_iff]; omega⟩
    have := (hC (j * 3 + i) (by omega)).2 (fTc i (by omega) h1)
    simpa using this.1
  · intro i hi hmem
    rw [Domino.mem_properRow_iff] at hmem ⊢
    have hn : 6 * 3 + i ∉ profRows Q := fun hin => by
      have := (hR (6 * 3 + i) (by omega)).2 hin
      exact hmem ⟨by simpa using this.1, fun e => this.2 (by simpa using congrArg Fin.val e)⟩
    have hn2 := fTr i hi hn
    intro h
    apply hn2
    exact (hR (j * 3 + i) (by omega)).1
      ⟨by simpa using h.1, fun e => h.2 (by apply Fin.ext; simp; omega)⟩

/-- **The body of `NonribbonHeadLayout` at `H`** for the pitch `p = 3`, the width `w = 2` and
`M = 6` (span `20`): a family of one-cell intervals with every head covered, and every head in none
between its caps. -/
def HeadLayout20 (H : Diagram) : Prop :=
  ∃ large : ℕ → ℕ → Prop,
    (∀ a l, large a l → ∀ j, a ≤ j → j ≤ a + l → CoveredHeadAt' H 3 2 j) ∧
    ∀ j, 1 ≤ j → j < 6 → (∀ a l, large a l → ¬ (a ≤ j ∧ j ≤ a + l)) →
      ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
        ∀ (hw0 : 0 + (2 + 1) ≤ Prof.span PH + 1) (hws : j * 3 + (2 + 1) ≤ Prof.span PH + 1)
          (hbm : 6 * 3 + 2 = Prof.span PH),
          Cell.FirstHeadBetween (Finset.univ.image (Prof.properCol PH))
            (Finset.univ.image (Prof.properRow PH)) (j * 3) (6 * 3) 2 hbm hw0 hws

/-- **The head layout of a mate of span `20` from its flags**: the one-cell components
`[3 a, 3 a + 5]`, `a ∈ A`, with the word conditions, and the selection conditions at the heads in
none. -/
theorem headLayout_of_flags (Q : Profile n) (hS : Prof.span Q = 20) (A : Finset ℕ)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ 4 ∧ PosCompB (profRows Q) (profCols Q) (a * 3) (a * 3 + 5) ∧
      FlagCov (profRows Q) (profCols Q) a)
    (hfree : ∀ j < 6, 1 ≤ j → (∀ a ∈ A, ¬ (a ≤ j ∧ j ≤ a + 1)) →
      FlagFree (profRows Q) (profCols Q) j) :
    HeadLayout20 Q.cells := by
  refine ⟨fun a l => a ∈ A ∧ l = 1, ?_, ?_⟩
  · rintro a l ⟨ha, rfl⟩ j h1 h2
    obtain ⟨a1, a4, hc, hf⟩ := hA a ha
    exact coveredHeadAt_of_flags Q hS a1 a4 hc hf h1 h2
  · intro j hj1 hj6 hno r PH v hH hw0 hws hbm
    exact firstHeadBetween_of_flags Q hS hj1 hj6
      (hfree j hj6 hj1 (fun a ha h => hno a 1 ⟨ha, rfl⟩ h)) PH v hH hw0 hws hbm

/-- The mate again, by the flag criterion (the intervals `[6, 11]`, `[12, 17]`). -/
theorem pairMate_headLayout20 : HeadLayout20 pairMate.cells :=
  headLayout_of_flags pairMate pairMate_span {2, 4}
    (by rw [pairMate_rows, pairMate_cols]; decide +kernel)
    (by rw [pairMate_rows, pairMate_cols]; decide +kernel)

/-- **The source of the pair** (the intervals `[3, 8]`, `[9, 14]`). -/
theorem pairSrc_headLayout20 : HeadLayout20 pairSrc.cells :=
  headLayout_of_flags pairSrc pairSrc_span {1, 3}
    (by rw [pairSrc_rows, pairSrc_cols]; decide +kernel)
    (by rw [pairSrc_rows, pairSrc_cols]; decide +kernel)

/-- **The half-turn of the mate** (the intervals `[3, 8]`, `[9, 14]`). -/
theorem pairMate_rotate_headLayout20 : HeadLayout20 pairMate.rotate.cells :=
  headLayout_of_flags pairMate.rotate
    (by rw [Domino.span_rotate_eq (P := pairMate)]; exact pairMate_span) {1, 3}
    (by
      rw [profRows_rotate, profCols_rotate, pairMate_rows, pairMate_cols, pairMate_span]
      decide +kernel)
    (by
      rw [profRows_rotate, profCols_rotate, pairMate_rows, pairMate_cols, pairMate_span]
      decide +kernel)

/-- **The half-turn of the source** (the intervals `[6, 11]`, `[12, 17]`). -/
theorem pairSrc_rotate_headLayout20 : HeadLayout20 pairSrc.rotate.cells :=
  headLayout_of_flags pairSrc.rotate
    (by rw [Domino.span_rotate_eq (P := pairSrc)]; exact pairSrc_span) {2, 4}
    (by
      rw [profRows_rotate, profCols_rotate, pairSrc_rows, pairSrc_cols, pairSrc_span]
      decide +kernel)
    (by
      rw [profRows_rotate, profCols_rotate, pairSrc_rows, pairSrc_cols, pairSrc_span]
      decide +kernel)

end SkewRestorationClock.Ribbon
