/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsPairsNew.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Strip.WordsGridBase

/-!
# Composite source/mate pairs with `w + 2 ≤ p` and nonribbon outers

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`).

Three Schur-equal pairs of boards with a private phase (`w + 2 ≤ p`) are composites of legal marks:
* `markP4W1`: inner `(2,2,1,1)/(1)`, `W = {(3,0)}`, `v = (-3,1)`, case `b`, period `4`, width `1`;
  outers `(3,3)/(1)` (source) and `(3,2)` (mate) of span `4`, composites of span `17`;
* `markP4W2`: inner `(3,2,2,2)/(1,1)`, `W = {(3,0),(3,1)}`, `v = (-3,1)`, case `b`, period `4`,
  width `2`; the same outers, composites of span `18`;
* `markP3W1`: the column `(1,1,1,1)`, `W = {(3,0)}`, `v = (-3,0)`, case `b`, period `3`, width `1`;
  source outer `(4,4,3,3)/(3,2,1)`, mates `(4,4,4,2)/(3,2,1)` and `(4,3,2,1)/(2)` of span `7`,
  composites of span `22`.

Here `mark.compose A` has the closed words that the board generator assigns to the transposed outer
`Aᵀ`; the outers above are written as the diagrams composed.  For each composite the module proves
the closed words (the boards of the pairs) and that `GridBase` and `HeadClear` fail; `PrivateClear`
holds for the pairs of `markP4W2` and `markP3W1` and fails for `markP4W1`.  The positive components
of length at least `p` start at multiples of `p` and end at residue `w` (`*_largeHeights`).

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words

/-- Large positive components of the height of `B` on the grid: a stretch `[a, e)` of height at
least `2`, bounded by height `1` on both sides and of length at least `p`, starts at a multiple of
`p` and ends at a residue `w`. -/
def LargeHeights (B : Diagram) (p w N : ℕ) : Prop :=
  ∀ a e, 1 ≤ a → a + p ≤ e → e ≤ N → heightB B (a - 1) = 1 → heightB B e = 1 →
    (∀ j, a ≤ j → j < e → 2 ≤ heightB B j) → a % p = 0 ∧ e % p = w

/-- The bounded form of `LargeHeights`, decidable. -/
def LargeKey (B : Diagram) (p w N : ℕ) : Prop :=
  ∀ a ≤ N, ∀ e ≤ N, (1 ≤ a ∧ a + p ≤ e ∧ heightB B (a - 1) = 1 ∧ heightB B e = 1 ∧
    ∀ j < e, a ≤ j → 2 ≤ heightB B j) → a % p = 0 ∧ e % p = w

noncomputable instance (B : Diagram) (p w N : ℕ) : Decidable (LargeKey B p w N) := by
  unfold LargeKey; infer_instance

theorem largeHeights_of_key {B : Diagram} {p w N : ℕ} (h : LargeKey B p w N) :
    LargeHeights B p w N := by
  intro a e h1 h2 h3 h4 h5 h6
  exact h a (by omega) e h3 ⟨h1, h2, h4, h5, fun j hj1 hj2 => h6 j hj2 hj1⟩

/-- The mark of the `p = 4`, `w = 1` pair. -/
def markP4W1 : MarkedInner where
  E := skewOf [2, 2, 1, 1] [1, 0, 0, 0]
  W := {(3, 0)}
  v := (-3, 1)
  case := .b

/-- The mark of the `p = 4`, `w = 2` pair. -/
def markP4W2 : MarkedInner where
  E := skewOf [3, 2, 2, 2] [1, 1, 0, 0]
  W := {(3, 0), (3, 1)}
  v := (-3, 1)
  case := .b

/-- The mark of the `p = 3`, `w = 1` pairs. -/
def markP3W1 : MarkedInner where
  E := skewOf [1, 1, 1, 1] [0, 0, 0, 0]
  W := {(3, 0)}
  v := (-3, 0)
  case := .b

/-- The source outer of the `p = 4` pairs. -/
def srcP4 : Diagram := skewOf [3, 3] [1, 0]

/-- The mate outer of the `p = 4` pairs. -/
def matP4 : Diagram := skewOf [3, 2] [0, 0]

/-- The source outer of the `p = 3` pair. -/
def srcP3 : Diagram := skewOf [4, 4, 3, 3] [3, 2, 1, 0]

/-- The first mate outer of the `p = 3` pair. -/
def matP3A : Diagram := skewOf [4, 4, 4, 2] [3, 2, 1, 0]

/-- The second mate outer of the `p = 3` pair. -/
def matP3B : Diagram := skewOf [4, 3, 2, 1] [2, 0, 0, 0]

theorem markP4W1_legal : markP4W1.IsLegal := by decide +kernel
theorem markP4W1_period : markP4W1.period = ((4 : ℕ) : ℤ) := by decide +kernel
theorem markP4W1_width : markP4W1.width = 1 := by decide +kernel
theorem markP4W2_legal : markP4W2.IsLegal := by decide +kernel
theorem markP4W2_period : markP4W2.period = ((4 : ℕ) : ℤ) := by decide +kernel
theorem markP4W2_width : markP4W2.width = 2 := by decide +kernel
theorem markP3W1_legal : markP3W1.IsLegal := by decide +kernel
theorem markP3W1_period : markP3W1.period = ((3 : ℕ) : ℤ) := by decide +kernel
theorem markP3W1_width : markP3W1.width = 1 := by decide +kernel

theorem outers_connected : IsConnectedSkew srcP4 ∧ IsConnectedSkew matP4 ∧
    IsConnectedSkew srcP3 ∧ IsConnectedSkew matP3A ∧ IsConnectedSkew matP3B := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem outers_span : span srcP4 = 4 ∧ span matP4 = 4 ∧
    span srcP3 = 7 ∧ span matP3A = 7 ∧ span matP3B = 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The closed words of `p4w1_src` have the stated supports. -/
theorem p4w1_src_words : span (markP4W1.compose srcP4) = 17 ∧
    (∀ k ≤ 17, (wordX (markP4W1.compose srcP4) k = 1 ↔
      k ∈ ({1, 2, 4, 5, 6, 9, 10, 12, 13, 14, 16, 17} : Finset ℕ))) ∧
    (∀ k ≤ 17, (wordY (markP4W1.compose srcP4) k = 1 ↔
      k ∈ ({0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16} : Finset ℕ))) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem p4w1_src_not_gridBase : ¬ GridBase (markP4W1.compose srcP4) 4 1 4 := by
  intro h
  have h1 := h 4 (by norm_num) (by norm_num) (by decide +kernel)
  omega

theorem p4w1_src_not_headClear : ¬ HeadClear (markP4W1.compose srcP4) 4 1 4 := by
  intro h
  have h1 := h 1 (by norm_num) (by norm_num) 0 (by norm_num)
  have h2 : heightB (markP4W1.compose srcP4) (1 * 4 + 0) = 1 := by decide +kernel
  omega

theorem p4w1_src_largeHeights : LargeHeights (markP4W1.compose srcP4) 4 1 17 :=
  largeHeights_of_key (by decide +kernel)

/-- The closed words of `p4w1_mat` have the stated supports. -/
theorem p4w1_mat_words : span (markP4W1.compose matP4) = 17 ∧
    (∀ k ≤ 17, (wordX (markP4W1.compose matP4) k = 1 ↔
      k ∈ ({1, 2, 5, 6, 8, 9, 10, 12, 13, 14, 16, 17} : Finset ℕ))) ∧
    (∀ k ≤ 17, (wordY (markP4W1.compose matP4) k = 1 ↔
      k ∈ ({0, 1, 2, 4, 5, 6, 8, 10, 12, 13, 14, 16} : Finset ℕ))) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem p4w1_mat_not_gridBase : ¬ GridBase (markP4W1.compose matP4) 4 1 4 := by
  intro h
  have h1 := h 10 (by norm_num) (by norm_num) (by decide +kernel)
  omega

theorem p4w1_mat_not_headClear : ¬ HeadClear (markP4W1.compose matP4) 4 1 4 := by
  intro h
  have h1 := h 3 (by norm_num) (by norm_num) 0 (by norm_num)
  have h2 : heightB (markP4W1.compose matP4) (3 * 4 + 0) = 1 := by decide +kernel
  omega

theorem p4w1_mat_largeHeights : LargeHeights (markP4W1.compose matP4) 4 1 17 :=
  largeHeights_of_key (by decide +kernel)

/-- The closed words of `p4w2_src` have the stated supports. -/
theorem p4w2_src_words : span (markP4W2.compose srcP4) = 18 ∧
    (∀ k ≤ 18, (wordX (markP4W2.compose srcP4) k = 1 ↔
      k ∈ ({2, 3, 4, 6, 7, 10, 11, 12, 14, 15, 16, 18} : Finset ℕ))) ∧
    (∀ k ≤ 18, (wordY (markP4W2.compose srcP4) k = 1 ↔
      k ∈ ({0, 1, 3, 4, 5, 7, 8, 9, 11, 12, 15, 16} : Finset ℕ))) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem p4w2_src_not_gridBase : ¬ GridBase (markP4W2.compose srcP4) 4 2 4 := by
  intro h
  have h1 := h 4 (by norm_num) (by norm_num) (by decide +kernel)
  omega

theorem p4w2_src_not_headClear : ¬ HeadClear (markP4W2.compose srcP4) 4 2 4 := by
  intro h
  have h1 := h 1 (by norm_num) (by norm_num) 0 (by norm_num)
  have h2 : heightB (markP4W2.compose srcP4) (1 * 4 + 0) = 1 := by decide +kernel
  omega

theorem p4w2_src_largeHeights : LargeHeights (markP4W2.compose srcP4) 4 2 18 :=
  largeHeights_of_key (by decide +kernel)

/-- The closed words of `p4w2_mat` have the stated supports. -/
theorem p4w2_mat_words : span (markP4W2.compose matP4) = 18 ∧
    (∀ k ≤ 18, (wordX (markP4W2.compose matP4) k = 1 ↔
      k ∈ ({2, 3, 6, 7, 8, 10, 11, 12, 14, 15, 16, 18} : Finset ℕ))) ∧
    (∀ k ≤ 18, (wordY (markP4W2.compose matP4) k = 1 ↔
      k ∈ ({0, 1, 3, 4, 5, 7, 8, 11, 12, 13, 15, 16} : Finset ℕ))) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem p4w2_mat_not_gridBase : ¬ GridBase (markP4W2.compose matP4) 4 2 4 := by
  intro h
  have h1 := h 12 (by norm_num) (by norm_num) (by decide +kernel)
  omega

theorem p4w2_mat_not_headClear : ¬ HeadClear (markP4W2.compose matP4) 4 2 4 := by
  intro h
  have h1 := h 3 (by norm_num) (by norm_num) 0 (by norm_num)
  have h2 : heightB (markP4W2.compose matP4) (3 * 4 + 0) = 1 := by decide +kernel
  omega

theorem p4w2_mat_largeHeights : LargeHeights (markP4W2.compose matP4) 4 2 18 :=
  largeHeights_of_key (by decide +kernel)

/-- The closed words of `p3w1_src` have the stated supports. -/
theorem p3w1_src_words : span (markP3W1.compose srcP3) = 22 ∧
    (∀ k ≤ 22, (wordX (markP3W1.compose srcP3) k = 1 ↔
      k ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 21, 22} : Finset ℕ))) ∧
    (∀ k ≤ 22, (wordY (markP3W1.compose srcP3) k = 1 ↔
      k ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 20, 21} : Finset ℕ))) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem p3w1_src_not_gridBase : ¬ GridBase (markP3W1.compose srcP3) 3 1 7 := by
  intro h
  have h1 := h 3 (by norm_num) (by norm_num) (by decide +kernel)
  omega

theorem p3w1_src_not_headClear : ¬ HeadClear (markP3W1.compose srcP3) 3 1 7 := by
  intro h
  have h1 := h 1 (by norm_num) (by norm_num) 0 (by norm_num)
  have h2 : heightB (markP3W1.compose srcP3) (1 * 3 + 0) = 1 := by decide +kernel
  omega

theorem p3w1_src_largeHeights : LargeHeights (markP3W1.compose srcP3) 3 1 22 :=
  largeHeights_of_key (by decide +kernel)

/-- The closed words of `p3w1_matA` have the stated supports. -/
theorem p3w1_matA_words : span (markP3W1.compose matP3A) = 22 ∧
    (∀ k ≤ 22, (wordX (markP3W1.compose matP3A) k = 1 ↔
      k ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 21, 22} : Finset ℕ))) ∧
    (∀ k ≤ 22, (wordY (markP3W1.compose matP3A) k = 1 ↔
      k ∈ ({0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21} : Finset ℕ))) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem p3w1_matA_not_gridBase : ¬ GridBase (markP3W1.compose matP3A) 3 1 7 := by
  intro h
  have h1 := h 3 (by norm_num) (by norm_num) (by decide +kernel)
  omega

theorem p3w1_matA_not_headClear : ¬ HeadClear (markP3W1.compose matP3A) 3 1 7 := by
  intro h
  have h1 := h 1 (by norm_num) (by norm_num) 0 (by norm_num)
  have h2 : heightB (markP3W1.compose matP3A) (1 * 3 + 0) = 1 := by decide +kernel
  omega

theorem p3w1_matA_largeHeights : LargeHeights (markP3W1.compose matP3A) 3 1 22 :=
  largeHeights_of_key (by decide +kernel)

/-- The closed words of `p3w1_matB` have the stated supports. -/
theorem p3w1_matB_words : span (markP3W1.compose matP3B) = 22 ∧
    (∀ k ≤ 22, (wordX (markP3W1.compose matP3B) k = 1 ↔
      k ∈ ({1, 2, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22} : Finset ℕ))) ∧
    (∀ k ≤ 22, (wordY (markP3W1.compose matP3B) k = 1 ↔
      k ∈ ({0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21} : Finset ℕ))) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem p3w1_matB_not_gridBase : ¬ GridBase (markP3W1.compose matP3B) 3 1 7 := by
  intro h
  have h1 := h 12 (by norm_num) (by norm_num) (by decide +kernel)
  omega

theorem p3w1_matB_not_headClear : ¬ HeadClear (markP3W1.compose matP3B) 3 1 7 := by
  intro h
  have h1 := h 4 (by norm_num) (by norm_num) 0 (by norm_num)
  have h2 : heightB (markP3W1.compose matP3B) (4 * 3 + 0) = 1 := by decide +kernel
  omega

theorem p3w1_matB_largeHeights : LargeHeights (markP3W1.compose matP3B) 3 1 22 :=
  largeHeights_of_key (by decide +kernel)

theorem p4w2_src_privateClear : PrivateClear (markP4W2.compose srcP4) 4 2 4 := by
  intro j h1 h2 r hr1 hr2
  have key : ∀ j < 4, ∀ r < 4, 1 ≤ j → 2 < r → r + 1 < 4 →
      2 ≤ heightB (markP4W2.compose srcP4) (j * 4 + r) := by
    decide +kernel
  exact key j h2 r (by omega) h1 hr1 hr2

theorem p4w2_mat_privateClear : PrivateClear (markP4W2.compose matP4) 4 2 4 := by
  intro j h1 h2 r hr1 hr2
  have key : ∀ j < 4, ∀ r < 4, 1 ≤ j → 2 < r → r + 1 < 4 →
      2 ≤ heightB (markP4W2.compose matP4) (j * 4 + r) := by
    decide +kernel
  exact key j h2 r (by omega) h1 hr1 hr2

theorem p3w1_src_privateClear : PrivateClear (markP3W1.compose srcP3) 3 1 7 := by
  intro j h1 h2 r hr1 hr2
  have key : ∀ j < 7, ∀ r < 3, 1 ≤ j → 1 < r → r + 1 < 3 →
      2 ≤ heightB (markP3W1.compose srcP3) (j * 3 + r) := by
    decide +kernel
  exact key j h2 r (by omega) h1 hr1 hr2

theorem p3w1_matA_privateClear : PrivateClear (markP3W1.compose matP3A) 3 1 7 := by
  intro j h1 h2 r hr1 hr2
  have key : ∀ j < 7, ∀ r < 3, 1 ≤ j → 1 < r → r + 1 < 3 →
      2 ≤ heightB (markP3W1.compose matP3A) (j * 3 + r) := by
    decide +kernel
  exact key j h2 r (by omega) h1 hr1 hr2

theorem p3w1_matB_privateClear : PrivateClear (markP3W1.compose matP3B) 3 1 7 := by
  intro j h1 h2 r hr1 hr2
  have key : ∀ j < 7, ∀ r < 3, 1 ≤ j → 1 < r → r + 1 < 3 →
      2 ≤ heightB (markP3W1.compose matP3B) (j * 3 + r) := by
    decide +kernel
  exact key j h2 r (by omega) h1 hr1 hr2

theorem p4w1_src_not_privateClear : ¬ PrivateClear (markP4W1.compose srcP4) 4 1 4 := by
  intro h
  have h1 := h 1 (by norm_num) (by norm_num) 2 (by norm_num) (by norm_num)
  have h2 : heightB (markP4W1.compose srcP4) (1 * 4 + 2) = 1 := by decide +kernel
  omega

theorem p4w1_mat_not_privateClear : ¬ PrivateClear (markP4W1.compose matP4) 4 1 4 := by
  intro h
  have h1 := h 3 (by norm_num) (by norm_num) 2 (by norm_num) (by norm_num)
  have h2 : heightB (markP4W1.compose matP4) (3 * 4 + 2) = 1 := by decide +kernel
  omega

/-- The composites of the three marks with the row and the column outer of the same span have a
nonempty proper profile: the second word `wordY` is `1` at `k = 1`.  None of them is a single
row. -/
theorem row_col_composites_wordY_one :
    wordY (markP4W1.compose (skewOf [4] [])) 1 = 1 ∧
    wordY (markP4W1.compose (skewOf [1, 1, 1, 1] [])) 1 = 1 ∧
    wordY (markP4W2.compose (skewOf [4] [])) 1 = 1 ∧
    wordY (markP4W2.compose (skewOf [1, 1, 1, 1] [])) 1 = 1 ∧
    wordY (markP3W1.compose (skewOf [7] [])) 1 = 1 ∧
    wordY (markP3W1.compose (skewOf [1, 1, 1, 1, 1, 1, 1] [])) 1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end SkewRestorationClock.Strip
