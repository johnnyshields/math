/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The area arithmetic of the macro chart (`a19residue:macro-area`)

The complete repeated forest of `a19residue:macro-forest` has `M + 1` copies of the overlap `B` at
the shifts `q A` and `M` copies of the weak gap `G_0` at the shifts `q A + s`.  The operations of
the four types (deleting a row or a column, inserting a column or a row) change the weak area
`∑ rows - ∑ columns` by `-(q A + x)` at each `q ∈ 𝒜 = {0, …, M-1} ∖ {u}` and by `+(q A + t)` at
each `q ∈ ℬ = {1, …, M} ∖ {u}`: deleting a row and inserting a column both lower the area, and
deleting a column and inserting a row both raise it.  The theorem gives the area of the parent

`|H| = (M+1)|B| + M|G_0| + M A + (M-1)(t-x)`,

the difference `|H| - |U|` with `|U| = 2|B| + |G_0| + A + t - x`, and the strict inequalities
`|U| < |H|` and `M < |H|`.  The cell diagrams, the legal charts and the formula for `|U|` from the
two-copy lists are not part of this module.
-/

namespace SkewRestorationBash

open Finset

/-- The indices `𝒜 = {0, …, M-1} ∖ {u}` of the row and column deletions. -/
def macroIdxA (M u : ℕ) : Finset ℕ := (Finset.range M).erase u

/-- The indices `ℬ = {1, …, M} ∖ {u}`. -/
def macroIdxB (M u : ℕ) : Finset ℕ := (Finset.Icc 1 M).erase u

theorem macroIdxA_card {M u : ℕ} (hu : u < M) : (macroIdxA M u).card = M - 1 := by
  simp [macroIdxA, Finset.card_erase_of_mem, hu]

theorem macroIdxB_card {M u : ℕ} (hu1 : 1 ≤ u) (hu : u ≤ M) : (macroIdxB M u).card = M - 1 := by
  simp [macroIdxB, Finset.card_erase_of_mem, hu1, hu]

/-- The contact operations raise the weak area by `M A + (M-1)(t - x)`. -/
theorem macro_modification_sum (A t x : ℤ) {M u : ℕ} (hu1 : 1 ≤ u) (hu : u < M) :
    (∑ q ∈ macroIdxB M u, ((q : ℤ) * A + t)) - ∑ q ∈ macroIdxA M u, ((q : ℤ) * A + x) =
      (M : ℤ) * A + ((M : ℤ) - 1) * (t - x) := by
  have hA : u ∈ Finset.range M := Finset.mem_range.mpr hu
  have hB : u ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hu1, hu.le⟩
  have hcA : (macroIdxA M u).card = M - 1 := macroIdxA_card hu
  have hcB : (macroIdxB M u).card = M - 1 := macroIdxB_card hu1 hu.le
  have eB : ∑ q ∈ macroIdxB M u, ((q : ℤ) * A + t) =
      (∑ q ∈ Finset.Icc 1 M, ((q : ℤ) * A + t)) - ((u : ℤ) * A + t) :=
    Finset.sum_erase_eq_sub hB
  have eA : ∑ q ∈ macroIdxA M u, ((q : ℤ) * A + x) =
      (∑ q ∈ Finset.range M, ((q : ℤ) * A + x)) - ((u : ℤ) * A + x) :=
    Finset.sum_erase_eq_sub hA
  have hs : ∀ (c : ℤ), ∑ q ∈ Finset.Icc 1 M, ((q : ℤ) * A + c) =
      ∑ q ∈ Finset.range M, ((q : ℤ) * A + c) + (M : ℤ) * A := by
    intro c
    have h1 : Finset.Icc 1 M = (Finset.range (M + 1)).erase 0 := by
      ext q; simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]; omega
    rw [h1, Finset.sum_erase_eq_sub (Finset.mem_range.mpr (Nat.succ_pos M)),
      Finset.sum_range_succ]
    push_cast
    ring
  rw [eB, eA, hs t]
  have hr : ∀ c : ℤ, ∑ q ∈ Finset.range M, ((q : ℤ) * A + c) =
      A * ∑ q ∈ Finset.range M, (q : ℤ) + (M : ℤ) * c := by
    intro c
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range]
    simp [mul_comm]
  rw [hr t, hr x]
  ring

/-- A block `(X, Z)` of equal length shifted by `c` has the weak area of the unshifted block. -/
theorem shifted_block_area (c : ℤ) (X Z : Finset ℤ) (h : X.card = Z.card) :
    (∑ a ∈ X, (c + a)) - ∑ b ∈ Z, (c + b) = (∑ a ∈ X, a) - ∑ b ∈ Z, b := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, h]
  ring

/-- The weak area of the complete repeated forest, before the contact operations: `M + 1` shifted
copies of `B` and `M` shifted copies of `G_0`. -/
theorem macro_forest_area (A s : ℤ) (M : ℕ) (X Z I J : Finset ℤ) (hB : X.card = Z.card)
    (hG : I.card = J.card) :
    (∑ q ∈ Finset.range (M + 1), ((∑ a ∈ X, ((q : ℤ) * A + a)) - ∑ b ∈ Z, ((q : ℤ) * A + b))) +
      (∑ q ∈ Finset.range M, ((∑ a ∈ I, ((q : ℤ) * A + s + a)) -
        ∑ b ∈ J, ((q : ℤ) * A + s + b))) =
      ((M : ℤ) + 1) * ((∑ a ∈ X, a) - ∑ b ∈ Z, b) + (M : ℤ) * ((∑ a ∈ I, a) - ∑ b ∈ J, b) := by
  have h1 : ∀ q : ℕ, ((∑ a ∈ X, ((q : ℤ) * A + a)) - ∑ b ∈ Z, ((q : ℤ) * A + b)) =
      (∑ a ∈ X, a) - ∑ b ∈ Z, b := fun q => shifted_block_area _ X Z hB
  have h2 : ∀ q : ℕ, ((∑ a ∈ I, ((q : ℤ) * A + s + a)) - ∑ b ∈ J, ((q : ℤ) * A + s + b)) =
      (∑ a ∈ I, a) - ∑ b ∈ J, b := fun q => shifted_block_area _ I J hG
  simp only [h1, h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-- **The area of the parent, the strict area inequalities, and the arithmetic of
`a19residue:macro-area`.**  With `|B|, |G_0| ≥ 0`, `0 ≤ x ≤ s < A`, `0 ≤ t`, `M ≥ 2` and inner span
`A + s ≥ 3`, the parent area `|H|` exceeds the inner area `|U|` and the outer area `M`. -/
theorem macro_area_arith (B G A s t x : ℤ) (M : ℤ) (hB : 0 ≤ B) (hG : 0 ≤ G) (hx : 0 ≤ x)
    (hxs : x ≤ s) (hsA : s < A) (ht : 0 ≤ t) (hM : 2 ≤ M) (hspan : 3 ≤ A + s) :
    ((M + 1) * B + M * G + M * A + (M - 1) * (t - x)) -
        (2 * B + G + A + t - x) =
      (M - 1) * (B + G + A) + (M - 2) * (t - x) ∧
    2 * B + G + A + t - x < (M + 1) * B + M * G + M * A + (M - 1) * (t - x) ∧
    M < (M + 1) * B + M * G + M * A + (M - 1) * (t - x) := by
  have hA2 : 2 ≤ A := by omega
  refine ⟨by ring, ?_, ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr hM) (add_nonneg (add_nonneg hB hG) (sub_nonneg.mpr
      (show x ≤ A + t by omega)))]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hM) (sub_nonneg.mpr (show x ≤ A - 1 by omega)),
      mul_nonneg (show 0 ≤ M - 1 by omega) hB, mul_nonneg (show 0 ≤ M by omega) hG,
      mul_nonneg (show 0 ≤ M - 1 by omega) ht]

end SkewRestorationBash
