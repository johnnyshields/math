/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boxes.CutHigher

/-!
# An instance at period `3` of the hypotheses on a board of `lem:two-cuts`

A board of span `12` and reach `0` over `HField` with the proper diagonal `(0, 1, -1)` of least
period `3`: `Boxes.LowerFacts`, `Boxes.BoardCuts`, `Boxes.LargeZero` and `Boxes.CoreInputs` hold
on it (`cut_inputs_satisfiable`).
It is a solution of `eq:ordered` with zero derivative; it is **not** the board of two words.
-/

namespace SkewExistenceAyb.Boxes.CutInstance

open Finset Function SkewExistenceAyb SkewExistenceAyb.Placements

/-- The cycle `(0, 1, -1)`. -/
def bz (i : ZMod 3) : ℤ := if i = 1 then 1 else if i = 2 then -1 else 0

/-- The list: the cycle on the antidiagonal of span `12`. -/
def xz (i j : ℕ) : ℤ := if i + j = 12 then bz i else 0

/-- Twice the kernel. -/
def cz (i j : ℕ) : ℤ :=
  if i + j = 12 ∧ (i = 2 ∨ i = 5 ∨ i = 8 ∨ i = 9 ∨ i = 11) then 2
  else if i = 6 ∧ j = 6 then 1 else 0

/-- `eq:ordered` with zero derivative, at twice the kernel. -/
theorem ordered_int : ∀ a < 13, ∀ b < 13, ∀ k < 12,
    linearPart cz xz a b k + 2 * quadPart xz a b k = 0 := by
  decide +kernel

theorem xz_skew (i j : ℕ) : xz i j = -xz j i := by
  unfold xz
  rw [Nat.add_comm j i]
  by_cases h : i + j = 12
  · rw [ite_eq_left h, ite_eq_left h]
    have e : (j : ZMod 3) = -(i : ZMod 3) := by
      have := congrArg (fun n : ℕ => (n : ZMod 3)) h
      simp only [Nat.cast_add] at this
      rw [show ((12 : ℕ) : ZMod 3) = 0 by decide] at this
      exact eq_neg_of_add_eq_zero_right this
    rw [e]
    have odd : ∀ z : ZMod 3, bz z = -bz (-z) := by decide
    exact odd _
  · rw [ite_eq_right h, ite_eq_right h, neg_zero]

/-- The board. -/
noncomputable def board : Board HField where
  l := 12
  e := 0
  C i j := (cz i j : HField) / 2
  X i j := (xz i j : HField)
  deriv _ _ _ := 0
  skew i j := by rw [xz_skew, Int.cast_neg]
  reach i j h := by
    rw [xz, ite_eq_right (by omega), Int.cast_zero]
  X_supp i j h := by
    by_cases e : i + j = 12
    · omega
    · rw [xz, ite_eq_right e, Int.cast_zero]
  ordered a b k ha hb hk := by
    have z := congrArg (fun n : ℤ => (n : HField))
      (ordered_int a (by omega) b (by omega) k hk)
    have lin : linearPart (fun i j => (cz i j : HField) / 2) (fun i j => (xz i j : HField)) a b k
        = Int.cast (linearPart cz xz a b k : ℤ) / (2 : HField) := by
      simp only [linearPart, Int.cast_add, Int.cast_sub, Int.cast_sum, Int.cast_mul, add_div,
        sub_div, sum_div]
      refine congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ ?_) ?_
      all_goals exact sum_congr rfl fun _ _ => by ring
    have quad : quadPart (fun i j => (xz i j : HField)) a b k
        = (Int.cast (quadPart xz a b k : ℤ) : HField) := by
      simp only [quadPart, Int.cast_add, Int.cast_sub, Int.cast_sum, Int.cast_mul]
    rw [lin, quad]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_zero] at z
    have two : (2 : HField) ≠ 0 := two_ne_zero
    field_simp
    linear_combination -z

/-- The cycle over `HField`. -/
noncomputable def cyc (i : ZMod 3) : HField := (bz i : HField)

/-- The arms of positive cost vanish. -/
theorem arm_pos {u i : ℕ} (hu : 0 < u) : board.arm u i = 0 := by
  unfold Board.arm armF
  split_ifs with h
  · change (xz i (12 + u - 0 - i) : HField) = 0
    change i + 0 ≤ 12 + u at h
    rw [xz, ite_eq_right (by omega), Int.cast_zero]
  · rfl

theorem arm_zero {i : ℕ} (hi : i ≤ 12) : board.arm 0 i = cyc i := by
  unfold Board.arm armF
  have h : i + board.e ≤ board.l + 0 := hi
  rw [ite_eq_left h]
  change (xz i (12 + 0 - 0 - i) : HField) = _
  rw [xz, ite_eq_left (by omega)]
  rfl

theorem facts : LowerFacts board 3 0 cyc where
  zero := rfl
  deriv _ _ _ _ _ _ := rfl
  span := by decide
  odd i := by
    have h : ∀ z : ZMod 3, bz (0 - z) = -bz z := by decide
    rw [cyc, cyc, Nat.cast_zero, h, Int.cast_neg]
  diag i _ il _ := arm_zero il.le
  arms v v0 _ i _ _ _ := by rw [arm_pos v0, arm_pos v0]

/-- The cycle is nonzero and has least period `3`. -/
theorem cyc_least : cyc ≠ 0 ∧ ∀ p, Periodic cyc p → p = 0 := by
  have one : cyc 1 = 1 := by
    rw [cyc, show bz 1 = 1 by decide, Int.cast_one]
  have zero : cyc 0 = 0 := by
    rw [cyc, show bz 0 = 0 by decide, Int.cast_zero]
  refine ⟨fun h => one_ne_zero (one.symm.trans (congrFun h 1)), fun p hp => ?_⟩
  have h := hp 0
  rw [zero_add, zero] at h
  have z : bz p = 0 := Int.cast_eq_zero.1 h
  have only : ∀ q : ZMod 3, bz q = 0 → q = 0 := by decide
  exact only p z

/-- The diagonal entries of the kernel agree at the private translates. -/
theorem ent_int (T : Fin 3) (x : Fin 12) : 0 < x.1 → x.1 + 3 + T.1 < 12 → x.1 % 3 ≠ 0 →
    (x.1 + T.1) % 3 ≠ 0 →
    cz x.1 (12 - (x.1 + T.1)) = cz (x.1 + 3) (12 - (x.1 + 3 + T.1)) := by
  revert T x
  decide

theorem cutDiff_zero {T : ℕ} (hT : T < 3) (x : ℕ) : cutDiff board 3 0 T x = 0 := by
  unfold cutDiff
  split_ifs with p
  swap
  · rfl
  obtain ⟨x0, xl, x1, x2⟩ := p
  change x + 3 + T < 12 at xl
  have m1 : x % 3 ≠ 0 := fun e =>
    x1 ((ZMod.natCast_eq_zero_iff x 3).2 (Nat.dvd_of_mod_eq_zero e))
  have m2 : (x + T) % 3 ≠ 0 := fun e => x2 (by
    rw [← Nat.cast_add, Nat.cast_zero]
    exact (ZMod.natCast_eq_zero_iff _ 3).2 (Nat.dvd_of_mod_eq_zero e))
  have val : ∀ y : ℕ, y + T ≤ 12 →
      board.ent y (y + T : ℕ) = (cz y (12 - (y + T)) : HField) / 2 := by
    intro y hy
    change cint (fun i j => (cz i j : HField) / 2) y ((12 : ℕ) - (y + T : ℕ)) = _
    rw [cint, ite_eq_left (by omega), show ((y : ℤ)).toNat = y by omega,
      show (((12 : ℕ) : ℤ) - ((y + T : ℕ) : ℤ)).toNat = 12 - (y + T) by omega]
  rw [val x (by omega), val (x + 3) (by omega),
    ent_int ⟨T, hT⟩ ⟨x, by omega⟩ x0 xl m1 m2, sub_self]

theorem core {T : ℕ} (hT : T < 3) : CoreInputs board 3 0 T cyc where
  higher x h _ _ _ _ _ _ _ := by
    have z : ∀ (y : ℤ) (I J : ℕ), ∑ u ∈ Ico 1 (board.l + 1), board.armsZ y T h I J u = 0 := by
      intro y I J
      refine sum_eq_zero fun u hu => ?_
      have u0 : 0 < u := by
        rw [mem_Ico] at hu
        omega
      simp only [Board.armsZ, arm_pos u0, add_zero, zero_mul, sub_zero]
    unfold HigherAgree
    rw [z, z]
  initial h := absurd h (lt_irrefl 0)
  diagonal x := by rw [cutDiff_zero hT, mul_zero]

/-- The only individual entries off the diagonal of the board vanish. -/
theorem ent_off {x y : ℕ} (h : x < y) (hy : y ≤ 12) : board.ent x y = 0 := by
  change cint (fun i j => (cz i j : HField) / 2) x ((12 : ℕ) - y) = _
  rw [cint, ite_eq_left (by omega), show ((x : ℤ)).toNat = x by omega,
    show (((12 : ℕ) : ℤ) - (y : ℤ)).toNat = 12 - y by omega, cz, ite_eq_right (by omega),
    ite_eq_right (by omega), Int.cast_zero, zero_div]

theorem large : LargeZero board 3 0 := by
  intro x r br le _
  change x + r ≤ 12 at le
  exact ent_off (by omega) le

theorem cuts : BoardCuts board 3 3 3 where
  bA := le_rfl
  AN := show 3 + 3 ≤ 12 by omega
  bC := le_rfl
  CN := show 3 + 3 ≤ 12 by omega
  dA := dvd_rfl
  dC := show 3 ∣ 12 - 3 by decide
  zA x y h1 h2 h3 := ent_off (by omega) h3
  zC x y h1 h2 h3 := ent_off (by omega) h3

end SkewExistenceAyb.Boxes.CutInstance

namespace SkewExistenceAyb.Boxes

open Function SkewExistenceAyb.Placements

/-- **An instance with `b = 3`**: a board over `HField` with a nonzero cycle of least period `3`
on which `LowerFacts`, the cuts, `LargeZero` and `CoreInputs` hold, the last at every reach below
`3`. -/
theorem cut_inputs_satisfiable :
    ∃ (Bd : Board HField) (B : ZMod 3 → HField), B ≠ 0 ∧ (∀ p, Periodic B p → p = 0) ∧
      Bd.l = 12 ∧ LowerFacts Bd 3 0 B ∧ BoardCuts Bd 3 3 3 ∧ LargeZero Bd 3 0 ∧
      ∀ T < 3, CoreInputs Bd 3 0 T B :=
  ⟨CutInstance.board, CutInstance.cyc, CutInstance.cyc_least.1, CutInstance.cyc_least.2, rfl,
    CutInstance.facts, CutInstance.cuts, CutInstance.large, fun _ hT => CutInstance.core hT⟩

end SkewExistenceAyb.Boxes
