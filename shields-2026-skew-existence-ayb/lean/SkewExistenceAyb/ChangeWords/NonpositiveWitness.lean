/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ChangeWords.NonpositiveSquare

/-!
# A nonzero instance of the data of the induction for `eq:nonpositive-square`

`q = 2`, `p = 8`, `P = 2`, `H = c = e = 1`, `n = 24`, with nonzero leading and positive layers and
nonzero constant lists.
-/

namespace SkewExistenceAyb.ChangeWords

/-- The layers of the instance. -/
private def wC (j : ℕ) (x : ℤ) : ℚ :=
  if j = 0 then
    if 0 < x ∧ x < 24 ∧ 2 ∣ x then (if x < 12 then 1 else if 12 < x then -1 else 0) else 0
  else if j = 1 then
    if x = 2 ∨ x = 10 then 1 else if x = 21 ∨ x = 13 then -1 else 0
  else 0

private theorem wC0 {x : ℤ} (h : wC 0 x ≠ 0) : 0 < x ∧ x < 24 ∧ 2 ∣ x := by
  by_contra c
  exact h (by simp [wC, c])

private theorem wC1 {x : ℤ} (h : wC 1 x ≠ 0) : x = 2 ∨ x = 10 ∨ x = 21 ∨ x = 13 := by
  by_contra c
  refine h ?_
  have a : ¬(x = 2 ∨ x = 10) := by omega
  have b : ¬(x = 21 ∨ x = 13) := by omega
  simp [wC, a, b]

private theorem wC2 {j : ℕ} (h : 1 < j) (x : ℤ) : wC j x = 0 := by
  have a : j ≠ 0 := by omega
  have b : j ≠ 1 := by omega
  simp [wC, a, b]

private theorem wCj {j : ℕ} {x : ℤ} (h : wC j x ≠ 0) : j = 0 ∨ j = 1 := by
  by_contra c
  exact h (wC2 (by omega) x)

theorem nonpositiveData_witness :
    NonpositiveData (K := ℚ) wC (fun _ _ => 1) 24 2 8 2 1 1 1 3 := by
  have two : wC 0 2 = 1 := by norm_num [wC]
  refine
    { q_pos := by omega
      q_n := by omega
      q_p := by omega
      q_P := by omega
      P_pos := by omega
      size := by omega
      room := by omega
      grades := by omega
      high := fun j x h => wC2 h x
      low := ?_
      skew := ?_
      lead := fun x h => (wC0 h).2.2
      anchor := by rw [show ((2 : ℕ) : ℤ) = 2 by rfl, two]; exact one_ne_zero
      probe0 := by norm_num [wC]
      probe := ?_
      gen := ?_
      gen_scaled := ?_
      land := ?_
      square := by intros; simp }
  · intro j x h
    rcases wCj h with rfl | rfl
    · have := wC0 h
      omega
    · have := wC1 h
      omega
  · intro j x
    by_cases h0 : j = 0
    · subst h0
      simp only [wC, ite_true, Nat.cast_ofNat, Nat.cast_zero, sub_zero]
      split_ifs <;> first | omega | norm_num
    by_cases h1 : j = 1
    · subst h1
      simp only [wC, one_ne_zero, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one]
      split_ifs <;> first | omega | norm_num
    · rw [wC2 (by omega), wC2 (by omega), neg_zero]
  · intro j hj
    have a : j ≠ 0 := by omega
    by_cases h1 : j = 1
    · subst h1
      norm_num [wC]
    · rw [wC2 (by omega), wC2 (by omega)]
  · refine AddSubgroup.subset_closure (Set.mem_insert_of_mem _ ⟨by norm_num, by norm_num, ?_⟩)
    rw [show ((2 : ℕ) : ℤ) = 2 by rfl, two]
    exact one_ne_zero
  · rw [eq_top_iff]
    rintro z -
    have one : (1 : ZMod (24 / 2)) ∈ AddSubgroup.closure
        {z : ZMod (24 / 2) | ∃ i, i < 24 / 2 ∧ wC 0 ((2 * i : ℕ) : ℤ) ≠ 0
          ∧ (i : ZMod (24 / 2)) = z} := by
      refine AddSubgroup.subset_closure ⟨1, by omega, ?_, Nat.cast_one⟩
      rw [show ((2 * 1 : ℕ) : ℤ) = 2 by rfl, two]
      exact one_ne_zero
    have := AddSubgroup.nsmul_mem _ one z.val
    rwa [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val] at this
  · intro w _ j _ x y h st
    have t : top 24 1 w ≤ 23 := by
      unfold top
      omega
    rcases wCj h with rfl | rfl <;> omega

end SkewExistenceAyb.ChangeWords
