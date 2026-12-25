/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The singular shift at equal totals (`subsec:tied-first`)

`B` is the leading profile sampled on the grid, odd of period `P ≥ 3`, with `B 1 ≠ 0`, and `T`
the sampled list of one grade over `M` ages, `P ∣ M`.  The two-split equation

`(B i + B j) T (i + j) = B i T j + B j T i`

holds for `i, j ≤ M - 2` with `i + j ≤ M - 1`, at the last sum only when both `i` and `j` are
off `P ℤ`.  Then `T` is constant through the last age `M - 1`.

* `TiedList`: the hypotheses.
* `TiedList.constant`: `T i = T 0` for `i < M`.
* `tiedList_witness`: the hypotheses are satisfiable.
-/

namespace SkewExistenceAyb.FirstGrid

variable {K : Type*} [Field K]

/-- The data of the singular shift of `eq:tied-regular`. -/
structure TiedList (B : ℤ → K) (T : ℕ → K) (P M : ℕ) : Prop where
  three : 3 ≤ P
  dvd : P ∣ M
  long : P < M
  odd : ∀ x, B (-x) = -B x
  periodic : ∀ x, B (x + P) = B x
  first : B 1 ≠ 0
  split : ∀ i j : ℕ, i + 2 ≤ M → j + 2 ≤ M → i + j + 1 ≤ M →
    (i + j + 2 ≤ M ∨ ¬P ∣ i ∧ ¬P ∣ j) → (B i + B j) * T (i + j) = B i * T j + B j * T i

namespace TiedList

variable {B : ℤ → K} {T : ℕ → K} {P M : ℕ}

private theorem reflect (h : TiedList B T P M) (i : ℕ) (iM : i + 1 ≤ M) :
    B ((M - 1 - i : ℕ) : ℤ) = -B ((i + 1 : ℕ) : ℤ) := by
  obtain ⟨c, hc⟩ := h.dvd
  have per : Function.Periodic B (P : ℤ) := h.periodic
  have := per.int_mul c (-((i + 1 : ℕ) : ℤ))
  rw [h.odd] at this
  rw [← this]
  congr 1
  have : (M : ℤ) = P * c := by exact_mod_cast hc
  rw [show M - 1 - i = M - (i + 1) by omega, Nat.cast_sub iM, this]
  push_cast
  ring

/-- An active age below `M - 1` carries the value at `0`. -/
private theorem active (h : TiedList B T P M) [NeZero (2 : K)] {j : ℕ} (jM : j + 2 ≤ M)
    (act : B j ≠ 0) : T j = T 0 := by
  have := h.three
  have := h.long
  have := h.dvd
  have b0 : B 0 = 0 := by
    have e := h.odd 0
    rw [neg_zero] at e
    have two : (2 : K) * B 0 = 0 := by linear_combination e
    exact (mul_eq_zero.1 two).resolve_left two_ne_zero
  have e := h.split 0 j (by omega) jM (by omega) (Or.inl (by omega))
  rw [Nat.cast_zero, b0, zero_add, Nat.zero_add, zero_mul, zero_add] at e
  exact mul_left_cancel₀ act e

/-- An inactive age carries its value up to any later age reached through inactive ages. -/
private theorem forward (h : TiedList B T P M) {i : ℕ} (i1 : i + 2 ≤ M) (off : B i = 0)
    (ok : i + 3 ≤ M ∨ ¬P ∣ i) : T (i + 1) = T i := by
  have := h.three
  have := h.long
  have one : ¬P ∣ 1 := fun c => by
    have := Nat.le_of_dvd one_pos c
    omega
  have e := h.split 1 i (by omega) i1 (by omega) (by
    rcases ok with c | c
    · exact Or.inl (by omega)
    · exact Or.inr ⟨one, c⟩)
  rw [off, Nat.cast_one, add_zero, zero_mul, add_zero, Nat.add_comm 1 i] at e
  exact mul_left_cancel₀ h.first e

private theorem walk (h : TiedList B T P M) [NeZero (2 : K)] {w i : ℕ} (wM : w + 1 ≤ M)
    (iw : i ≤ w) (act : B w ≠ 0) (low : w + 2 ≤ M) : T i = T 0 := by
  induction hk : w - i generalizing i with
  | zero =>
    obtain rfl : i = w := by omega
    exact h.active low act
  | succ k ih =>
    by_cases c : B i = 0
    · rw [← h.forward (by omega) c (Or.inl (by omega))]
      exact ih (by omega) (by omega)
    · exact h.active (by omega) c

/-- **The singular shift.** -/
theorem top (h : TiedList B T P M) [NeZero (2 : K)] : T (M - 1) = T 0 := by
  classical
  have := h.three
  have := h.long
  have bP : B ((P - 1 : ℕ) : ℤ) = -B 1 := by
    have e := h.periodic (-1)
    rw [h.odd] at e
    rw [← e, Nat.cast_sub (by omega : 1 ≤ P)]
    congr 1
  -- the last jump
  have jump : ∃ i, 1 ≤ i ∧ i + 2 ≤ P ∧ B (i : ℤ) ≠ B ((i + 1 : ℕ) : ℤ) ∧
      B ((i + 1 : ℕ) : ℤ) = -B 1 := by
    set S := (Finset.Ico 1 (P - 1)).filter fun i : ℕ => B (i : ℤ) ≠ B ((i + 1 : ℕ) : ℤ) with hS
    have ne : S.Nonempty := by
      by_contra c
      have same : ∀ k, k + 2 ≤ P → B ((k + 1 : ℕ) : ℤ) = B 1 := by
        intro k
        induction k with
        | zero => exact fun _ => by simp
        | succ k ih =>
          intro hk
          rw [← ih (by omega)]
          by_contra d
          exact c ⟨k + 1, Finset.mem_filter.2
            ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, Ne.symm d⟩⟩
      have e := same (P - 2) (by omega)
      rw [show P - 2 + 1 = P - 1 by omega, bP] at e
      have two : (2 : K) * B 1 = 0 := by linear_combination -e
      exact h.first ((mul_eq_zero.1 two).resolve_left two_ne_zero)
    have mem := S.max'_mem ne
    obtain ⟨range, differ⟩ := Finset.mem_filter.1 mem
    obtain ⟨lo, hi⟩ := Finset.mem_Ico.1 range
    refine ⟨S.max' ne, lo, by omega, differ, ?_⟩
    have tail : ∀ k, S.max' ne + 1 ≤ k → k + 1 ≤ P → B (k : ℤ) = B ((S.max' ne + 1 : ℕ) : ℤ) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact fun _ => rfl
      | succ k hk ih =>
        intro kP
        rw [← ih (by omega)]
        by_contra d
        have := S.le_max' k (Finset.mem_filter.2
          ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, Ne.symm d⟩)
        omega
    rw [← tail (P - 1) (by omega) (by omega), bP]
  obtain ⟨i, i1, iP, differ, next⟩ := jump
  have nxt : B ((i + 1 : ℕ) : ℤ) ≠ 0 := by rw [next]; exact neg_ne_zero.2 h.first
  have ji := h.reflect i (by omega)
  have offi : ¬P ∣ i := fun c => by
    have := Nat.le_of_dvd (by omega) c
    omega
  have offj : ¬P ∣ M - 1 - i := fun c => by
    have : P ∣ i + 1 := by
      have d := Nat.dvd_sub h.dvd c
      rwa [show M - (M - 1 - i) = i + 1 by omega] at d
    have := Nat.le_of_dvd (by omega) this
    omega
  have tj : T (M - 1 - i) = T 0 := h.active (by omega) (by rw [ji]; exact neg_ne_zero.2 nxt)
  have e := h.split i (M - 1 - i) (by omega) (by omega) (by omega) (Or.inr ⟨offi, offj⟩)
  rw [show i + (M - 1 - i) = M - 1 by omega, ji, tj] at e
  by_cases c : B i = 0
  · rw [c, zero_add, zero_mul, zero_add] at e
    have ti : T (M - 1) = T i := mul_left_cancel₀ (neg_ne_zero.2 nxt) e
    have act : B ((P - 1 : ℕ) : ℤ) ≠ 0 := by rw [bP]; exact neg_ne_zero.2 h.first
    rw [ti]
    exact h.walk (w := P - 1) (by omega) (by omega) act (by omega)
  · rw [h.active (by omega) c] at e
    have : (B i - B ((i + 1 : ℕ) : ℤ)) * (T (M - 1) - T 0) = 0 := by linear_combination e
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 differ))

/-- **The list of the grade is constant through the last age**, so the shift by one grid step is
trivial at every age below `M - 1`. -/
theorem constant (h : TiedList B T P M) [NeZero (2 : K)] {i : ℕ} (iM : i < M) : T i = T 0 := by
  have := h.three
  have := h.long
  have key : ∀ k i, i + k + 1 = M → T i = T 0 := by
    intro k
    induction k with
    | zero =>
      intro i hi
      rw [show i = M - 1 by omega]
      exact h.top
    | succ k ih =>
      intro i hi
      by_cases c : B i = 0
      swap
      · exact h.active (by omega) c
      have ok : i + 3 ≤ M ∨ ¬P ∣ i := by
        rcases Nat.lt_or_ge (i + 2) M with d | d
        · exact Or.inl d
        refine Or.inr fun e => ?_
        have : P ∣ 2 := by
          have f := Nat.dvd_sub h.dvd e
          rwa [show M - i = 2 by omega] at f
        have := Nat.le_of_dvd two_pos this
        omega
      rw [← h.forward (by omega) c ok]
      exact ih (i + 1) (by omega)
  exact key (M - 1 - i) i (by omega)

end TiedList

/-- The profile `0, 1, -1` of period `3`. -/
private def sample (x : ℤ) : ℚ := if x % 3 = 1 then 1 else if x % 3 = 2 then -1 else 0

/-- **The hypotheses are satisfiable**: period `3`, nine ages. -/
theorem tiedList_witness : TiedList sample (fun _ => (1 : ℚ)) 3 9 := by
  refine ⟨le_rfl, by norm_num, by norm_num, fun x => ?_, fun x => ?_, by norm_num [sample],
    fun _ _ _ _ _ _ => by ring⟩
  · unfold sample
    rcases (by omega : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2) with c | c | c
    · rw [c, show (-x) % 3 = 0 by omega]
      norm_num
    · rw [c, show (-x) % 3 = 2 by omega]
      norm_num
    · rw [c, show (-x) % 3 = 1 by omega]
      norm_num
  · unfold sample
    rw [Nat.cast_ofNat, Int.add_emod_right]

end SkewExistenceAyb.FirstGrid
