/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# `eq:direct-corners` from the promotion of both indices

The induction of `subsec:row-promotion` along the chain of sources: the direct visible support
puts both indices on `d`; if at each source both indices are promoted at reaches above its
remainder, every nonzero entry has reach equal to the remainder of the last source dividing it.
-/

namespace SkewExistenceAyb.LastCol

variable {K : Type*} [Zero K]

/-- **`eq:direct-corners`.**  `X x J` is `[X]_{x,J}`, `t` the chain `d = t_0 | … | t_{k+1} = b`.
`promote` is the promotion step, a hypothesis here. -/
theorem direct_corners {X : ℕ → ℕ → K} {t : ℕ → ℕ} {b c k : ℕ}
    (last : t (k + 1) = b)
    (support : ∀ x J, 0 < x → x ≤ J → J < b → X x J ≠ 0 → t 0 ∣ x ∧ (t 0 : ℤ) ∣ (c : ℤ) - J)
    (promote : ∀ i ≤ k, ∀ x J, 0 < x → x ≤ J → J < b → X x J ≠ 0 → t i ∣ x →
      (t i : ℤ) ∣ (c : ℤ) - J → c % t i < J - x → t (i + 1) ∣ x ∧ (t (i + 1) : ℤ) ∣ (c : ℤ) - J)
    {x J : ℕ} (hx : 0 < x) (hxJ : x ≤ J) (hJ : J < b) (ne : X x J ≠ 0) :
    ∃ i ≤ k, J = x + c % t i ∧ t i ∣ x := by
  have climb : ∀ m i, i + m = k + 1 → t i ∣ x → (t i : ℤ) ∣ (c : ℤ) - J →
      ∃ i ≤ k, J = x + c % t i ∧ t i ∣ x := by
    intro m
    induction m with
    | zero =>
      intro i hi h _
      rw [show i = k + 1 by omega, last] at h
      exact absurd (Nat.le_of_dvd hx h) (by omega)
    | succ m ih =>
      intro i hi h1 h2
      have hik : i ≤ k := by omega
      -- the reach is congruent to `c`, hence at least the remainder
      have cong : (J - x) % t i = c % t i := by
        have h3 : (t i : ℤ) ∣ (c : ℤ) - ((J - x : ℕ) : ℤ) := by
          rw [Nat.cast_sub hxJ, sub_sub_eq_add_sub, add_sub_right_comm]
          exact Int.dvd_add h2 (Int.natCast_dvd_natCast.2 h1)
        exact Nat.modEq_iff_dvd.2 h3
      have le : c % t i ≤ J - x := cong ▸ Nat.mod_le _ _
      rcases le.eq_or_lt with h | h
      · exact ⟨i, hik, by omega, h1⟩
      · obtain ⟨p1, p2⟩ := promote i hik x J hx hxJ hJ ne h1 h2 h
        exact ih (i + 1) (by omega) p1 p2
  obtain ⟨h1, h2⟩ := support x J hx hxJ hJ ne
  exact climb (k + 1) 0 (by omega) h1 h2

/-- The hypotheses of `direct_corners` hold together with a nonzero entry: `b = 4`, `d = 2`,
`c = 3`, the entry at `(2, 3)`. -/
theorem direct_corners_nonvacuous :
    ∃ (X : ℕ → ℕ → ℚ) (t : ℕ → ℕ), t 0 ∣ t 1 ∧ t 1 = 4 ∧
      (∀ x J, 0 < x → x ≤ J → J < 4 → X x J ≠ 0 → t 0 ∣ x ∧ (t 0 : ℤ) ∣ (3 : ℕ) - (J : ℤ)) ∧
      (∀ x J, X x J ≠ 0 → ¬3 % t 0 < J - x) ∧ X 2 3 ≠ 0 := by
  refine ⟨fun x J => if x = 2 ∧ J = 3 then 1 else 0, fun i => if i = 0 then 2 else 4,
    by norm_num, rfl, ?_, ?_, by norm_num⟩
  · intro x J _ _ _ h
    have : x = 2 ∧ J = 3 := by_contra fun hh => h (ite_eq_right hh)
    obtain ⟨rfl, rfl⟩ := this
    norm_num
  · intro x J h
    have : x = 2 ∧ J = 3 := by_contra fun hh => h (ite_eq_right hh)
    obtain ⟨rfl, rfl⟩ := this
    norm_num

end SkewExistenceAyb.LastCol
