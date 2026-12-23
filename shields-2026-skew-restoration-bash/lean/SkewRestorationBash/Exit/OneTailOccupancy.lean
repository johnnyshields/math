/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# Sign and monotonicity of binary occupancy changes

If the changes \(z_i\in\{-1,0,1\}\) of a binary occupancy across one edge satisfy
\(\sum z_i^2=b\sum z_i\) with \(b=\pm1\), every nonzero change equals \(b\).  If this holds on
every edge of a path with one common \(b\), and a position is occupied at the first site and
vacant at the last, then \(b=-1\) and every occupancy is nonincreasing along the path.

Sorry-free.
-/

namespace SkewRestorationBash

section Occupancy

/-- Every nonzero change has the common sign. -/
theorem occupancy_change_sign {ι : Type*} [Fintype ι] (z : ι → ℤ) (b : ℤ)
    (hb : b = 1 ∨ b = -1) (hz : ∀ i, z i = -1 ∨ z i = 0 ∨ z i = 1)
    (h : ∑ i, z i ^ 2 = b * ∑ i, z i) : ∀ i, z i = 0 ∨ z i = b := by
  have hnn : ∀ i, 0 ≤ z i ^ 2 - b * z i := by
    intro i
    rcases hb with rfl | rfl <;> rcases hz i with h1 | h1 | h1 <;> simp [h1]
  have hsum : ∑ i, (z i ^ 2 - b * z i) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h]; ring
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp hsum
  intro i
  have hi := h0 i (Finset.mem_univ i)
  rcases hb with rfl | rfl <;> rcases hz i with h1 | h1 | h1 <;> simp [h1] at hi ⊢

/-- **Monotone occupancy.**  Binary occupancies \(n_j\) along \(M+1\) sites, with the common
sign equation on every edge, an occupied position at site \(0\) and a vacant one at site \(M\):
the sign is \(-1\) and every position is nonincreasing. -/
theorem occupancy_monotone {ι : Type*} [Fintype ι] (n : ℕ → ι → ℤ) (M : ℕ) (b : ℤ)
    (hb : b = 1 ∨ b = -1) (hbin : ∀ j ≤ M, ∀ i, n j i = 0 ∨ n j i = 1)
    (hedge : ∀ j < M, ∑ i, (n (j + 1) i - n j i) ^ 2 = b * ∑ i, (n (j + 1) i - n j i))
    (c : ι) (h0 : n 0 c = 1) (hM : n M c = 0) :
    b = -1 ∧ ∀ j < M, ∀ i, n (j + 1) i ≤ n j i := by
  have hsign : ∀ j < M, ∀ i, n (j + 1) i - n j i = 0 ∨ n (j + 1) i - n j i = b := by
    intro j hj
    apply occupancy_change_sign _ b hb _ (hedge j hj)
    intro i
    have h1 := hbin j hj.le i
    have h2 := hbin (j + 1) hj i
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
  have hbm : b = -1 := by
    rcases hb with rfl | rfl
    · exfalso
      have hmono : ∀ j ≤ M, 1 ≤ n j c := by
        intro j hj
        induction j with
        | zero => rw [h0]
        | succ j ih =>
          have := hsign j (by omega) c
          have := ih (by omega)
          rcases hbin (j + 1) hj c with h | h <;> omega
      have := hmono M le_rfl
      omega
    · rfl
  refine ⟨hbm, fun j hj i => ?_⟩
  have := hsign j hj i
  rcases this with h | h <;> subst hbm <;> omega

end Occupancy

end SkewRestorationBash
