/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The singular class of the minimum-weight descent

The step of `subsec:equal-head` on the class `r ℤ / P ℤ`, used again for the layer at `n` in
`subsec:shifted-axis`: the moving products on the two small legs, plus lower terms which are
functions of one argument alone, sum to zero.  The mixed difference from `-u` gives an additive
law, and the maximum argument kills every moving product.  No generation hypothesis is needed.
-/

namespace SkewExistenceAyb.Shifted

variable {G K : Type*} [AddCommGroup G] [Finite G] [Field K] [CharZero K]

/-- The additive law `(L_a + L_b) (W_a + W_b - W_{a+b}) = 0` with `W 0 = 0` kills every active
value. -/
private theorem active_value {L W : G → K} (W0 : W 0 = 0)
    (law : ∀ a b, (L a + L b) * (W a + W b - W (a + b)) = 0) :
    ∀ a, L a ≠ 0 → W a = 0 := by
  classical
  intro a0 ha0
  by_contra ne
  have := Fintype.ofFinite G
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual ℚ K, f (W a0) ≠ 0 := by
    by_contra c
    push Not at c
    exact ne ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 c)
  obtain ⟨a, ha, max⟩ := Finset.exists_max_image (Finset.univ.filter fun a => L a ≠ 0)
    (fun a => |f (W a)|) ⟨a0, by simpa using ha0⟩
  rw [Finset.mem_filter] at ha
  have La := ha.2
  have pos : 0 < |f (W a)| :=
    (abs_pos.2 hf).trans_le (max a0 (by simpa using ha0))
  have big : ∀ n : ℕ, 2 ≤ n → W (n • a) = n • W a → L (n • a) = 0 := by
    intro n n2 e
    by_contra c
    have h := max (n • a) (by simpa using c)
    rw [e, map_nsmul, nsmul_eq_mul, abs_mul, Nat.abs_cast] at h
    have : (2 : ℚ) * |f (W a)| ≤ n * |f (W a)| :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast n2) pos.le
    linarith
  have mult : ∀ n : ℕ, W (n • a) = n • W a := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n, ih with
      | 0, _ => rw [zero_nsmul, zero_nsmul, W0]
      | 1, _ => rw [one_nsmul, one_nsmul]
      | 2, _ =>
        have h := law a a
        rw [two_nsmul, two_nsmul]
        have two : L a + L a ≠ 0 := by
          rw [← two_mul]
          exact mul_ne_zero two_ne_zero La
        exact (sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left two)).symm
      | n + 3, ih =>
        have e := ih (n + 2) (by omega)
        have z := big (n + 2) (by omega) e
        have h := law a ((n + 2) • a)
        rw [z, add_zero] at h
        have h' := sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left La)
        rw [show (n + 3) • a = a + (n + 2) • a from succ_nsmul' a (n + 2),
          show (n + 3) • W a = W a + (n + 2) • W a from succ_nsmul' (W a) (n + 2), ← e]
        exact h'.symm
  have h := mult (addOrderOf a)
  rw [addOrderOf_nsmul_eq_zero, W0, eq_comm, smul_eq_zero] at h
  rcases h with h | h
  · exact (addOrderOf_pos a).ne' h
  · rw [h, map_zero, abs_zero] at pos
    exact lt_irrefl _ pos

/-- The additive law with `W 0 = 0` makes every active step a period of `W`. -/
private theorem active_period {L W : G → K} (W0 : W 0 = 0)
    (law : ∀ a b, (L a + L b) * (W a + W b - W (a + b)) = 0) :
    ∀ a, L a ≠ 0 → ∀ b, W (a + b) = W b := by
  intro a La b
  have val := active_value W0 law
  have Wa := val a La
  by_contra ne
  have inactive : ∀ c, W (a + c) ≠ W c → L c = -L a ∧ W c = 0 := by
    intro c hc
    have h := law a c
    rw [Wa, zero_add] at h
    have e : L c = -L a := by
      have := (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 (Ne.symm hc))
      linear_combination this
    refine ⟨e, val c ?_⟩
    rw [e]
    exact neg_ne_zero.2 La
  obtain ⟨-, Wb⟩ := inactive b ne
  set v := W (a + b) with hv
  have v0 : v ≠ 0 := by rwa [Wb] at ne
  -- the nonzero level propagates along the step
  have chain : ∀ n : ℕ, W ((n + 1) • a + b) = v := by
    intro n
    induction n with
    | zero => rw [zero_add, one_nsmul]
    | succ n ih =>
      have e : (n + 1 + 1) • a + b = a + ((n + 1) • a + b) := by
        rw [succ_nsmul' a (n + 1), add_assoc]
      rw [e]
      by_contra c
      obtain ⟨-, z⟩ := inactive ((n + 1) • a + b) (by rwa [ih])
      exact v0 (ih ▸ z)
  have o := addOrderOf_pos a
  have h := chain (addOrderOf a - 1)
  rw [Nat.sub_add_cancel o, addOrderOf_nsmul_eq_zero, zero_add, Wb] at h
  exact v0 h.symm

/-- **The singular class**: if `x_a (W j - W (j+a+u)) + x_j (W a - W (a+j+u))` is a sum of a
function of `a` and a function of `j`, then every moving product vanishes. -/
theorem singular_products_vanish (x W Φ Ψ : G → K) (u : G)
    (h : ∀ a j, x a * (W j - W (j + a + u)) + x j * (W a - W (a + j + u)) = Φ a + Ψ j) :
    ∀ a j, x a * (W j - W (j + a + u)) = 0 := by
  set L : G → K := fun α => x (α - u) with hL
  set V : G → K := fun t => W (t - u) - W (-u) with hV
  have V0 : V 0 = 0 := by simp [hV]
  set S : G → G → K := fun α β =>
    L α * (V β - V (α + β)) + L β * (V α - V (α + β)) with hS
  have sep : ∀ α β, S α β = Φ (α - u) + Ψ (β - u) := by
    intro α β
    rw [← h]
    simp only [hS, hL, hV]
    rw [show β - u + (α - u) + u = α + β - u by abel,
      show α - u + (β - u) + u = α + β - u by abel]
    ring
  have S0 : ∀ β, S 0 β = -(L β * V β) := by
    intro β
    simp only [hS, zero_add, V0]
    ring
  have S0' : ∀ α, S α 0 = -(L α * V α) := by
    intro α
    simp only [hS, add_zero, V0]
    ring
  have law : ∀ α β, (L α + L β) * (V α + V β - V (α + β)) = 0 := by
    intro α β
    have mixed : S α β - S 0 β - S α 0 + S 0 0 = 0 := by
      rw [sep, sep, sep, sep]
      ring
    rw [S0 β, S0' α, S0 0, V0] at mixed
    simp only [hS] at mixed
    linear_combination mixed
  intro a j
  by_cases xa : x a = 0
  · rw [xa, zero_mul]
  have La : L (a + u) ≠ 0 := by simpa [hL] using xa
  have p := active_period V0 law (a + u) La (j + u)
  simp only [hV] at p
  rw [show a + u + (j + u) - u = j + a + u by abel, show j + u - u = j by abel,
    sub_left_inj] at p
  rw [p, sub_self, mul_zero]

/-- The hypotheses hold with a nonzero carrier list: `x = 1` and a constant opposite list. -/
example : ∀ a j : ZMod 3, (fun _ => (1 : ℚ)) a * ((fun _ => (5 : ℚ)) j - (fun _ => 5) (j + a + 1))
    = 0 :=
  singular_products_vanish (fun _ => (1 : ℚ)) (fun _ => 5) (fun _ => 0) (fun _ => 0) 1
    fun _ _ => by simp

end SkewExistenceAyb.Shifted
