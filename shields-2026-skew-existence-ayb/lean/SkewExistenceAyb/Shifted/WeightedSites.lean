/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# The two weighted sites: moving products on a regular class

The step `eq:two-weighted-sites` of the minimum-weight descent of `subsec:equal-head`, used again
for the layer at `n` in `subsec:shifted-axis`.

In step units: `r` is the current period, `M = P / r` the length of the cycle, `q = p / r`,
`R = N / r` for the side `N` of the box, `s = u / r`, and `b = a / r` the position of the carrier
entry.  `τ` is the lower sum on the moving leg and `w` the opposite list on one class modulo `r`.
The telescoped identity is the hypothesis; the conclusion is that every moving product vanishes.
-/

namespace SkewExistenceAyb.Shifted

open Finset

variable {L : Type*} [Field L] [CharZero L] {M : ℕ} [NeZero M]

private theorem vanish_of_root {μ : L} (hμ : IsPrimitiveRoot μ M) (τ w : ZMod M → L)
    (x c : ℤ → L) (s R q b₁ : ℤ) (A : ℤ → Prop)
    (tel : ∀ b, A b → ∀ k : ZMod M,
      τ (k + b) - τ k = x b * (w k - w (k + b + s)) + c b)
    (Mq : (M : ℤ) ∣ q) (MR : (M : ℤ) ∣ R) (Ab₁ : A b₁) (Mb₁ : (M : ℤ) ∣ b₁ + s)
    (A₂ : A (2 * q - 1)) (A₃ : A (R - s - (2 * q - 1)))
    (skew : x (R - s - (2 * q - 1)) = -x (2 * q - 1)) :
    ∀ b, A b → ∀ k : ZMod M, x b * (w k - w (k + b + s)) = 0 := by
  classical
  set ψ : AddChar (ZMod M) L := AddChar.zmodChar M hμ.pow_eq_one with hψ
  have prim : ψ.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root M hμ
  have total : ∀ a : ZMod M, ∑ f : ZMod M, ψ (f * a) = if a = 0 then (M : L) else 0 := by
    intro a
    rw [AddChar.sum_mulShift a prim, ZMod.card]
    split_ifs <;> simp
  set hat : (ZMod M → L) → ZMod M → L := fun g f => ∑ k, ψ (f * k) * g k with hhat
  have shift : ∀ (g : ZMod M → L) (f a : ZMod M),
      hat g f = ψ (f * a) * ∑ k, ψ (f * k) * g (k + a) := by
    intro g f a
    simp only [hhat]
    rw [mul_sum, ← Equiv.sum_comp (Equiv.addRight a)]
    refine sum_congr rfl fun k _ => ?_
    rw [Equiv.coe_addRight, mul_add, AddChar.map_add_eq_mul, mul_assoc, mul_left_comm]
  have shift' : ∀ (g : ZMod M → L) (f a : ZMod M),
      ∑ k, ψ (f * k) * g (k + a) = ψ (-f * a) * hat g f := by
    intro g f a
    rw [shift g f a, ← mul_assoc, ← AddChar.map_add_eq_mul,
      show -f * a + f * a = 0 by ring, AddChar.map_zero_eq_one, one_mul]
  have zpow : ∀ (f : ZMod M) (n : ℤ), ψ (-f * (n : ZMod M)) = ψ (-f) ^ n := by
    intro f n
    rw [mul_comm, ← zsmul_eq_mul, AddChar.map_zsmul_eq_zpow]
  -- the components of every moving product vanish
  have comp : ∀ b, A b → ∀ f : ZMod M,
      hat (fun k => x b * (w k - w (k + b + s))) f = 0 := by
    intro b Ab f
    have form : ∀ b : ℤ, hat (fun k => x b * (w k - w (k + b + s))) f
        = x b * (1 - ψ (-f) ^ (b + s)) * hat w f := by
      intro b
      have e : ∑ k, ψ (f * k) * w (k + b + s) = ψ (-f) ^ (b + s) * hat w f := by
        rw [← zpow, ← shift']
        refine sum_congr rfl fun k _ => ?_
        push_cast
        rw [add_assoc]
      simp only [hhat] at e ⊢
      rw [mul_sub, sub_mul, mul_one]
      calc ∑ k, ψ (f * k) * (x b * (w k - w (k + b + s)))
          = x b * ∑ k, ψ (f * k) * w k - x b * ∑ k, ψ (f * k) * w (k + b + s) := by
            rw [mul_sum, mul_sum, ← sum_sub_distrib]
            exact sum_congr rfl fun k _ => by ring
        _ = _ := by rw [e]; ring
    rw [form]
    by_cases f0 : f = 0
    · subst f0
      rw [neg_zero, AddChar.map_zero_eq_one, one_zpow, sub_self, mul_zero, zero_mul]
    set z := ψ (-f) with hz
    have z0 : z ≠ 0 := by
      intro h
      have e : ψ (-f) * ψ f = 1 := by
        rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
      rw [← hz, h, zero_mul] at e
      exact zero_ne_one e
    have z1 : z ≠ 1 := by
      intro h
      have e : μ ^ (-f).val = 1 := by rw [← AddChar.zmodChar_apply hμ.pow_eq_one]; exact h
      have d := (hμ.pow_eq_one_iff_dvd _).1 e
      have : (-f).val = 0 := Nat.eq_zero_of_dvd_of_lt d (ZMod.val_lt _)
      exact f0 (neg_eq_zero.1 ((ZMod.val_eq_zero _).1 this))
    have period : ∀ n : ℤ, (M : ℤ) ∣ n → z ^ n = 1 := by
      intro n hn
      rw [hz, ← zpow, (ZMod.intCast_zmod_eq_zero_iff_dvd n M).2 hn, mul_zero,
        AddChar.map_zero_eq_one]
    -- the transform of the telescoped identity
    have E : ∀ b, A b → x b * (1 - z ^ (b + s)) * hat w f = (z ^ b - 1) * hat τ f := by
      intro b Ab
      rw [← form]
      have h1 : ∑ k, ψ (f * k) * (τ (k + b) - τ k) = (z ^ b - 1) * hat τ f := by
        simp only [mul_sub, sum_sub_distrib]
        rw [shift', zpow, sub_mul, one_mul]
      have h2 : ∑ k, ψ (f * k) * (τ (k + b) - τ k)
          = hat (fun k => x b * (w k - w (k + b + s))) f + c b * ∑ k, ψ (f * k) := by
        simp only [hhat]
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun k _ => ?_
        rw [tel b Ab k]
        ring
      have h3 : ∑ k, ψ (f * k) = 0 := by
        have := total f
        rw [ite_eq_right f0] at this
        rw [← this]
        exact sum_congr rfl fun k _ => by rw [mul_comm]
      rw [h3, mul_zero, add_zero] at h2
      rw [← h2, h1]
    rw [E b Ab, mul_eq_zero]
    by_cases zs : z ^ s = 1
    swap
    · right
      have e := E b₁ Ab₁
      rw [period _ Mb₁, sub_self, mul_zero, zero_mul] at e
      refine (mul_eq_zero.1 e.symm).resolve_left (sub_ne_zero.2 fun h => zs ?_)
      have := period _ Mb₁
      rwa [zpow_add₀ z0, h, one_mul] at this
    right
    have zq : z ^ (2 * q) = 1 := period _ (Mq.mul_left 2)
    have zR : z ^ R = 1 := period _ MR
    have v₂ : z ^ (2 * q - 1) = z⁻¹ := by rw [zpow_sub_one₀ z0, zq, one_mul]
    have v₃ : z ^ (R - s - (2 * q - 1)) = z := by
      rw [zpow_sub₀ z0, zpow_sub₀ z0, zR, zs, v₂, div_one, one_div, inv_inv]
    have i1 : z⁻¹ - 1 ≠ 0 := sub_ne_zero.2 fun h => z1 (inv_eq_one.1 h)
    have i2 : z - 1 ≠ 0 := sub_ne_zero.2 z1
    have at_site : ∀ b, A b → z ^ b - 1 ≠ 0 → x b * hat w f = -hat τ f := by
      intro b Ab ne
      have e := E b Ab
      rw [zpow_add₀ z0, zs, mul_one] at e
      refine mul_left_cancel₀ ne ?_
      linear_combination -e
    have y₂ := at_site _ A₂ (by rwa [v₂])
    have y₃ := at_site _ A₃ (by rwa [v₃])
    rw [skew, neg_mul, y₂, neg_neg] at y₃
    have : (2 : L) * hat τ f = 0 := by linear_combination y₃
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  -- inversion
  intro b Ab k₀
  set g : ZMod M → L := fun k => x b * (w k - w (k + b + s)) with hg
  have inv : ∑ f : ZMod M, ψ (f * -k₀) * hat g f = (M : L) * g k₀ := by
    simp only [hhat, mul_sum]
    rw [sum_comm]
    have : ∀ k : ZMod M, ∑ f : ZMod M, ψ (f * -k₀) * (ψ (f * k) * g k)
        = if k = k₀ then (M : L) * g k₀ else 0 := by
      intro k
      have e : ∑ f : ZMod M, ψ (f * -k₀) * (ψ (f * k) * g k)
          = (∑ f : ZMod M, ψ (f * (k - k₀))) * g k := by
        rw [sum_mul]
        refine sum_congr rfl fun f _ => ?_
        rw [← mul_assoc, ← AddChar.map_add_eq_mul, ← mul_add, neg_add_eq_sub]
      rw [e, total]
      by_cases h : k = k₀
      · subst h
        rw [ite_eq_left (sub_self _), ite_eq_left rfl]
      · rw [ite_eq_right (sub_ne_zero.2 h), ite_eq_right h, zero_mul]
    simp only [this]
    rw [sum_ite_eq' univ k₀ fun _ => (M : L) * g k₀, ite_eq_left (mem_univ _)]
  rw [sum_eq_zero fun f _ => by rw [comp b Ab f, mul_zero]] at inv
  exact (mul_eq_zero.1 inv.symm).resolve_left (Nat.cast_ne_zero.2 (NeZero.ne M))

/-- **`eq:two-weighted-sites` and its consequence**: from the telescoped identity on the sites of
`A`, every moving product `x_a^u (W_v(j) - W_v(j + a + u))` vanishes.  `A` needs a site `b₁` with
`b₁ + s ≡ 0` (the paper's `a = P - u`), the site `2 q - 1` (`a = 2 p - r`) and its skew mate
`R - s - (2 q - 1)` (`a' = N - u - a`). -/
theorem regular_products_vanish {K : Type*} [Field K] [CharZero K] (τ w : ZMod M → K)
    (x c : ℤ → K) (s R q b₁ : ℤ) (A : ℤ → Prop)
    (tel : ∀ b, A b → ∀ k : ZMod M,
      τ (k + b) - τ k = x b * (w k - w (k + b + s)) + c b)
    (Mq : (M : ℤ) ∣ q) (MR : (M : ℤ) ∣ R) (Ab₁ : A b₁) (Mb₁ : (M : ℤ) ∣ b₁ + s)
    (A₂ : A (2 * q - 1)) (A₃ : A (R - s - (2 * q - 1)))
    (skew : x (R - s - (2 * q - 1)) = -x (2 * q - 1)) :
    ∀ b, A b → ∀ k : ZMod M, x b * (w k - w (k + b + s)) = 0 := by
  intro b Ab k
  set ι := algebraMap K (AlgebraicClosure K) with hι
  have : CharZero (AlgebraicClosure K) := charZero_of_injective_algebraMap ι.injective
  obtain ⟨μ, hμ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) M
  have h := vanish_of_root hμ (ι ∘ τ) (ι ∘ w) (ι ∘ x) (ι ∘ c) s R q b₁ A
    (fun b Ab k => by simp only [Function.comp_apply, ← map_sub, ← map_mul, ← map_add, tel b Ab k])
    Mq MR Ab₁ Mb₁ A₂ A₃ (by simp only [Function.comp_apply, skew, map_neg]) b Ab k
  simp only [Function.comp_apply, ← map_sub, ← map_mul] at h
  exact ι.injective (by rw [h, map_zero])

/-- The hypotheses hold with nonzero carrier entries: `M = q = 3`, `R = 12`, `s = 0`, constant
lists, and the skew pair `x 5 = 1`, `x 7 = -1`. -/
example : ∀ b : ℤ, True → ∀ _k : ZMod 3,
    (fun a : ℤ => if a = 5 then (1 : ℚ) else if a = 7 then -1 else 0) b * ((0 : ℚ) - 0) = 0 :=
  regular_products_vanish (M := 3) (fun _ => 0) (fun _ => 0)
    (fun a : ℤ => if a = 5 then (1 : ℚ) else if a = 7 then -1 else 0) (fun _ => 0) 0 12 3 0
    (fun _ => True) (fun _ _ _ => by simp) dvd_rfl (by norm_num) trivial (by norm_num) trivial
    trivial (by norm_num)

end SkewExistenceAyb.Shifted
