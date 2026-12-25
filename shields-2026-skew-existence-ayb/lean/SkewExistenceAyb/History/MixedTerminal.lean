/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.Charges
import SkewExistenceAyb.History.HighChoice

/-!
# `app:cutoffs`: the mixed terminal test on the normalized arrays

The identity behind `eq:short-mixed`: at the exponents `x s`, `y s`, `k - z s`, `z = x + y - R`,
with no earlier direct term at `x` and `y`, the two direct parts are
`A_x (U_z - U_y) + A_y (U_z - U_x)` and their sum is the sum of the three charges.  When the
charges cancel, this is `eq:short-mixed` with no joint term, and `high_choice_alone` applies.
-/

namespace SkewExistenceAyb.History

open Finset SkewGluing SkewExistenceAyb.Induction SkewExistenceAyb.Boxes

variable {F B : Diagram} {N m n : ℕ} {h : Coequal F B N} {X Y : ℕ → ℕ → HField}

/-- **The direct part of a grid leg with no earlier term** is its term at the score `R`. -/
theorem direct_single {R s γ x : ℕ} (γs : γ < s) (xR : x ≤ R)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (lower : ∀ l < R, x ≤ l → X (x * s) ((l - x) * s) = 0) (g : ℕ → HField) (b : ℕ) :
    ∑ q ∈ range (b + 1), (if x * s + q ≤ R * s + γ then X (x * s) q * g q else 0)
      = if (R - x) * s ≤ b then X (x * s) ((R - x) * s) * g ((R - x) * s) else 0 := by
  have s0 : 0 < s := by omega
  have at_R : x * s + (R - x) * s = R * s := by
    rw [← add_mul, Nat.add_sub_cancel' xR]
  have other : ∀ q, q ≠ (R - x) * s →
      (if x * s + q ≤ R * s + γ then X (x * s) q * g q else 0) = 0 := by
    intro q ne
    split_ifs with le
    swap
    · rfl
    rcases eq_or_ne (X (x * s) q) 0 with z | nz
    · rw [z, zero_mul]
    obtain ⟨-, d, hd⟩ := grid _ _ le nz
    have lt : x + d < R + 1 := by
      refine Nat.lt_of_mul_lt_mul_left (a := s) ?_
      rw [mul_add, mul_add, mul_one, mul_comm s x, mul_comm s R, ← hd]
      omega
    have ne' : x + d ≠ R := fun e => ne (by
      rw [hd, mul_comm]
      congr 1
      omega)
    have := lower (x + d) (by omega) (by omega)
    rw [show x + d - x = d by omega, mul_comm d, ← hd] at this
    rw [this, zero_mul]
  split_ifs with c
  · rw [sum_eq_single ((R - x) * s) (fun q _ ne => other q ne)
      (fun h => absurd (mem_range.2 (Nat.lt_succ_of_le c)) h), ite_eq_left (by omega)]
  · exact sum_eq_zero fun q hq => other q (by
      have := mem_range.1 hq
      omega)

/-- **The mixed terminal test.**  `x + y = R + z`, `0 < z`; `c = n + v - z s` is private; no
earlier direct term at `x`, `y`.  `A_x = X_{x s, (R-x) s}`, `U_y` the cycle of grade `v` at
`y s`. -/
theorem mixed_terminal (H : ArrayFacts N m n (ent h.xM) X Y) {R s γ v x y z c : ℕ}
    (γs : γ < s) (x0 : x ≤ R) (y0 : y ≤ R) (sum : x + y = R + z)
    (total : z * s + c = n + v)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (priv : ¬s ∣ c) (xN : x * s ≤ N) (yN : y * s ≤ N) (cN : c ≤ N)
    (lowerx : ∀ l < R, x ≤ l → X (x * s) ((l - x) * s) = 0)
    (lowery : ∀ l < R, y ≤ l → X (y * s) ((l - y) * s) = 0) :
    let A := fun x => X (x * s) ((R - x) * s)
    let U := fun y => cycleY Y n v ((y * s : ℕ) : ℤ)
    A x * (U y - U z) + A y * (U x - U z)
      + (charge X Y n R s γ v (x * s) (y * s : ℕ) + charge X Y n R s γ v (y * s) c
        + charge X Y n R s γ v c (x * s : ℕ)) = 0 := by
  intro A U
  have zs : z * s + (R - x) * s = y * s := by
    rw [← add_mul]
    congr 1
    omega
  have zs' : z * s + (R - y) * s = x * s := by
    rw [← add_mul]
    congr 1
    omega
  have whole : x * s + y * s + c = R * s + (n + v) := by
    have : x * s + y * s = R * s + z * s := by rw [← add_mul, ← add_mul, sum]
    omega
  -- the two readings of the cycle
  have Uz : Y (z * s) c = U z := by
    change _ = cycleY Y n v _
    unfold cycleY atZ
    have e : (n : ℤ) + v - ((z * s : ℕ) : ℤ) = c := by
      have := congrArg (Nat.cast : ℕ → ℤ) total
      push_cast at this ⊢
      linear_combination -this
    rw [e, ite_eq_left (show 0 ≤ ((z * s : ℕ) : ℤ) ∧ 0 ≤ (c : ℤ) by omega), Int.toNat_natCast,
      Int.toNat_natCast]
  have private_side : ∀ d w : ℕ, z * s + d * s = w * s →
      (if d * s ≤ c then Y (c - d * s) (w * s) else 0) = -U w := by
    intro d w dw
    change _ = -cycleY Y n v _
    unfold cycleY atZ
    have tz := congrArg (Nat.cast : ℕ → ℤ) total
    have dz := congrArg (Nat.cast : ℕ → ℤ) dw
    push_cast at tz dz
    by_cases le : d * s ≤ c
    · have e : (n : ℤ) + v - ((w * s : ℕ) : ℤ) = (c - d * s : ℕ) := by
        rw [Nat.cast_sub le]
        push_cast
        linear_combination -tz + dz
      rw [ite_eq_left le, e, ite_eq_left (show 0 ≤ ((w * s : ℕ) : ℤ) ∧ 0 ≤ ((c - d * s : ℕ) : ℤ)
          by omega), Int.toNat_natCast, Int.toNat_natCast, H.Y_skew]
    · have neg : ¬(0 ≤ (n : ℤ) + v - ((w * s : ℕ) : ℤ)) := by
        have : (c : ℤ) < (d * s : ℕ) := by exact_mod_cast not_le.1 le
        push_cast at this ⊢
        omega
      rw [ite_eq_right le, ite_eq_right fun e => neg e.2, neg_zero]
  have direct : ∀ (x y : ℕ), x ≤ R → y ≤ R → z * s + (R - x) * s = y * s →
      (∀ l < R, x ≤ l → X (x * s) ((l - x) * s) = 0) →
      ∑ q ∈ range (y * s + 1), (if x * s + q ≤ R * s + γ then X (x * s) q * Y (y * s - q) c else 0)
        + ∑ q ∈ range (c + 1),
          (if x * s + q ≤ R * s + γ then X (x * s) q * Y (c - q) (y * s) else 0)
        = A x * (U z - U y) := by
    intro x y xR _ e low
    rw [direct_single γs xR grid low (fun q => Y (y * s - q) c),
      direct_single γs xR grid low (fun q => Y (c - q) (y * s)), ite_eq_left (by omega),
      show y * s - (R - x) * s = z * s by omega, Uz]
    have second : (if (R - x) * s ≤ c then A x * Y (c - (R - x) * s) (y * s) else 0)
        = A x * -U y := by
      rw [← private_side (R - x) y e, mul_ite, mul_zero]
    change A x * U z + (if (R - x) * s ≤ c then A x * Y (c - (R - x) * s) (y * s) else 0) = _
    rw [second]
    ring
  have e := legTerm_sum H xN yN cN
  have second : legTerm X Y (y * s) c (x * s)
      = (∑ q ∈ range (x * s + 1),
            (if y * s + q ≤ R * s + γ then X (y * s) q * Y (x * s - q) c else 0)
          + ∑ q ∈ range (c + 1),
            (if y * s + q ≤ R * s + γ then X (y * s) q * Y (c - q) (x * s) else 0))
        - charge X Y n R s γ v (y * s) c := by
    rw [legTerm_eq H (γ := γ) (show y * s + c + x * s = R * s + (n + v) by omega), add_comm
      (∑ q ∈ range (c + 1), _)]
  rw [legTerm_eq H (γ := γ) whole, second,
    legTerm_private H (show c + x * s + y * s = R * s + (n + v) by omega) grid priv,
    direct x y x0 y0 zs lowerx, direct y x y0 x0 zs' lowery] at e
  linear_combination -e

/-- **`high_choice_alone` on the arrays.**  If at all protected pairs the three charges cancel,
the joint term is absent and the current table `U` is constant on `[1, R]`. -/
theorem current_table_constant (H : ArrayFacts N m n (ent h.xM) X Y) {R s γ v L : ℕ}
    (γs : γ < s) (L0 : 0 < L) (large : 3 * L + 1 ≤ R)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u') (RN : R * s ≤ N)
    (lower : ∀ x, 0 < x → x ≤ R → (¬L ∣ x ∨ R - L < x) → ∀ l < R, x ≤ l →
      X (x * s) ((l - x) * s) = 0)
    (third : ∀ z, 0 < z → z < R →
      ¬s ∣ n + v - z * s ∧ z * s ≤ n + v ∧ n + v - z * s ≤ N)
    (charges : ∀ x y z, 0 < x → x ≤ R → 0 < y → y ≤ R → 0 < z → z < R → x + y = R + z →
      (¬L ∣ x ∨ R - L < x) → (¬L ∣ y ∨ R - L < y) →
      charge X Y n R s γ v (x * s) (y * s : ℕ) + charge X Y n R s γ v (y * s) ((n + v - z * s :
        ℕ) : ℤ)
        + charge X Y n R s γ v (n + v - z * s) (x * s : ℕ) = 0)
    (per : ∀ y, 0 < y → y + L ≤ R →
      cycleY Y n v (((y + L) * s : ℕ) : ℤ) = cycleY Y n v ((y * s : ℕ) : ℤ))
    (generate : AddSubgroup.closure {d : ZMod L | ∃ y, L < y ∧ y < R ∧ (¬L ∣ y ∨ R - L < y) ∧
      X (y * s) ((R - y) * s) ≠ 0 ∧ d = ((R - y : ℕ) : ZMod L)} = ⊤) :
    ∀ y, 0 < y → y ≤ R → cycleY Y n v ((y * s : ℕ) : ℤ) = cycleY Y n v ((R * s : ℕ) : ℤ) := by
  refine high_choice_alone L0 large (A := fun x => X (x * s) ((R - x) * s)) (J := 0)
    (U := fun y => cycleY Y n v ((y * s : ℕ) : ℤ)) (W := 0)
    (fun x y z Lx xR Ly yR z0 zR sum px py => ?_) (fun _ _ _ _ _ => rfl) per generate
  have x0 : 0 < x := by omega
  have y0 : 0 < y := by omega
  obtain ⟨priv, zk, cN⟩ := third z z0 zR
  have e := mixed_terminal (v := v) (c := n + v - z * s) H γs xR yR sum (by omega) grid priv
    ((Nat.mul_le_mul_right s xR).trans RN) ((Nat.mul_le_mul_right s yR).trans RN) cN
    (lower x x0 xR px) (lower y y0 yR py)
  dsimp only at e
  rw [charges x y z x0 xR y0 yR z0 zR sum px py, add_zero] at e
  simpa only [Pi.zero_apply, zero_mul, add_zero] using e

end SkewExistenceAyb.History
