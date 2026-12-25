/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.Charges
import SkewExistenceAyb.History.PrivateSpan

/-!
# `subsec:lag-row`: the `D = s` private legs on the normalized arrays

The charges `eq:cost-charge` of the arrays of `eq:lower-original` vanish on every private leg,
given the vanishing rows, the description of the posts through the first counted cost and the
measured `s`-cycles `f`.
-/

namespace SkewExistenceAyb.History

open Finset SkewGluing SkewExistenceAyb.Induction SkewExistenceAyb.Boxes

variable {F B : Diagram} {N m n : ℕ} {h : Coequal F B N} {X Y : ℕ → ℕ → HField}

/-- The charge on the true positions is the charge on the completed cycles. -/
theorem charge_eq_cycleCharge {R s γ e v : ℕ} (NR : N = R * s + γ) (nN : n + e = N)
    (f : ℕ → ZMod s → HField)
    (cycle : ∀ j ≤ v, ∀ x : ℤ, min 0 ((j : ℤ) - e) ≤ x → x ≤ max (N : ℤ) (n + j) →
      cycleY Y n j x = f j x)
    {I x : ℕ} (IN : I ≤ N) (xN : x ≤ N) (third : R * s + n + v ≤ I + x + N)
    (total : I + x ≤ R * s + n + v) :
    charge X Y n R s γ v I x = cycleCharge (postCoeff X R s) f γ v I (x : ZMod s) := by
  refine sum_congr rfl fun u hu => ?_
  have um := mem_Ioc.1 hu
  have j : v - u ≤ v := Nat.sub_le _ _
  have c : ((v - u : ℕ) : ℤ) = v - (u : ℤ) := Nat.cast_sub um.2
  have cast : ((R * s : ℕ) : ℤ) = R * s := Nat.cast_mul _ _
  have e₁ := cycle _ j (x : ℤ) (by omega) (by omega)
  have e₂ := cycle _ j ((x : ℤ) + I - R * s - u) (by omega) (by omega)
  rw [e₁, e₂]
  simp

/-- **The inputs of the three private legs from the arrays.**  `rows`: the rows below the lag and
the whole rows `s + i`, `0 < i < κ`.  `low`: through cost `κ` a post at a private leg has a grid
mate or is counted at `κ`.  `cycle`: `f j` is the completed `s`-cycle of grade `j` on the true
positions. -/
theorem privateSpan_of_arrays (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s γ e κ g β : ℕ} [NeZero s] (large : 5 ≤ R) (γs : γ < s) (es : e < s) (gs : g ∣ s)
    (gκ : g ∣ κ) (sum_le : κ + g ≤ s) (γκ : γ < κ) (βg : β < g)
    (NR : N = R * s + γ) (nN : n + e = N)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (rows : ∀ I J, ¬s ∣ I → I < s + κ → R * s + γ < I + J → I + J ≤ R * s + (κ + β) → X I J = 0)
    (low : ∀ I J, ¬s ∣ I → I ≤ N → R * s + γ < I + J → I + J ≤ R * s + κ → X I J ≠ 0 →
      s ∣ J ∨ (I + J = R * s + κ ∧ g ∣ I))
    (f : ℕ → ZMod s → HField) (period : ∀ j < β, ∀ x, f j (x + g) = f j x)
    (cycle : ∀ j ≤ κ + β, ∀ x : ℤ, min 0 ((j : ℤ) - e) ≤ x → x ≤ max (N : ℤ) (n + j) →
      cycleY Y n j x = f j x) :
    PrivateSpan (postCoeff X R s) f R γ e κ g β := by
  have g0 : 0 < g := Nat.lt_of_le_of_lt (Nat.zero_le _) βg
  have gκ' : g ≤ κ := Nat.le_of_dvd (by omega) gκ
  have s0 : 0 < s := by omega
  have vs : κ + β < s := by omega
  have R5 : 5 * s ≤ R * s := Nat.mul_le_mul_right s large
  have read : ∀ I x : ℕ, I ≤ N → x ≤ N → R * s + n + (κ + β) ≤ I + x + N →
      I + x ≤ R * s + n + (κ + β) →
      charge X Y n R s γ (κ + β) I x
        = cycleCharge (postCoeff X R s) f γ (κ + β) I (x : ZMod s) := fun I x IN xN third total =>
    charge_eq_cycleCharge NR nN f cycle IN xN third total
  refine
    { large := large, γs := γs, es := es, gs := gs, gκ := gκ, sum_le := sum_le, γκ := γκ
      βg := βg, period := period
      skew := fun u _ I J IJ => ?_
      rows := fun u hu I pI Il => ?_
      low := fun u hu uκ I pI Il ne => ?_
      reflect := fun j jv y => ?_
      triple := fun I₁ I₂ I₃ p1 p2 p3 n1 n2 n3 sum => ?_ }
  · unfold postCoeff
    rw [ite_eq_left (show I ≤ R * s + u by omega), ite_eq_left (show J ≤ R * s + u by omega),
      show R * s + u - I = J by omega, show R * s + u - J = I by omega, H.X_skew]
  · have um := mem_Ioc.1 hu
    unfold postCoeff
    rw [ite_eq_left (show I ≤ R * s + u by omega)]
    exact rows _ _ pI Il (by omega) (by omega)
  · have um := mem_Ioc.1 hu
    unfold postCoeff at ne
    split_ifs at ne with le
    swap
    · exact absurd rfl ne
    rcases low I (R * s + u - I) pI (by omega) (by omega) (by omega) ne with d | ⟨d, gI⟩
    · left
      have z := (ZMod.natCast_eq_zero_iff _ _).2 d
      rw [Nat.cast_sub le, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero,
        zero_add, sub_eq_zero] at z
      exact z.symm
    · exact Or.inr ⟨by omega, gI⟩
  · -- reflection, read at a representative in `[j, j + s)`
    set x₀ := j + (y - (j : ZMod s)).val with hx
    have lt : (y - (j : ZMod s)).val < s := ZMod.val_lt _
    have cx : (x₀ : ZMod s) = y := by
      rw [hx, Nat.cast_add, ZMod.natCast_zmod_val]
      ring
    have a := cycle j jv (x₀ : ℤ) (by omega) (by omega)
    have b := cycle j jv ((n : ℤ) + j - x₀) (by omega) (by omega)
    rw [cycleY_skew H, a] at b
    have c : (((n : ℤ) + j - x₀ : ℤ) : ZMod s) = (γ : ZMod s) - e + j - y := by
      have z : ((n + e : ℕ) : ZMod s) = ((R * s + γ : ℕ) : ZMod s) := by rw [nN, NR]
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add] at z
      push_cast [cx]
      linear_combination z
    rw [c, Int.cast_natCast, cx] at b
    exact b.symm
  · have e := charge_sum_private (γ := γ) (v := κ + β) H (R := R) (s := s) (a := I₁) (b := I₂)
      (c := I₃) (by omega) grid p1 p2 p3 (by omega) (by omega) (by omega)
    rwa [read I₁ I₂ (by omega) (by omega) (by omega) (by omega),
      read I₂ I₃ (by omega) (by omega) (by omega) (by omega),
      read I₃ I₁ (by omega) (by omega) (by omega) (by omega)] at e

/-- **The private charges of the arrays vanish.** -/
theorem private_charges_vanish (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s γ e κ g β : ℕ} [NeZero s] (large : 5 ≤ R) (γs : γ < s) (es : e < s) (gs : g ∣ s)
    (gκ : g ∣ κ) (sum_le : κ + g ≤ s) (γκ : γ < κ) (βg : β < g)
    (NR : N = R * s + γ) (nN : n + e = N)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (rows : ∀ I J, ¬s ∣ I → I < s + κ → R * s + γ < I + J → I + J ≤ R * s + (κ + β) → X I J = 0)
    (low : ∀ I J, ¬s ∣ I → I ≤ N → R * s + γ < I + J → I + J ≤ R * s + κ → X I J ≠ 0 →
      s ∣ J ∨ (I + J = R * s + κ ∧ g ∣ I))
    (f : ℕ → ZMod s → HField) (period : ∀ j < β, ∀ x, f j (x + g) = f j x)
    (cycle : ∀ j ≤ κ + β, ∀ x : ℤ, min 0 ((j : ℤ) - e) ≤ x → x ≤ max (N : ℤ) (n + j) →
      cycleY Y n j x = f j x)
    {I x : ℕ} (priv : ¬s ∣ I) (IN : I ≤ N) (xN : x ≤ N)
    (third : R * s + n + (κ + β) ≤ I + x + N) (total : I + x ≤ R * s + n + (κ + β)) :
    charge X Y n R s γ (κ + β) I x = 0 := by
  have P := privateSpan_of_arrays H large γs es gs gκ sum_le γκ βg NR nN grid rows low f period
    cycle
  have : 0 < g := Nat.lt_of_le_of_lt (Nat.zero_le _) βg
  have : g ≤ κ := Nat.le_of_dvd (by omega) gκ
  have : 5 * s ≤ R * s := Nat.mul_le_mul_right s large
  rw [charge_eq_cycleCharge NR nN f cycle IN xN third total]
  exact P.private_charge_zero priv (by omega) _

end SkewExistenceAyb.History
