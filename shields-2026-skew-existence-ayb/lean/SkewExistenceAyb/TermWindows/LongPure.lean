/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.TermWindows.PureSteps
import SkewExistenceAyb.OriginalStop.Independent

/-!
# Pure comparisons on the longer projected side

In `subsec:projected-grid`, if the tested cost is below the first pulse and below `L`,
only the original leading carrier can enter the pure period test. The two actual lifts
of a safe leading site have matching positive costs, and no older term at either lift.
-/

namespace SkewExistenceAyb.TermWindows

open Finset SkewExistenceAyb SkewExistenceAyb.OriginalStop

variable {K : Type*} [Field K] [CharZero K]
variable {X Y : ℕ → ℕ → K} {n e H δ d t p L Q s i₀ : ℕ} {f : ZMod d → K}

/-- Both opposite phases have their fitted pure step for a cost below the first pulse and the
old spacing. The simultaneous omission occurs only when `p` divides the current total minus
the original carrier total. -/
theorem Band.long_pure_step (B : Band X Y n e H δ d t f)
    (HN : H ≤ n) (L_p : L ∣ p) (p_m : p ∣ n - H) (p_Q : p ∣ Q)
    (Q_pos : 0 < Q) (m_big : 2 * Q + p ≤ n - H) (e_p : e < p)
    (X_zero : ∀ a, X a 0 = 0) (old : ∀ a b, X a b ≠ 0 → a + b < n - δ → L ∣ a ∧ L ∣ b)
    (col_supp : ∀ u, X (n - H - u) u ≠ 0 → p ∣ u)
    (col_gen : AddSubgroup.closure
      {z : ZMod ((n - H) / p) | ∃ i, i < (n - H) / p ∧ X (n - H - i * p) (i * p) ≠ 0 ∧
        (i : ZMod ((n - H) / p)) = z} = ⊤)
    (lead : X (n - H - Q) Q ≠ 0) {w : ℕ} (wL : w < L) (wR : w < H - δ)
    {x : ℤ} (x0 : -(e : ℤ) ≤ x) (xn : x + p < n) (xfit : x + p + w ≤ n + e)
    (axis : x + w ≠ 0) (except : ¬((p : ℤ) ∣ (n : ℤ) - x ∧ (p : ℤ) ∣ x + w)) :
    tabC Y n w (x + p) = tabC Y n w x := by
  have Lp := Nat.le_of_dvd (by omega : 0 < p) L_p
  refine independent_period_of_pure B.X_skew B.Y_skew X_zero B.X_low B.Y_low B.pol HN p_m p_Q
    Q_pos m_big e_p (wL.trans_le Lp) (by omega) (fun i j lo hi => ?_) col_supp col_gen lead
    x x0 xn xfit axis except
  by_contra ne
  obtain ⟨li, lj⟩ := old i j ne (by omega)
  have dv := Nat.dvd_sub (dvd_add li lj) (L_p.trans p_m)
  have := Nat.le_of_dvd (by omega : 0 < i + j - (n - H)) dv
  omega

/-- The main inputs to `PureInputs` on the longer side. The older-term class mean and the
zero at the actual zero site are supplied separately; the two safe anchors annihilate the
entire older sum before any mean is taken. -/
theorem Band.pureInputs_of_long (B : Band X Y n e H δ d t f)
    (HN : H ≤ n) (dH : d ∣ H) (dL : d ∣ L) (L_p : L ∣ p) (p_m : p ∣ n - H) (p_Q : p ∣ Q)
    (Q_pos : 0 < Q) (m_big : 2 * Q + p ≤ n - H) (tL : t + e < L) (long : t + d ≤ H)
    (X_zero : ∀ a, X a 0 = 0) (old : ∀ a b, X a b ≠ 0 → a + b < n - δ → L ∣ a ∧ L ∣ b)
    (col_supp : ∀ u, X (n - H - u) u ≠ 0 → p ∣ u)
    (col_gen : AddSubgroup.closure
      {z : ZMod ((n - H) / p) | ∃ i, i < (n - H) / p ∧ X (n - H - i * p) (i * p) ≠ 0 ∧
        (i : ZMod ((n - H) / p)) = z} = ⊤)
    (lead : X (n - H - Q) Q ≠ 0) (es : e < s) (se : s ≤ t + e) (foreign : ¬d ∣ s)
    (i₀_pos : 0 < i₀) (i₀_le : i₀ ≤ p) (di₀ : d ∣ i₀) (safe : ¬(L : ℤ) ∣ (i₀ : ℤ) - H)
    (anchor_ne : tabC Y n 0 i₀ ≠ 0)
    (leading_step : tabC Y n 0 ((i₀ : ℤ) + p) = tabC Y n 0 i₀)
    (old_mean : ∀ i : ℤ, (d : ℤ) ∣ i → 0 < i → i < p → ∀ c : ℕ, c < d →
      (c : ZMod d) ≠ 0 → (c : ZMod d) ≠ δ - s →
      ∑ k ∈ range (p / d), ∑ y ∈ range (H - δ), tabX X n H y i *
        (tabC Y n (H - δ + s - y) ((c : ℤ) + k * d)
          + tabC Y n (H - δ + s - y) (n + δ - s - i - ((c : ℤ) + k * d))) = 0)
    (zero : tabC Y n s 0 = 0) : PureInputs X Y n e H δ d t s p i₀ := by
  have p0 := Nat.pos_of_dvd_of_pos p_Q Q_pos
  have Lp := Nat.le_of_dvd p0 L_p
  have dp := dL.trans L_p
  have pQ := Nat.le_of_dvd Q_pos p_Q
  have width := B.width
  have e_p : e < p := by omega
  have room : 3 * p + s ≤ n := by omega
  have pre (w : ℕ) :=
    B.long_pure_step HN L_p p_m p_Q Q_pos m_big e_p X_zero old col_supp col_gen lead (w := w)
  have LpZ : (L : ℤ) ∣ p := Int.natCast_dvd_natCast.2 L_p
  have Lm : (L : ℤ) ∣ (n : ℤ) - H := by exact_mod_cast L_p.trans p_m
  have old_zero {i : ℤ} {y : ℕ} (yp : y < H - δ) (off : ¬(L : ℤ) ∣ i - H) :
      tabX X n H y i = 0 := by
    unfold tabX zent
    split_ifs with c
    · by_contra ne
      have mem := Int.natCast_dvd_natCast.2 (old _ _ ne (by omega)).1
      rw [Int.toNat_of_nonneg c.1] at mem
      exact off (by convert dvd_sub Lm mem using 1; ring)
    · rfl
  refine ⟨p0, dp, i₀_pos, i₀_le, di₀, by omega, by omega, by omega, anchor_ne, ?_, ?_, ?_,
    old_mean, zero⟩
  · intro u us
    rcases Nat.eq_zero_or_pos u with rfl | hu
    · exact leading_step
    apply pre u (x := i₀) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rintro ⟨v, _⟩
    apply safe
    have dv := dvd_sub Lm (LpZ.trans v)
    rwa [show (n : ℤ) - H - (n - i₀) = i₀ - H by ring] at dv
  · intro r rs dr j j0 jf jx jy
    have safe' : ¬(L : ℤ) ∣ (i₀ : ℤ) + p - H := by
      intro v
      apply safe
      have dv := dvd_sub v LpZ
      rwa [show (i₀ : ℤ) + p - H - p = i₀ - H by ring] at dv
    rw [sum_eq_zero, sum_eq_zero]
    · intro y hy
      rw [old_zero (mem_range.1 hy) safe, zero_mul]
    · intro y hy
      rw [old_zero (mem_range.1 hy) safe', zero_mul]
  · intro i i0 ifit
    apply pre s (x := i) (by omega) (by omega) i0 (by omega) (by omega) (by omega)
    rintro ⟨left, right⟩
    have pH : (p : ℤ) ∣ (n : ℤ) - H := by exact_mod_cast p_m
    have v := dvd_sub (dvd_add left right) pH
    rw [show (n : ℤ) - i + (i + s) - (n - H) = ((H + s : ℕ) : ℤ) by push_cast; ring] at v
    exact foreign ((Nat.dvd_add_right dH).1 (dp.trans (Int.natCast_dvd_natCast.1 v)))

end SkewExistenceAyb.TermWindows
