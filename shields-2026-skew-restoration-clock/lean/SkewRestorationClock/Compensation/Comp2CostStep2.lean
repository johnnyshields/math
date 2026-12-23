/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2CostCorner

/-!
# Case 2 of `eq:private-square`: the fourth corner

`lem:two-input`: "Let `B(j, l)` be the sum of the two orders restricted to `t ≥ -T` at the current
cost.  On this rectangle the first order is unchanged on replacing `l` by `l'`, and the second on
replacing `j` by `j'`.  Thus `B(j, l) = B(j', l) + B(j, l') - B(j', l') = 0`."

In the second case the reduced bracket equation is available on the rows `i = C + j + l ≤ b`.  For
a column pair `(j, l)` with `C + j + l > b` both columns are at least `m - C`, and the other three
corners `(j', l)`, `(j, l')`, `(j', l')`, `j' = j mod f`, `l' = l mod f`, lie on available rows.

* `Bc_zero_avail`, `Bc_zero_missing`: the real-space identity `S1 + S1' = 0` at the current cost;
* `hB_fourier2`: the identity through the current cost;
* `CostStep2`, `costStep2_fourier`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewRestorationClock.Domino SkewRestorationClock.Operators PowerSeries SkewGluing

open Classical

variable {p : ℕ}

/-- The identity on an available row: the two orders at the current cost cancel. -/
theorem Bc_zero_avail (hp : 0 < p) {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    {g n T b : ℕ} [NeZero n] (hJ : PrivJoint g (g * n) P (T : ℤ)) {σ : ℤ} (hσ : ¬ (g : ℤ) ∣ σ)
    {C : ℤ}
    (hrow : ∀ j l i : ℕ, j < g * n → l < g * n → (i : ℤ) = C + j + l → ¬ g ∣ i → i ≤ b →
      ReducedRow P Q g b T C j l i)
    (c b' : Fin g) (x y : ZMod n)
    (hav : C + (jj g n c x : ℤ) + (jj g n b' y : ℤ) ≤ b) :
    S1 P Q g n T b σ c x b' y C + S1 P Q g n T b σ b' y c x C = 0 := by
  by_cases hσc : (g : ℤ) ∣ ((c : ℕ) : ℤ) + ((b' : ℕ) : ℤ) + C - σ
  · have hσc' : (g : ℤ) ∣ ((b' : ℕ) : ℤ) + ((c : ℕ) : ℤ) + C - σ := by
      convert hσc using 1; ring
    by_cases hi : 0 ≤ C + (jj g n c x : ℤ) + (jj g n b' y : ℤ)
    · have hi' : 0 ≤ C + (jj g n b' y : ℤ) + (jj g n c x : ℤ) := by omega
      rw [S1_cost hp hJ hσ c x b' y hσc hi, S1_cost hp hJ hσ b' y c x hσc' hi',
        ← Finset.sum_add_distrib]
      have heq : (C + (jj g n b' y : ℤ) + (jj g n c x : ℤ)).toNat =
          (C + (jj g n c x : ℤ) + (jj g n b' y : ℤ)).toNat := by
        congr 1; ring
      rw [heq]
      set iN := (C + (jj g n c x : ℤ) + (jj g n b' y : ℤ)).toNat with hiN
      have hiNz : (iN : ℤ) = C + (jj g n c x : ℤ) + (jj g n b' y : ℤ) := Int.toNat_of_nonneg hi
      have hpriv : ¬ g ∣ iN := by
        intro h
        apply hσ
        have h1 : (g : ℤ) ∣ (iN : ℤ) := Int.natCast_dvd_natCast.2 h
        rw [hiNz] at h1
        have h3 : (g : ℤ) ∣ (g : ℤ) * ((x.val : ℤ) + y.val) := dvd_mul_right _ _
        have h4 := dvd_sub (dvd_sub h1 hσc) h3
        convert h4 using 1
        unfold jj; push_cast; ring
      exact hrow (jj g n c x) (jj g n b' y) iN (jj_lt c x) (jj_lt b' y) hiNz hpriv (by omega)
    · rw [S1_neg hp hJ hσ c x b' y (by omega), S1_neg hp hJ hσ b' y c x (by omega), add_zero]
  · have hσc' : ¬ (g : ℤ) ∣ ((b' : ℕ) : ℤ) + ((c : ℕ) : ℤ) + C - σ := by
      intro h; apply hσc; convert h using 1; ring
    rw [S1_cong_fail hp hJ hσ c x b' y C hσc, S1_cong_fail hp hJ hσ b' y c x C hσc', add_zero]

theorem exists_red {g n f : ℕ} [NeZero n] (hgf : g ∣ f) (hfm : f ∣ g * n) (hmpos : 0 < g * n)
    (c : Fin g) (x : ZMod n) : ∃ x' : ZMod n, jj g n c x' = jj g n c x % f := by
  have hg0 : 0 < g := by have := c.2; omega
  have hf0 : 0 < f := Nat.pos_of_dvd_of_pos hfm hmpos
  have hfle : f ≤ g * n := Nat.le_of_dvd hmpos hfm
  have hjlt : jj g n c x % f < g * n := lt_of_lt_of_le (Nat.mod_lt _ hf0) hfle
  have hc : jj g n c x % f % g = (c : ℕ) := by
    rw [Nat.mod_mod_of_dvd _ hgf]
    unfold jj
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.2]
  have h1 : (jj g n c x % f) / g < n := by rwa [Nat.div_lt_iff_lt_mul hg0, mul_comm]
  refine ⟨(((jj g n c x % f) / g : ℕ) : ZMod n), ?_⟩
  show (c : ℕ) + g * ((((jj g n c x % f) / g : ℕ) : ZMod n)).val = jj g n c x % f
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt h1, ← hc]
  exact Nat.mod_add_div _ _

/-- **The fourth corner** (`lem:two-input`, second case): on a missing row both columns are at least
`m - C`, and the identity follows from the three corners with a reduced column. -/
theorem Bc_zero_missing (hp : 0 < p) {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    {g n T b f : ℕ} [NeZero n] (hJ : PrivJoint g (g * n) P (T : ℤ))
    (hJf : PrivJoint g f P ((T : ℤ) - 1)) (hgf : g ∣ f) (hfm : f ∣ g * n) (hTf : T < f)
    (hdvd : ∀ k, 0 < k → g ∣ k → PrivJoint g k P ((T : ℤ) - 1) → f ∣ k)
    {σ : ℤ} (hσ : ¬ (g : ℤ) ∣ σ) {C : ℤ} (hIH : CostIH P Q g (g * n) T b C) (hC : C ≤ T)
    (h2f : 2 * f ≤ g * n) (hb : 2 * (g * n) - 2 ≤ b)
    (hrow : ∀ j l i : ℕ, j < g * n → l < g * n → (i : ℤ) = C + j + l → ¬ g ∣ i → i ≤ b →
      ReducedRow P Q g b T C j l i)
    (c b' : Fin g) (x y : ZMod n) (hmiss : (b : ℤ) < C + (jj g n c x : ℤ) + (jj g n b' y : ℤ)) :
    S1 P Q g n T b σ c x b' y C + S1 P Q g n T b σ b' y c x C = 0 := by
  have hmpos : 0 < g * n := by
    have := Nat.pos_of_ne_zero (NeZero.ne n)
    have hg0 : 0 < g := by have := c.2; omega
    exact Nat.mul_pos hg0 this
  have hf0 : 0 < f := by omega
  obtain ⟨x', hx'⟩ := exists_red hgf hfm hmpos c x
  obtain ⟨y', hy'⟩ := exists_red hgf hfm hmpos b' y
  have hjm := jj_lt c x
  have hlm := jj_lt b' y
  have hj'f : jj g n c x' < f := by rw [hx']; exact Nat.mod_lt _ hf0
  have hl'f : jj g n b' y' < f := by rw [hy']; exact Nat.mod_lt _ hf0
  have hjc : ((g * n : ℕ) : ℤ) - C ≤ (jj g n c x : ℤ) := by omega
  have hlc : ((g * n : ℕ) : ℤ) - C ≤ (jj g n b' y : ℤ) := by omega
  have R1 := S1_replace_l hp hJ hJf hgf hfm hTf hdvd hσ hIH hC c x b' y y'
    (by rw [hy']; exact Nat.mod_modEq _ _) (Or.inr hjc)
  have R2 := S1_replace_l hp hJ hJf hgf hfm hTf hdvd hσ hIH hC c x' b' y y'
    (by rw [hy']; exact Nat.mod_modEq _ _) (Or.inl hj'f)
  have R3 := S1_replace_l hp hJ hJf hgf hfm hTf hdvd hσ hIH hC b' y c x x'
    (by rw [hx']; exact Nat.mod_modEq _ _) (Or.inr hlc)
  have R4 := S1_replace_l hp hJ hJf hgf hfm hTf hdvd hσ hIH hC b' y' c x x'
    (by rw [hx']; exact Nat.mod_modEq _ _) (Or.inl hl'f)
  have A1 := Bc_zero_avail hp hJ hσ hrow c b' x' y (by omega)
  have A2 := Bc_zero_avail hp hJ hσ hrow c b' x y' (by omega)
  have A3 := Bc_zero_avail hp hJ hσ hrow c b' x' y' (by omega)
  linear_combination R1 + R3 + A2 - R4 + A1 - R2 - A3

end SkewRestorationClock.Compensation
