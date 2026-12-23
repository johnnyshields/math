/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2CostFinal

/-!
# Case 2 of `eq:private-square`: replacing a column by its reduction modulo `f`

`lem:two-input`, second case: `T > 0`, `f = e(T - 1) < m`, `T < f`.  The levels `v ≤ T - 1` have the
joint period `f`.  At the level `v = T` a nonzero `Λ(k, j)` of cost `C` has `k = j + C - T ≤ j`; unless
`f ∣ k` a level `v' ≤ T - 1` is moved by `k` at smaller cost, so `f ∣ k`, `f ≤ k ≤ m - f` and
`f ≤ j < m - C`.

* `lam_levelT_zero`: that bound.
* `S1_replace_l`: for a column `j < f` or `j ≥ m - C`, the first order does not change when the input
  column `l` is replaced by `l' ≡ l (mod f)`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewRestorationClock.Domino SkewRestorationClock.Operators PowerSeries SkewGluing

open Classical

variable {p : ℕ}

theorem sLevel_add_mul' {g m : ℕ} {P : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {n : ℤ}
    (hgm : g ∣ m) (hJ : PrivJoint g m P n) {v : ℤ} (hv : v ≤ n) {i : ℕ}
    (hpriv : ¬ (g : ℤ) ∣ (i : ℤ) + v) (q : ℕ) : sLevel P v (i + m * q) = sLevel P v i := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hpq : ¬ (g : ℤ) ∣ ((i + m * q : ℕ) : ℤ) + v := by
      intro h
      apply hpriv
      have h1 : (g : ℤ) ∣ (m : ℤ) * q := (Int.natCast_dvd_natCast.2 hgm).mul_right _
      have h2 := dvd_sub h h1
      convert h2 using 1
      push_cast; ring
    rw [show i + m * (q + 1) = (i + m * q) + m by ring, hJ v (i + m * q) hv hpq, ih]

theorem sLevel_mod_eq' {g m : ℕ} {P : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {n : ℤ}
    (hgm : g ∣ m) (hJ : PrivJoint g m P n) {v : ℤ} (hv : v ≤ n) {i i' : ℕ}
    (hii : i ≡ i' [MOD m]) (hpriv : ¬ (g : ℤ) ∣ (i : ℤ) + v) :
    sLevel P v i = sLevel P v i' := by
  have hpriv' : ¬ (g : ℤ) ∣ (i' : ℤ) + v := by
    intro h
    apply hpriv
    have h1 : (g : ℤ) ∣ (i' : ℤ) - i :=
      (Int.natCast_dvd_natCast.2 hgm).trans ((Nat.modEq_iff_dvd.1 hii))
    have := dvd_sub h h1
    convert this using 1; ring
  rcases le_total i i' with hle | hle
  · obtain ⟨q, hq⟩ : m ∣ i' - i := (Nat.modEq_iff_dvd' hle).1 hii
    have : i' = i + m * q := by omega
    rw [this, sLevel_add_mul' hgm hJ hv hpriv]
  · obtain ⟨q, hq⟩ : m ∣ i - i' := (Nat.modEq_iff_dvd' hle).1 hii.symm
    have : i = i' + m * q := by omega
    rw [this, sLevel_add_mul' hgm hJ hv hpriv']

theorem lam_levelT_zero {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {g n T b f : ℕ} [NeZero n]
    {C : ℤ} (hfm : f ∣ g * n) (hTf : T < f)
    (hdvd : ∀ k, 0 < k → g ∣ k → PrivJoint g k P ((T : ℤ) - 1) → f ∣ k)
    (hIH : CostIH P Q g (g * n) T b C) (hC : C ≤ T) {k j : ℕ} (hgk : g ∣ k) (hk0 : 0 < k)
    (hkb : k ≤ b) (hjm : j < g * n) (hcost : (k : ℤ) - j + T = C)
    (hΛ : lamEnt P Q k j ≠ 0) : f ≤ j ∧ (j : ℤ) < ((g * n : ℕ) : ℤ) - C := by
  have hkj : k ≤ j := by omega
  have hfk : f ∣ k := by
    by_contra hfk
    have hnot : ¬ PrivJoint g k P ((T : ℤ) - 1) := fun h => hfk (hdvd k hk0 hgk h)
    unfold PrivJoint at hnot
    push_neg at hnot
    obtain ⟨v, i, hv, hpriv, hneq⟩ := hnot
    exact hneq (hIH k j v hgk hkb hjm hΛ (by omega) (by omega) i hpriv)
  obtain ⟨s, hs⟩ := hfk
  obtain ⟨t, ht⟩ := hfm
  have hf0 : 0 < f := by omega
  have hs0 : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · rw [h] at hs; omega
    · exact h
  have hst : s < t := by
    by_contra hcon
    push_neg at hcon
    have : f * t ≤ f * s := Nat.mul_le_mul_left f hcon
    omega
  have h1 : f * s + f ≤ f * t := by nlinarith
  have h2 : f ≤ f * s := by nlinarith
  refine ⟨by omega, ?_⟩
  have : ((g * n : ℕ) : ℤ) = ((f * t : ℕ) : ℤ) := by rw [ht]
  push_cast at this
  have h3 : (f : ℤ) * s + f ≤ f * t := by exact_mod_cast h1
  have h4 : (k : ℤ) = f * s := by exact_mod_cast hs
  push_cast
  omega

/-- **Replacing the input column by its reduction modulo `f`** leaves the first order unchanged
when the output column `j` is below `f` or at least `m - C`. -/
theorem S1_replace_l (hp : 0 < p) {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    {g n T b f : ℕ} [NeZero n] (hJ : PrivJoint g (g * n) P (T : ℤ))
    (hJf : PrivJoint g f P ((T : ℤ) - 1)) (hgf : g ∣ f) (hfm : f ∣ g * n) (hTf : T < f)
    (hdvd : ∀ k, 0 < k → g ∣ k → PrivJoint g k P ((T : ℤ) - 1) → f ∣ k)
    {σ : ℤ} (hσ : ¬ (g : ℤ) ∣ σ) {C : ℤ} (hIH : CostIH P Q g (g * n) T b C) (hC : C ≤ T)
    (c : Fin g) (x : ZMod n) (b' : Fin g) (y y' : ZMod n)
    (hy : jj g n b' y' ≡ jj g n b' y [MOD f])
    (hj : jj g n c x < f ∨ ((g * n : ℕ) : ℤ) - C ≤ (jj g n c x : ℤ)) :
    S1 P Q g n T b σ c x b' y C = S1 P Q g n T b σ c x b' y' C := by
  unfold S1
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hR : R0 P Q g n b c a x = 0
  · rw [hR, zero_mul, zero_mul]
  obtain ⟨hga, ha0, hab, hRe⟩ := R0_ne hR
  set k := ((jj g n c x : ℤ) + a).toNat with hk
  have hkz : (k : ℤ) = (jj g n c x : ℤ) + a := Int.toNat_of_nonneg ha0
  have hgk : g ∣ k := by
    have := dvd_k (n := n) c x hga
    rw [← hkz] at this
    exact_mod_cast this
  have ha : a = (k : ℤ) - jj g n c x := by omega
  have hbr1 := Vdiff hp hJ hσ c b' x y hgk (C - a)
  have hbr2 := Vdiff hp hJ hσ c b' x y' hgk (C - a)
  rw [← ha] at hbr1 hbr2
  rw [hbr1, hbr2]
  by_cases hcv : (g : ℤ) ∣ ((b' : ℕ) : ℤ) + ((C - a) - σ) ∧ C - a ≤ T
  · rw [if_pos hcv, if_pos hcv]
    have hpriv : ∀ z : ℕ, ¬ (g : ℤ) ∣ (((b' : ℕ) + g * z : ℕ) : ℤ) + (C - a) :=
      priv_of_cong hσ b' (C - a) hcv.1
    by_cases hv : C - a ≤ (T : ℤ) - 1
    · have hp1 : ¬ (g : ℤ) ∣ ((jj g n b' y : ℕ) : ℤ) + (C - a) := by
        unfold jj; exact hpriv _
      have e1 : sLevel P (C - a) (jj g n b' y) = sLevel P (C - a) (jj g n b' y') :=
        sLevel_mod_eq' hgf hJf hv hy.symm hp1
      have e2 : sLevel P (C - a) (jj g n b' y + k) = sLevel P (C - a) (jj g n b' y' + k) := by
        refine sLevel_mod_eq' hgf hJf hv (hy.symm.add_right k) ?_
        intro h
        apply hp1
        have hk' : (g : ℤ) ∣ (k : ℤ) := Int.natCast_dvd_natCast.2 hgk
        have := dvd_sub h hk'
        convert this using 1; push_cast; ring
      rw [e1, e2]
    · have hvT : C - a = T := by omega
      by_cases hk0 : k = 0
      · rw [hk0]
        simp
      · exfalso
        have hk0' : 0 < k := Nat.pos_of_ne_zero hk0
        have hΛ : lamEnt P Q k (jj g n c x) ≠ 0 := by rw [hRe] at hR; exact hR
        obtain ⟨h1, h2⟩ := lam_levelT_zero hfm hTf hdvd hIH hC hgk hk0' (by omega) (jj_lt c x)
          (by omega) hΛ
        rcases hj with h | h <;> omega
  · rw [if_neg hcv, if_neg hcv]

end SkewRestorationClock.Compensation
