/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2CostData.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2CostBridge
import SkewRestorationClock.Compensation.Comp2TensorFourier

/-!
# The real-space data of the Fourier tensor

For `lem:two-input` with `m = g n`: the columns `j = c + g x` (`c < g`, `x ∈ Z/n`), the coefficients
`R_a^c(x) = Λ(j + a, j)` and the private lists `V_e^b(y) = P_e(b + g y)` at the level `e` with
`b + e ≡ σ (mod g)`.  `Rm` is `R` with the entry at `x = -(c + a)/g` changed so that its mean over
`x` is zero.

* `shift_modEq`: the shifted input `b + g (y + x + (c + a)/g)` is congruent modulo `m` to
  `b + g y + (j + a)`.
* `Vdiff`: the bracket `V_e^b(y) - V_e^b(y + x + s)` is the difference of the level at the inputs
  `l` and `l + k`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewRestorationClock.Domino SkewRestorationClock.Operators PowerSeries SkewGluing

open Classical

variable {p : ℕ}

/-- The column `j = c + g x` of the class `c` and the physical representative of `x`. -/
def jj (g n : ℕ) [NeZero n] (c : Fin g) (x : ZMod n) : ℕ := (c : ℕ) + g * x.val

/-- The shift `(c + a)/g` in `Z/n`. -/
def sh (g n : ℕ) (c : Fin g) (a : ℤ) : ZMod n := ((((c : ℕ) : ℤ) + a) / (g : ℤ) : ℤ)

/-- `R_a^c(x) = Λ(j + a, j)` on the retained range. -/
noncomputable def R0 (P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (g n b : ℕ) [NeZero n]
    (c : Fin g) (a : ℤ) (x : ZMod n) : LambdaField :=
  if (g : ℤ) ∣ ((c : ℕ) : ℤ) + a ∧ 0 ≤ (jj g n c x : ℤ) + a ∧ (jj g n c x : ℤ) + a ≤ b then
    lamEnt P Q ((jj g n c x : ℤ) + a).toNat (jj g n c x) else 0

/-- `R_a^c` with the mean-zero change at `x = -s`. -/
noncomputable def Rm (P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (g n b : ℕ) [NeZero n]
    (c : Fin g) (a : ℤ) (x : ZMod n) : LambdaField :=
  R0 P Q g n b c a x - if x = -(sh g n c a) then ∑ x', R0 P Q g n b c a x' else 0

/-- `V_e^b(y)`: the level `e` of `P` at the input `b + g y`, for `b + e ≡ σ (mod g)` and
`2 - m ≤ e ≤ T`. -/
noncomputable def Vv (P : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (g n T : ℕ) [NeZero n] (σ : ℤ)
    (b : Fin g) (e : ℤ) (y : ZMod n) : LambdaField :=
  if 2 - ((g * n : ℕ) : ℤ) ≤ e ∧ e ≤ T ∧ (g : ℤ) ∣ ((b : ℕ) : ℤ) + (e - σ) then
    sLevel P e ((b : ℕ) + g * y.val) else 0

theorem shift_modEq {g n : ℕ} [NeZero n] (c b : Fin g) (x y : ZMod n) {a : ℤ}
    (hga : (g : ℤ) ∣ ((c : ℕ) : ℤ) + a) (ha : 0 ≤ (jj g n c x : ℤ) + a) :
    (b : ℕ) + g * (y + x + sh g n c a).val ≡
      (b : ℕ) + g * y.val + ((jj g n c x : ℤ) + a).toNat [MOD g * n] := by
  obtain ⟨κ, hκ⟩ := hga
  have hg0 : 0 < g := by have := c.2; omega
  have hg : (g : ℤ) ≠ 0 := by exact_mod_cast hg0.ne'
  have hsh : sh g n c a = ((κ : ℤ) : ZMod n) := by
    unfold sh; rw [hκ, Int.mul_ediv_cancel_left _ hg]
  set z := y + x + sh g n c a with hz
  have h1 : ((z.val : ℤ) : ZMod n) = (((y.val : ℤ) + x.val + κ : ℤ) : ZMod n) := by
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_add]
    rw [hz, hsh]
  have h2 : (z.val : ℤ) ≡ (y.val : ℤ) + x.val + κ [ZMOD n] :=
    (ZMod.intCast_eq_intCast_iff _ _ n).1 h1
  have h3 := Int.ModEq.mul_left' (c := (g : ℤ)) h2
  rw [Int.modEq_iff_dvd] at h3
  rw [Nat.modEq_iff_dvd]
  have h4 : (((jj g n c x : ℤ) + a).toNat : ℤ) = (jj g n c x : ℤ) + a := Int.toNat_of_nonneg ha
  push_cast
  rw [h4]
  unfold jj
  push_cast
  convert h3 using 1
  nlinarith [hκ]

theorem priv_of_cong {g : ℕ} {σ : ℤ} (hσ : ¬ (g : ℤ) ∣ σ) (b : Fin g) (v : ℤ)
    (hcong : (g : ℤ) ∣ ((b : ℕ) : ℤ) + (v - σ)) (z : ℕ) :
    ¬ (g : ℤ) ∣ (((b : ℕ) + g * z : ℕ) : ℤ) + v := by
  intro h
  apply hσ
  have := dvd_sub h hcong
  have h2 : (g : ℤ) ∣ (g : ℤ) * z := dvd_mul_right _ _
  have := dvd_sub this h2
  convert this using 1
  push_cast; ring

theorem Vdiff {g n T : ℕ} [NeZero n] (hp : 0 < p) {P : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    (hJ : PrivJoint g (g * n) P (T : ℤ)) {σ : ℤ} (hσ : ¬ (g : ℤ) ∣ σ) (c b : Fin g) (x y : ZMod n)
    {k : ℕ} (hk : g ∣ k) (v : ℤ) :
    Vv P g n T σ b v y - Vv P g n T σ b v (y + x + sh g n c ((k : ℤ) - jj g n c x)) =
      if (g : ℤ) ∣ ((b : ℕ) : ℤ) + (v - σ) ∧ v ≤ T then
        sLevel P v (jj g n b y) - sLevel P v (jj g n b y + k) else 0 := by
  have hgm : g ∣ g * n := dvd_mul_right _ _
  have hg0 : 0 < g := by have := c.2; omega
  have hmpos : 0 < g * n := Nat.mul_pos hg0 (Nat.pos_of_ne_zero (NeZero.ne n))
  by_cases hcong : (g : ℤ) ∣ ((b : ℕ) : ℤ) + (v - σ)
  · by_cases hvT : v ≤ T
    · rw [if_pos ⟨hcong, hvT⟩]
      have hp1 : ∀ z : ℕ, ¬ (g : ℤ) ∣ (((b : ℕ) + g * z : ℕ) : ℤ) + v := priv_of_cong hσ b v hcong
      have hp2 : ¬ (g : ℤ) ∣ ((jj g n b y + k : ℕ) : ℤ) + v := by
        intro h
        apply hp1 y.val
        have hk' : (g : ℤ) ∣ (k : ℤ) := Int.natCast_dvd_natCast.2 hk
        have := dvd_sub h hk'
        convert this using 1
        unfold jj; push_cast; ring
      by_cases hlow : 2 - ((g * n : ℕ) : ℤ) ≤ v
      · unfold Vv
        rw [if_pos ⟨hlow, hvT, hcong⟩, if_pos ⟨hlow, hvT, hcong⟩]
        congr 1
        have hk0 : (g : ℤ) ∣ ((c : ℕ) : ℤ) + ((k : ℤ) - jj g n c x) := by
          unfold jj
          have hk' : (g : ℤ) ∣ (k : ℤ) := Int.natCast_dvd_natCast.2 hk
          have h2 : (g : ℤ) ∣ (g : ℤ) * (x.val : ℤ) := dvd_mul_right _ _
          have := dvd_sub hk' h2
          convert this using 1; push_cast; ring
        have hme := shift_modEq c b x y hk0 (by unfold jj; omega)
        have h5 : (((jj g n c x : ℤ) + ((k : ℤ) - jj g n c x)).toNat) = k := by omega
        rw [h5] at hme
        exact sLevel_mod_eq hgm hJ hvT hme (hp1 _)
      · have hv1 : v ≤ 1 - ((g * n : ℕ) : ℤ) := by omega
        have e1 := priv_reach_zero hgm hmpos hJ hv1 hvT (jj g n b y) (by unfold jj; exact hp1 _)
        have e2 := priv_reach_zero hgm hmpos hJ hv1 hvT (jj g n b y + k) hp2
        rw [e1, e2]
        unfold Vv
        rw [if_neg (fun h => hlow h.1), if_neg (fun h => hlow h.1)]
    · rw [if_neg (fun h => hvT h.2)]
      unfold Vv
      rw [if_neg (fun h => hvT h.2.1), if_neg (fun h => hvT h.2.1)]
      simp
  · rw [if_neg (fun h => hcong h.1)]
    unfold Vv
    rw [if_neg (fun h => hcong h.2.2), if_neg (fun h => hcong h.2.2)]
    simp

end SkewRestorationClock.Compensation
