/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2CostBridge.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.PrivateCost

/-!
# Signed levels and the entries of the bracket

The entry form of the bracket,
`brk P i k l = P(i - k, l) - P(i, l + k)`, is the difference of two values of the signed level
`P_v` with `v = i - k - l`, at the inputs `l` and `l + k`.  A level with a joint period `m` (a
multiple of `g`) is `m`-periodic in the input at every input whose output is off the `g`-grid.

* `brk_eq_sLevel`;
* `sLevel_mod_eq`: congruent inputs modulo `m` have the same value of a level `v ≤ T` at a private
  output.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewRestorationClock.Domino SkewRestorationClock.Operators PowerSeries SkewGluing

variable {p : ℕ}

theorem brk_eq_sLevel (hp : 0 < p) (P : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (i k l : ℕ) :
    brk P i k l = sLevel P ((i : ℤ) - k - l) l - sLevel P ((i : ℤ) - k - l) (l + k) := by
  unfold brk
  rw [coeff_cycApply_monomial hp P (k + l) i, add_comm k l]
  congr 1
  · by_cases hk : k ≤ i
    · rw [if_pos hk, coeff_cycApply_monomial hp P l (i - k)]
      congr 1
      push_cast [hk]; ring
    · rw [if_neg hk]
      unfold sLevel
      rw [if_neg]
      have := Nat.mod_le l p
      omega
  · push_cast; ring_nf

theorem sLevel_add_mul {g m T : ℕ} {P : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} (hgm : g ∣ m)
    (hJ : PrivJoint g m P (T : ℤ)) {v : ℤ} (hv : v ≤ T) {i : ℕ} (hpriv : ¬ (g : ℤ) ∣ (i : ℤ) + v)
    (q : ℕ) : sLevel P v (i + m * q) = sLevel P v i := by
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

/-- Inputs congruent modulo `m` have the same value of a level of joint period `m`. -/
theorem sLevel_mod_eq {g m T : ℕ} {P : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} (hgm : g ∣ m)
    (hJ : PrivJoint g m P (T : ℤ)) {v : ℤ} (hv : v ≤ T) {i i' : ℕ} (hii : i ≡ i' [MOD m])
    (hpriv : ¬ (g : ℤ) ∣ (i : ℤ) + v) : sLevel P v i = sLevel P v i' := by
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
    rw [this, sLevel_add_mul hgm hJ hv hpriv]
  · obtain ⟨q, hq⟩ : m ∣ i - i' := (Nat.modEq_iff_dvd' hle).1 hii.symm
    have : i = i' + m * q := by omega
    rw [this, sLevel_add_mul hgm hJ hv hpriv']

end SkewRestorationClock.Compensation
