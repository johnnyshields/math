/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/Evaluation.lean (neutral strip)
import SkewRestorationClock.Domino.FourierAdjoint
import SkewRestorationClock.Domino.Order
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Evaluation at `s ζ^i`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, «The upper diagonals»): "Put `t = s^p` and take a primitive `p`-th root of unity
`ζ`.  Over the Laurent series field with `ζ` adjoined evaluate at `s ζ^i`."

Over a field `K'` containing `K`, `subP` is the ring homomorphism `K⟦X⟧ → K'((s))`, `t ↦ s^p`
(`X` is the phase variable `t`), and `evalAt ζ i` is the ring homomorphism `K⟦X⟧ → K'((s))`,
`z ↦ s ζ^i`.  For `ζ^p = 1`, `evalAt_eq_sum`: an element of `𝒜 = K⟦X⟧` evaluates, at `s ζ^i`,
to `Σ_b (s ζ^i)^b · subP (phase b)`.  `transformE_phaseMat`: in the evaluation basis the matrix
of multiplication by `W` is diagonal with entries `W(s ζ^i)`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open PowerSeries

variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {p : ℕ}

/-- The substitution `t ↦ s^p`, as a ring homomorphism `K⟦t⟧ → K'((s))`. -/
noncomputable def subP (K' : Type*) [Field K'] [Algebra K K'] (p : ℕ) (hp : p ≠ 0) :
    K⟦X⟧ →+* LaurentSeries K' :=
  (HahnSeries.ofPowerSeries ℤ K').comp
    ((PowerSeries.expand p hp).toRingHom.comp (PowerSeries.map (algebraMap K K')))

/-- The evaluation `z ↦ s ζ^i`, as a ring homomorphism `K⟦z⟧ → K'((s))`. -/
noncomputable def evalAt (K' : Type*) [Field K'] [Algebra K K'] (ζ : K') (i : ℕ) :
    K⟦X⟧ →+* LaurentSeries K' :=
  (HahnSeries.ofPowerSeries ℤ K').comp
    ((PowerSeries.rescale (ζ ^ i)).comp (PowerSeries.map (algebraMap K K')))

theorem coeff_subP (hp : p ≠ 0) (f : K⟦X⟧) (e : ℤ) :
    (subP K' p hp f).coeff e =
      if e < 0 ∨ ¬ p ∣ e.natAbs then 0 else algebraMap K K' (coeff (e.natAbs / p) f) := by
  have h : subP K' p hp f =
      ((PowerSeries.expand p hp (PowerSeries.map (algebraMap K K') f) : K'⟦X⟧) :
        LaurentSeries K') := rfl
  rw [h, PowerSeries.coeff_coe, PowerSeries.coeff_expand]
  by_cases h1 : e < 0
  · simp [h1]
  · by_cases h2 : p ∣ e.natAbs <;> simp [h1, h2]

theorem coeff_evalAt (ζ : K') (i : ℕ) (f : K⟦X⟧) (e : ℤ) :
    (evalAt K' ζ i f).coeff e =
      if e < 0 then 0 else ζ ^ (i * e.natAbs) * algebraMap K K' (coeff e.natAbs f) := by
  have h : evalAt K' ζ i f =
      ((PowerSeries.rescale (ζ ^ i) (PowerSeries.map (algebraMap K K') f) : K'⟦X⟧) :
        LaurentSeries K') := rfl
  rw [h, PowerSeries.coeff_coe]
  by_cases h1 : e < 0
  · simp [h1]
  · simp [h1, pow_mul]

/-- The Laurent series `s`. -/
noncomputable abbrev sL (K' : Type*) [Field K'] : LaurentSeries K' := HahnSeries.single 1 1

theorem evalAt_X (ζ : K') (i : ℕ) : evalAt K' ζ i (X : K⟦X⟧) = HahnSeries.C (ζ ^ i) * sL K' := by
  have h : evalAt K' ζ i (X : K⟦X⟧) =
      ((PowerSeries.rescale (ζ ^ i) (X : K'⟦X⟧) : K'⟦X⟧) : LaurentSeries K') := by
    simp [evalAt]
  rw [h, PowerSeries.rescale_X]
  simp only [map_mul, HahnSeries.ofPowerSeries_X, HahnSeries.ofPowerSeries_C]

theorem subP_X (hp : p ≠ 0) : subP K' p hp (X : K⟦X⟧) = (sL K') ^ p := by
  have h : subP K' p hp (X : K⟦X⟧) =
      ((PowerSeries.expand p hp (X : K'⟦X⟧) : K'⟦X⟧) : LaurentSeries K') := by
    simp [subP]
  rw [h, PowerSeries.expand_X, map_pow, HahnSeries.ofPowerSeries_X]

theorem subP_ne_zero_X (hp : p ≠ 0) : subP K' p hp (X : K⟦X⟧) ≠ 0 := by
  rw [subP_X]
  exact pow_ne_zero _ (by simp [HahnSeries.single_eq_zero_iff])

theorem sL_ne_zero : (sL K') ≠ 0 := by simp [HahnSeries.single_eq_zero_iff]

/-- **A series of `𝒜` evaluates through its phases.**  For `ζ^p = 1`,
`u(s ζ^i) = Σ_{b<p} (s ζ^i)^b · (phase b of u)(s^p)`. -/
theorem evalAt_eq_sum (hp : 0 < p) {ζ : K'} (hζ : ζ ^ p = 1) (i : ℕ) (u : K⟦X⟧) :
    evalAt K' ζ i u =
      ∑ b : Fin p, HahnSeries.single (b : ℤ) (ζ ^ (i * (b : ℕ))) *
        subP K' p hp.ne' (phase p u b) := by
  ext e
  rw [HahnSeries.coeff_sum, coeff_evalAt]
  simp_rw [HahnSeries.coeff_single_mul, coeff_subP]
  by_cases he : e < 0
  · simp only [he, ite_true]
    refine (Finset.sum_eq_zero fun b _ => ?_).symm
    have : e - (b : ℤ) < 0 := by omega
    simp [this]
  · simp only [he, ite_false]
    set n := e.natAbs with hn
    have he' : e = (n : ℤ) := by omega
    rw [Finset.sum_eq_single (⟨n % p, Nat.mod_lt _ hp⟩ : Fin p)]
    · have h1 : ¬ (e - ((n % p : ℕ) : ℤ) < 0) := by
        have := Nat.mod_le n p; omega
      have h2 : (e - ((n % p : ℕ) : ℤ)).natAbs = p * (n / p) := by
        have := Nat.mod_add_div n p; omega
      have h3 : p ∣ (e - ((n % p : ℕ) : ℤ)).natAbs := by rw [h2]; exact dvd_mul_right _ _
      have h4 : (e - ((n % p : ℕ) : ℤ)).natAbs / p = n / p := by
        rw [h2]; exact Nat.mul_div_cancel_left _ hp
      simp only [h1, h3, or_self, ite_false, not_true_eq_false, h4, coeff_phase]
      have h5 : n / p * p + n % p = n := by
        have := Nat.div_add_mod n p; rw [mul_comm] at this; exact this
      simp only [h5]
      have hz : ζ ^ (i * n) = ζ ^ (i * (n % p)) := by
        have hn' := Nat.mod_add_div n p
        have : i * n = i * (n % p) + p * (i * (n / p)) := by
          conv_lhs => rw [← hn']
          ring
        rw [this, pow_add, pow_mul ζ p, hζ, one_pow, mul_one]
      rw [hz]
    · intro b _ hb
      have hb' : (b : ℕ) ≠ n % p := fun h => hb (Fin.ext h)
      by_cases h1 : e - (b : ℤ) < 0
      · simp [h1]
      · by_cases h3 : p ∣ (e - (b : ℤ)).natAbs
        · exfalso
          apply hb'
          have h6 : (e - (b : ℤ)).natAbs = n - b := by omega
          rw [h6] at h3
          have hbl : (b : ℕ) ≤ n := by omega
          have := (Nat.modEq_iff_dvd' hbl).mpr h3
          have hb2 : (b : ℕ) % p = b := Nat.mod_eq_of_lt b.2
          rw [← hb2]; exact this
        · simp [h3]
    · simp

theorem single_eq_sL_pow (c : K') (b : ℕ) :
    (HahnSeries.single (b : ℤ) c : LaurentSeries K') = HahnSeries.C c * (sL K') ^ b := by
  rw [show (sL K') ^ b = HahnSeries.single (b : ℤ) 1 by
    rw [HahnSeries.single_pow]; simp]
  rw [HahnSeries.C_apply, HahnSeries.single_mul_single]
  simp

theorem isPrimitiveRoot_C {ζ : K'} (hζ : IsPrimitiveRoot ζ p) :
    IsPrimitiveRoot (HahnSeries.C ζ : LaurentSeries K') p :=
  hζ.map_of_injective (HahnSeries.C (Γ := ℤ) (R := K')).injective

/-- **Multiplication by `W` is diagonal in the evaluation basis.**  The transformed matrix of the
phase matrix of `W` is `diag (W(s ζ^i))`. -/
theorem transformE_phaseMat (hp : 0 < p) {ζ : K'} (hζ : IsPrimitiveRoot ζ p)
    (hpK : (p : K') ≠ 0) (W : K⟦X⟧) :
    transformE (HahnSeries.C ζ) (sL K') ((phaseMat p W).map (subP K' p hp.ne')) =
      Matrix.diagonal (fun i : Fin p => evalAt K' ζ i W) := by
  have hF := fourier_mul_fourierInv (isPrimitiveRoot_C hζ) hp
    (by simpa using (map_ne_zero (HahnSeries.C (Γ := ℤ) (R := K')) |>.mpr hpK) : _)
    (sL_ne_zero (K' := K'))
  have key : fourier p (HahnSeries.C ζ) (sL K') * (phaseMat p W).map (subP K' p hp.ne') =
      Matrix.diagonal (fun i : Fin p => evalAt K' ζ i W) * fourier p (HahnSeries.C ζ) (sL K') := by
    refine Matrix.ext fun i r => ?_
    rw [Matrix.diagonal_mul]
    have h1 : evalAt K' ζ i (W * X ^ (r : ℕ)) =
        ∑ c : Fin p, HahnSeries.single (c : ℤ) (ζ ^ (i * (c : ℕ))) *
          subP K' p hp.ne' (∑ c' : Fin p, phaseMat p W c c' * phase p (X ^ (r : ℕ) : K⟦X⟧) c') :=
      by
      rw [evalAt_eq_sum hp hζ.pow_eq_one]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [phase_mul]
    have h2 : evalAt K' ζ i (W * X ^ (r : ℕ)) =
        evalAt K' ζ i W * (HahnSeries.C ζ ^ (i * (r : ℕ)) * (sL K') ^ (r : ℕ)) := by
      rw [map_mul, map_pow, evalAt_X, mul_pow, ← map_pow, ← pow_mul, map_pow]
    have h3 : ∀ c : Fin p, ∑ c' : Fin p, phaseMat p W c c' * phase p (X ^ (r : ℕ) : K⟦X⟧) c' =
        phaseMat p W c r := by
      intro c; simp [phase_X_pow]
    simp_rw [h3] at h1
    rw [h2] at h1
    rw [Matrix.mul_apply]
    simp only [fourier, Matrix.of_apply, Matrix.map_apply]
    rw [mul_comm ((sL K') ^ (r : ℕ)) (HahnSeries.C ζ ^ ((i : ℕ) * (r : ℕ))), h1]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [single_eq_sL_pow, map_pow]
    ring
  unfold transformE
  rw [key, Matrix.mul_assoc, hF, Matrix.mul_one]

end SkewRestorationClock.Domino
