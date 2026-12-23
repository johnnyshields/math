/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2TensorFourier.lean (dependency closure of the cell admission)
import SkewRestorationClock.Compensation.Comp2TensorOrder
import SkewRestorationClock.Compensation.Comp2CycInv
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Data.ZMod.Basic

/-!
# The Fourier transform on `Z/n` behind `eq:private-tensor`

Finite Fourier analysis for the Laurent series of `lem:two-input`: a primitive `n`-th root `ζ`,
the character `pw k = ζ^{k.val}` of `ZMod n`, orthogonality, and the polynomials in `z` with
finitely many exponents (`lau`).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open HahnSeries Finset

section Lau

variable {F : Type*} [Field F]

/-- The Laurent polynomial with coefficients `f a` on the exponents in `S`. -/
noncomputable def lau (S : Finset ℤ) (f : ℤ → F) : HahnSeries ℤ F :=
  ∑ a ∈ S, HahnSeries.single a (f a)

theorem coeff_lau (S : Finset ℤ) (f : ℤ → F) (e : ℤ) :
    (lau S f).coeff e = if e ∈ S then f e else 0 := by
  classical
  unfold lau
  rw [HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_single, eq_comm (a := e)]
  simp [Finset.sum_ite_eq']

theorem coeff_lau_mul (S T : Finset ℤ) (f h : ℤ → F) (E : ℤ) :
    (lau S f * lau T h).coeff E = ∑ a ∈ S, f a * (if E - a ∈ T then h (E - a) else 0) := by
  classical
  unfold lau
  rw [Finset.sum_mul_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [HahnSeries.coeff_sum]
  simp only [HahnSeries.single_mul_single, HahnSeries.coeff_single, mul_one]
  simp only [show ∀ e : ℤ, (E = a + e) ↔ (e = E - a) from fun e => by omega]
  simp [Finset.sum_ite_eq']

end Lau

section Char

variable {F : Type*} [Field F] {n : ℕ} [NeZero n] {ζ : F}

/-- The character `k ↦ ζ^{k.val}` of `ZMod n`. -/
def pw (ζ : F) (k : ZMod n) : F := ζ ^ k.val

theorem pw_zero (ζ : F) : pw ζ (0 : ZMod n) = 1 := by simp [pw]

theorem pw_add (hζ : IsPrimitiveRoot ζ n) (k l : ZMod n) : pw ζ (k + l) = pw ζ k * pw ζ l := by
  unfold pw
  rw [ZMod.val_add, ← pow_eq_pow_mod _ hζ.pow_eq_one, pow_add]

theorem pw_neg_mul (hζ : IsPrimitiveRoot ζ n) (k : ZMod n) : pw ζ (-k) * pw ζ k = 1 := by
  rw [← pw_add hζ, neg_add_cancel, pw_zero]

theorem pw_ne_zero (hζ : IsPrimitiveRoot ζ n) (k : ZMod n) : pw ζ k ≠ 0 :=
  pow_ne_zero _ (hζ.ne_zero (NeZero.ne n))

end Char

section Fourier

variable {F : Type*} [Field F] {n : ℕ} [NeZero n] {ζ : F}

theorem sum_pw_mul (hζ : IsPrimitiveRoot ζ n) (μ : ZMod n) :
    ∑ x : ZMod n, pw ζ (μ * x) = if μ = 0 then (n : F) else 0 := by
  by_cases hμ : μ = 0
  · subst hμ
    simp [pw_zero, ZMod.card]
  · rw [if_neg hμ]
    set S := ∑ x : ZMod n, pw ζ (μ * x) with hS
    have hw : pw ζ μ ≠ 1 := by
      intro h
      unfold pw at h
      rw [hζ.pow_eq_one_iff_dvd] at h
      have h1 := ZMod.val_lt μ
      have h2 : μ.val = 0 := Nat.eq_zero_of_dvd_of_lt h h1
      exact hμ ((ZMod.val_eq_zero μ).1 h2)
    have hshift : S = pw ζ μ * S := by
      calc S = ∑ x : ZMod n, pw ζ (μ * (x + 1)) :=
            (Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) (fun x => pw ζ (μ * x))).symm
        _ = ∑ x : ZMod n, pw ζ μ * pw ζ (μ * x) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [mul_add, mul_one, add_comm, pw_add hζ]
        _ = pw ζ μ * S := by rw [hS, Finset.mul_sum]
    have : (1 - pw ζ μ) * S = 0 := by linear_combination hshift
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hw.symm)

/-- Fourier inversion on `Z/n`. -/
theorem fourier_inv (hζ : IsPrimitiveRoot ζ n) (f : ZMod n → F) (y : ZMod n) :
    (n : F) * f y = ∑ ν : ZMod n, (∑ y' : ZMod n, f y' * pw ζ (-(ν * y'))) * pw ζ (ν * y) := by
  have h1 : ∀ ν : ZMod n, (∑ y' : ZMod n, f y' * pw ζ (-(ν * y'))) * pw ζ (ν * y) =
      ∑ y' : ZMod n, f y' * pw ζ (ν * (y - y')) := by
    intro ν
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [mul_assoc, ← pw_add hζ]
    congr 2; ring
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ y' : ZMod n, ∑ ν : ZMod n, f y' * pw ζ (ν * (y - y')) =
      if y - y' = 0 then (n : F) * f y' else 0 := by
    intro y'
    rw [← Finset.mul_sum]
    have := sum_pw_mul hζ (y - y')
    simp only [mul_comm _ (y - y')] at *
    rw [this]
    split_ifs <;> simp [mul_comm]
  simp only [h2]
  rw [Finset.sum_eq_single y]
  · simp
  · intro y' _ hne
    rw [if_neg (fun h => hne (by rw [sub_eq_zero] at h; exact h.symm))]
  · intro h; exact absurd (Finset.mem_univ y) h

/-- The shifted term of the real-space identity under the transform. -/
theorem shift_sum (hζ : IsPrimitiveRoot ζ n) (r v : ZMod n → F) (s μ ν : ZMod n) :
    ∑ x : ZMod n, ∑ y : ZMod n, pw ζ (-(μ * x)) * pw ζ (-(ν * y)) * (r x * v (y + x + s)) =
      pw ζ (ν * s) * ((∑ x : ZMod n, r x * pw ζ (-((μ - ν) * x))) *
        (∑ y : ZMod n, v y * pw ζ (-(ν * y)))) := by
  have h1 : ∀ x : ZMod n, ∑ y : ZMod n, pw ζ (-(μ * x)) * pw ζ (-(ν * y)) * (r x * v (y + x + s)) =
      pw ζ (-(μ * x)) * pw ζ (ν * x) * pw ζ (ν * s) * r x *
        ∑ y : ZMod n, v y * pw ζ (-(ν * y)) := by
    intro x
    conv_lhs => rw [← Equiv.sum_comp (Equiv.subRight (x + s))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Equiv.subRight_apply]
    have e1 : y - (x + s) + x + s = y := by ring
    have e : pw ζ (-(ν * (y - (x + s)))) = pw ζ (-(ν * y)) * pw ζ (ν * x) * pw ζ (ν * s) := by
      rw [← pw_add hζ, ← pw_add hζ]; congr 1; ring
    rw [e1, e]; ring
  simp only [h1]
  have h2 : ∀ x : ZMod n, pw ζ (-(μ * x)) * pw ζ (ν * x) * pw ζ (ν * s) * r x =
      pw ζ (ν * s) * (r x * pw ζ (-((μ - ν) * x))) := by
    intro x
    have : pw ζ (-((μ - ν) * x)) = pw ζ (-(μ * x)) * pw ζ (ν * x) := by
      rw [← pw_add hζ]; congr 1; ring
    rw [this]; ring
  simp only [h2]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

end Fourier

section Real

variable {F : Type*} [Field F] {n : ℕ} [NeZero n] {ζ : F} {g : ℕ}

/-- The transform in `x` of the coefficient of `z^a` of `R^c`. -/
noncomputable def rc (Rr : Fin g → ℤ → ZMod n → F) (ζ : F) (μ : ZMod n) (c : Fin g) (a : ℤ) : F :=
  ∑ x : ZMod n, Rr c a x * pw ζ (-(μ * x))

theorem four_terms (hζ : IsPrimitiveRoot ζ n) (s : Fin g → ℤ → ZMod n)
    (Rr Vv : Fin g → ℤ → ZMod n → F) (a e : ℤ) (c b : Fin g) (μ ν : ZMod n) :
    ∑ x : ZMod n, ∑ y : ZMod n, pw ζ (-(μ * x)) * pw ζ (-(ν * y)) *
        (Rr c a x * (Vv b e y - Vv b e (y + x + s c a)) +
          Rr b a y * (Vv c e x - Vv c e (x + y + s b a))) =
      (rc Rr ζ μ c a - pw ζ (ν * s c a) * rc Rr ζ (μ - ν) c a) * rc Vv ζ ν b e +
      (rc Rr ζ ν b a - pw ζ (μ * s b a) * rc Rr ζ (ν - μ) b a) * rc Vv ζ μ c e := by
  have hT1 : ∑ x : ZMod n, ∑ y : ZMod n, pw ζ (-(μ * x)) * pw ζ (-(ν * y)) *
      (Rr c a x * Vv b e y) = rc Rr ζ μ c a * rc Vv ζ ν b e := by
    unfold rc
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  have hT2 : ∑ x : ZMod n, ∑ y : ZMod n, pw ζ (-(μ * x)) * pw ζ (-(ν * y)) *
      (Rr c a x * Vv b e (y + x + s c a)) =
      pw ζ (ν * s c a) * rc Rr ζ (μ - ν) c a * rc Vv ζ ν b e := by
    rw [shift_sum hζ (Rr c a) (Vv b e) (s c a) μ ν]
    unfold rc; ring
  have hT3 : ∑ x : ZMod n, ∑ y : ZMod n, pw ζ (-(μ * x)) * pw ζ (-(ν * y)) *
      (Rr b a y * Vv c e x) = rc Rr ζ ν b a * rc Vv ζ μ c e := by
    unfold rc
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  have hT4 : ∑ x : ZMod n, ∑ y : ZMod n, pw ζ (-(μ * x)) * pw ζ (-(ν * y)) *
      (Rr b a y * Vv c e (x + y + s b a)) =
      pw ζ (μ * s b a) * rc Rr ζ (ν - μ) b a * rc Vv ζ μ c e := by
    rw [Finset.sum_comm]
    have := shift_sum hζ (Rr b a) (Vv c e) (s b a) ν μ
    unfold rc
    calc _ = ∑ y : ZMod n, ∑ x : ZMod n, pw ζ (-(ν * y)) * pw ζ (-(μ * x)) *
          (Rr b a y * Vv c e (x + y + s b a)) := by
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
            ring
      _ = _ := by rw [this]; ring
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hT1, hT2, hT3, hT4]
  ring

end Real

section Assembly

variable {F : Type*} [Field F] [CharZero F] {n : ℕ} [NeZero n] {ζ : F} {g : ℕ}

theorem lau_sub (S : Finset ℤ) (f h : ℤ → F) : lau S f - lau S h = lau S (f - h) := by
  unfold lau
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Pi.sub_apply, HahnSeries.single_sub]

theorem rc_of_not_mem (Vv : Fin g → ℤ → ZMod n → F) (eL eU : ℤ) (ζ : F)
    (hVb : ∀ b e y, Vv b e y ≠ 0 → e ∈ Finset.Icc eL eU) (ν : ZMod n) (b : Fin g) {e : ℤ}
    (he : e ∉ Finset.Icc eL eU) : rc Vv ζ ν b e = 0 := by
  unfold rc
  refine Finset.sum_eq_zero fun y _ => ?_
  by_contra hne
  exact he (hVb b e y (left_ne_zero_of_mul hne))

theorem ordv_eq_of_conj (σ : F ≃+* F) {X Y : Fin g → HahnSeries ℤ F}
    (h : ∀ c e, (Y c).coeff e = σ ((X c).coeff e))
    (h' : ∀ c e, (X c).coeff e = σ ((Y c).coeff e)) : ordv Y = ordv X := by
  have key : ∀ {X Y : Fin g → HahnSeries ℤ F},
      (∀ c e, (Y c).coeff e = σ ((X c).coeff e)) → ordv X ≤ ordv Y := by
    intro X Y h
    rw [le_ordv_iff]
    intro c e he
    rw [h, le_ordv_iff.1 le_rfl c e he, map_zero]
  exact le_antisymm (key h') (key h)

theorem sigma_pw (hζ : IsPrimitiveRoot ζ n) (σ : F ≃+* F) (hσζ : σ ζ = ζ⁻¹) (k : ZMod n) :
    σ (pw ζ k) = pw ζ (-k) := by
  unfold pw
  rw [map_pow, hσζ, inv_pow]
  exact (eq_inv_of_mul_eq_one_left (pw_neg_mul hζ k)).symm

theorem sigma_rc (hζ : IsPrimitiveRoot ζ n) (σ : F ≃+* F) (hσζ : σ ζ = ζ⁻¹)
    (Rr : Fin g → ℤ → ZMod n → F) (hRσ : ∀ c a x, σ (Rr c a x) = Rr c a x)
    (μ : ZMod n) (c : Fin g) (a : ℤ) : σ (rc Rr ζ μ c a) = rc Rr ζ (-μ) c a := by
  unfold rc
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul, hRσ, sigma_pw hζ σ hσζ, neg_mul, neg_neg]

/-- **`eq:private-tensor`, first summand.**  From the real-space identity through cost `C`, a
mean-zero `R`, and opposite characters of equal order, the first summand of the tensor vanishes
through `C`. -/
theorem first_summand_vanish (hζ : IsPrimitiveRoot ζ n) (σ : F ≃+* F) (hσζ : σ ζ = ζ⁻¹)
    (sg C aL aU eL eU : ℤ) (s : Fin g → ℤ → ZMod n) (Rr Vv : Fin g → ℤ → ZMod n → F)
    (hRσ : ∀ c a x, σ (Rr c a x) = Rr c a x) (hVσ : ∀ b e y, σ (Vv b e y) = Vv b e y)
    (hRb : ∀ c a x, Rr c a x ≠ 0 → a ∈ Finset.Icc aL aU)
    (hVb : ∀ b e y, Vv b e y ≠ 0 → e ∈ Finset.Icc eL eU ∧ (g : ℤ) ∣ ((b : ℕ) : ℤ) + (e - sg))
    (hmean : ∀ c a, ∑ x, Rr c a x = 0)
    (hB : ∀ (x y : ZMod n) (c b : Fin g) (E : ℤ), E ≤ C →
      ∑ a ∈ Finset.Icc aL aU, (Rr c a x * (Vv b (E - a) y - Vv b (E - a) (y + x + s c a)) +
        Rr b a y * (Vv c (E - a) x - Vv c (E - a) (x + y + s b a))) = 0) :
    ∀ (μ ν : ZMod n) (c b : Fin g) (e : ℤ), e ≤ C →
      (lau (Finset.Icc aL aU) (fun a => rc Rr ζ μ c a - pw ζ (ν * s c a) * rc Rr ζ (μ - ν) c a) *
        lau (Finset.Icc eL eU) (fun e => rc Vv ζ ν b e)).coeff e = 0 := by
  classical
  have hVb1 : ∀ b e y, Vv b e y ≠ 0 → e ∈ Finset.Icc eL eU := fun b e y h => (hVb b e y h).1
  set R : ZMod n → Fin g → HahnSeries ℤ F := fun μ c => lau (Finset.Icc aL aU) (fun a => rc Rr ζ μ c a)
    with hR
  set V : ZMod n → Fin g → HahnSeries ℤ F := fun ν b => lau (Finset.Icc eL eU) (fun e => rc Vv ζ ν b e)
    with hV
  set Rt : ZMod n → ZMod n → Fin g → HahnSeries ℤ F := fun ν l c =>
    lau (Finset.Icc aL aU) (fun a => pw ζ (ν * s c a) * rc Rr ζ l c a) with hRt
  have hsub : ∀ μ ν c, R μ c - Rt ν (μ - ν) c =
      lau (Finset.Icc aL aU) (fun a => rc Rr ζ μ c a - pw ζ (ν * s c a) * rc Rr ζ (μ - ν) c a) := by
    intro μ ν c
    simp only [hR, hRt]
    rw [lau_sub]; rfl
  have hVsupp : ∀ μ b e, (V μ b).coeff e ≠ 0 → (g : ℤ) ∣ ((b : ℕ) : ℤ) + (e - sg) := by
    intro μ b e h
    simp only [hV, coeff_lau] at h
    split_ifs at h with he
    · obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      exact (hVb b e y (left_ne_zero_of_mul hy)).2
    · exact absurd rfl h
  have hRtc : ∀ ν l c e, (Rt ν l c).coeff e ≠ 0 → (R l c).coeff e ≠ 0 := by
    intro ν l c e h
    simp only [hRt, hR, coeff_lau] at h ⊢
    split_ifs at h ⊢ with he
    · exact right_ne_zero_of_mul h
    · exact absurd rfl h
  have hR0 : ∀ c, R 0 c = 0 := by
    intro c
    ext e
    simp only [hR, coeff_lau, HahnSeries.coeff_zero]
    split_ifs
    · unfold rc
      simp [pw_zero, hmean]
    · rfl
  have hcR : ∀ μ, ordv (R (-μ)) = ordv (R μ) := by
    intro μ
    refine ordv_eq_of_conj σ ?_ ?_
    · intro c e
      simp only [hR, coeff_lau]
      split_ifs
      · exact (sigma_rc hζ σ hσζ Rr hRσ μ c e).symm
      · simp
    · intro c e
      simp only [hR, coeff_lau]
      split_ifs
      · have := sigma_rc hζ σ hσζ Rr hRσ (-μ) c e
        rw [neg_neg] at this
        exact this.symm
      · simp
  have hcV : ∀ μ, ordv (V (-μ)) = ordv (V μ) := by
    intro μ
    refine ordv_eq_of_conj σ ?_ ?_
    · intro c e
      simp only [hV, coeff_lau]
      split_ifs
      · exact (sigma_rc hζ σ hσζ Vv hVσ μ c e).symm
      · simp
    · intro c e
      simp only [hV, coeff_lau]
      split_ifs
      · have := sigma_rc hζ σ hσζ Vv hVσ (-μ) c e
        rw [neg_neg] at this
        exact this.symm
      · simp
  have hT : ∀ μ ν (c b : Fin g) (e : ℤ), e ≤ C →
      ((R μ c - Rt ν (μ - ν) c) * V ν b + V μ c * (R ν b - Rt μ (ν - μ) b)).coeff e = 0 := by
    intro μ ν c b E hE
    rw [mul_comm (V μ c), hsub, hsub, coeff_add, coeff_lau_mul, coeff_lau_mul]
    have hif : ∀ (ν : ZMod n) (b : Fin g) (a : ℤ),
        (if E - a ∈ Finset.Icc eL eU then rc Vv ζ ν b (E - a) else 0) = rc Vv ζ ν b (E - a) := by
      intro ν b a
      split_ifs with h
      · rfl
      · exact (rc_of_not_mem Vv eL eU ζ hVb1 ν b h).symm
    simp only [hif]
    rw [← Finset.sum_add_distrib]
    have hfour := fun a => four_terms hζ s Rr Vv a (E - a) c b μ ν
    have : ∑ a ∈ Finset.Icc aL aU,
        ((rc Rr ζ μ c a - pw ζ (ν * s c a) * rc Rr ζ (μ - ν) c a) * rc Vv ζ ν b (E - a) +
          (rc Rr ζ ν b a - pw ζ (μ * s b a) * rc Rr ζ (ν - μ) b a) * rc Vv ζ μ c (E - a)) =
        ∑ x : ZMod n, ∑ y : ZMod n, pw ζ (-(μ * x)) * pw ζ (-(ν * y)) *
          ∑ a ∈ Finset.Icc aL aU,
            (Rr c a x * (Vv b (E - a) y - Vv b (E - a) (y + x + s c a)) +
              Rr b a y * (Vv c (E - a) x - Vv c (E - a) (x + y + s b a))) := by
      calc _ = ∑ a ∈ Finset.Icc aL aU, ∑ x : ZMod n, ∑ y : ZMod n, pw ζ (-(μ * x)) * pw ζ (-(ν * y)) *
              (Rr c a x * (Vv b (E - a) y - Vv b (E - a) (y + x + s c a)) +
                Rr b a y * (Vv c (E - a) x - Vv c (E - a) (x + y + s b a))) :=
            Finset.sum_congr rfl fun a _ => (hfour a).symm
        _ = ∑ x : ZMod n, ∑ a ∈ Finset.Icc aL aU, ∑ y : ZMod n, pw ζ (-(μ * x)) * pw ζ (-(ν * y)) *
              (Rr c a x * (Vv b (E - a) y - Vv b (E - a) (y + x + s c a)) +
                Rr b a y * (Vv c (E - a) x - Vv c (E - a) (x + y + s b a))) := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum]
    rw [this]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    rw [hB x y c b E hE, mul_zero]
  intro μ ν c b e he
  rw [← hsub]
  exact (tensor_vanish sg C R V Rt hVsupp hRtc hR0 hcR hcV hT μ ν c b e he).1

/-- A product of two Laurent polynomials with a nonzero coefficient at `a` and at `e` does not
vanish through any cost `C ≥ a + e`. -/
theorem lau_mul_ne {A B : HahnSeries ℤ F} {a e C : ℤ} (hA : A.coeff a ≠ 0) (hB : B.coeff e ≠ 0)
    (hC : a + e ≤ C) : ∃ E, E ≤ C ∧ (A * B).coeff E ≠ 0 := by
  have hA1 := orderTop_le_of_coeff_ne_zero hA
  have hB1 := orderTop_le_of_coeff_ne_zero hB
  obtain ⟨oa, hoa⟩ : ∃ oa : ℤ, A.orderTop = oa := by
    cases h : A.orderTop with
    | top => rw [h] at hA1; exact absurd hA1 (by simp)
    | coe oa => exact ⟨oa, rfl⟩
  obtain ⟨ob, hob⟩ : ∃ ob : ℤ, B.orderTop = ob := by
    cases h : B.orderTop with
    | top => rw [h] at hB1; exact absurd hB1 (by simp)
    | coe ob => exact ⟨ob, rfl⟩
  rw [hoa] at hA1
  rw [hob] at hB1
  have hA2 : oa ≤ a := by exact_mod_cast hA1
  have hB2 : ob ≤ e := by exact_mod_cast hB1
  refine ⟨oa + ob, by omega, ?_⟩
  rw [coeff_mul_lead (van_iff.2 hoa.ge) (van_iff.2 hob.ge)]
  exact mul_ne_zero (coeff_orderTop_ne hoa) (coeff_orderTop_ne hob)

/-- **Invariance of the private lists.**  From the real-space identity through cost `C` and a
mean-zero `R`: a nonzero `R_a^c(x)` with `a + e ≤ C` forces `V_e^b` to be invariant under the
translation by `x + (c + a)/g`. -/
theorem real_invariance (hζ : IsPrimitiveRoot ζ n) (σ : F ≃+* F) (hσζ : σ ζ = ζ⁻¹)
    (sg C aL aU eL eU : ℤ) (s : Fin g → ℤ → ZMod n) (Rr Vv : Fin g → ℤ → ZMod n → F)
    (hRσ : ∀ c a x, σ (Rr c a x) = Rr c a x) (hVσ : ∀ b e y, σ (Vv b e y) = Vv b e y)
    (hRb : ∀ c a x, Rr c a x ≠ 0 → a ∈ Finset.Icc aL aU)
    (hVb : ∀ b e y, Vv b e y ≠ 0 → e ∈ Finset.Icc eL eU ∧ (g : ℤ) ∣ ((b : ℕ) : ℤ) + (e - sg))
    (hmean : ∀ c a, ∑ x, Rr c a x = 0)
    (hB : ∀ (x y : ZMod n) (c b : Fin g) (E : ℤ), E ≤ C →
      ∑ a ∈ Finset.Icc aL aU, (Rr c a x * (Vv b (E - a) y - Vv b (E - a) (y + x + s c a)) +
        Rr b a y * (Vv c (E - a) x - Vv c (E - a) (x + y + s b a))) = 0) :
    ∀ (c : Fin g) (a : ℤ) (x : ZMod n) (b : Fin g) (e : ℤ) (y : ZMod n), a + e ≤ C →
      Rr c a x ≠ 0 → Vv b e (y + (x + s c a)) = Vv b e y := by
  classical
  have hfs := first_summand_vanish hζ σ hσζ sg C aL aU eL eU s Rr Vv hRσ hVσ hRb hVb hmean hB
  have hVb1 : ∀ b e y, Vv b e y ≠ 0 → e ∈ Finset.Icc eL eU := fun b e y h => (hVb b e y h).1
  have hn : (n : F) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  -- the sums over exponents, for all `μ`
  have hμ : ∀ (μ ν : ZMod n) (c b : Fin g) (E : ℤ), E ≤ C →
      ∑ a ∈ Finset.Icc aL aU, (rc Rr ζ μ c a - pw ζ (ν * s c a) * rc Rr ζ (μ - ν) c a) *
        rc Vv ζ ν b (E - a) = 0 := by
    intro μ ν c b E hE
    have := hfs μ ν c b E hE
    rw [coeff_lau_mul] at this
    convert this using 2 with a ha
    split_ifs with h
    · rfl
    · rw [rc_of_not_mem Vv eL eU ζ hVb1 ν b h]
  -- the inverse transform in the first variable
  have hx : ∀ (ν : ZMod n) (c b : Fin g) (x : ZMod n) (E : ℤ), E ≤ C →
      ∑ a ∈ Finset.Icc aL aU, (Rr c a x * (1 - pw ζ (ν * (x + s c a)))) * rc Vv ζ ν b (E - a) = 0 := by
    intro ν c b x E hE
    have h1 : ∀ a : ℤ, ∑ μ : ZMod n, pw ζ (μ * x) * rc Rr ζ μ c a = (n : F) * Rr c a x := by
      intro a
      rw [fourier_inv hζ (Rr c a) x]
      refine Finset.sum_congr rfl fun μ _ => ?_
      unfold rc; ring
    have h2 : ∀ a : ℤ, ∑ μ : ZMod n, pw ζ (μ * x) * rc Rr ζ (μ - ν) c a =
        pw ζ (ν * x) * ((n : F) * Rr c a x) := by
      intro a
      rw [← h1 a, Finset.mul_sum]
      rw [← Equiv.sum_comp (Equiv.addRight ν)
        (fun μ => pw ζ (μ * x) * rc Rr ζ (μ - ν) c a)]
      refine Finset.sum_congr rfl fun μ _ => ?_
      simp only [Equiv.coe_addRight, add_sub_cancel_right]
      rw [add_mul, pw_add hζ]; ring
    have h3 : ∑ μ : ZMod n, pw ζ (μ * x) * ∑ a ∈ Finset.Icc aL aU,
        (rc Rr ζ μ c a - pw ζ (ν * s c a) * rc Rr ζ (μ - ν) c a) * rc Vv ζ ν b (E - a) = 0 :=
      Finset.sum_eq_zero fun μ _ => by rw [hμ μ ν c b E hE, mul_zero]
    simp only [Finset.mul_sum] at h3
    rw [Finset.sum_comm] at h3
    have h4 : ∀ a ∈ Finset.Icc aL aU, ∑ μ : ZMod n, pw ζ (μ * x) *
        ((rc Rr ζ μ c a - pw ζ (ν * s c a) * rc Rr ζ (μ - ν) c a) * rc Vv ζ ν b (E - a)) =
        (n : F) * ((Rr c a x * (1 - pw ζ (ν * (x + s c a)))) * rc Vv ζ ν b (E - a)) := by
      intro a _
      have : ∀ μ : ZMod n, pw ζ (μ * x) *
          ((rc Rr ζ μ c a - pw ζ (ν * s c a) * rc Rr ζ (μ - ν) c a) * rc Vv ζ ν b (E - a)) =
          (pw ζ (μ * x) * rc Rr ζ μ c a - pw ζ (ν * s c a) * (pw ζ (μ * x) * rc Rr ζ (μ - ν) c a)) *
            rc Vv ζ ν b (E - a) := fun μ => by ring
      simp only [this]
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, h1, ← Finset.mul_sum, h2]
      have e : pw ζ (ν * (x + s c a)) = pw ζ (ν * x) * pw ζ (ν * s c a) := by
        rw [mul_add, pw_add hζ]
      rw [e]; ring
    rw [Finset.sum_congr rfl h4, ← Finset.mul_sum] at h3
    exact (mul_eq_zero.1 h3).resolve_left hn
  -- the order argument
  have hprod : ∀ (ν : ZMod n) (c b : Fin g) (x : ZMod n) (a e : ℤ), a + e ≤ C →
      Rr c a x * (1 - pw ζ (ν * (x + s c a))) * rc Vv ζ ν b e = 0 := by
    intro ν c b x a e hae
    by_contra hne
    have hA : (lau (Finset.Icc aL aU)
        (fun a => Rr c a x * (1 - pw ζ (ν * (x + s c a))))).coeff a ≠ 0 := by
      rw [coeff_lau, if_pos]
      · exact left_ne_zero_of_mul hne
      · exact hRb c a x (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
    have hBc : (lau (Finset.Icc eL eU) (fun e => rc Vv ζ ν b e)).coeff e ≠ 0 := by
      rw [coeff_lau, if_pos]
      · exact right_ne_zero_of_mul hne
      · by_contra hnm
        exact right_ne_zero_of_mul hne (rc_of_not_mem Vv eL eU ζ hVb1 ν b hnm)
    obtain ⟨E, hE, hEne⟩ := lau_mul_ne hA hBc hae
    apply hEne
    rw [coeff_lau_mul]
    convert hx ν c b x E hE using 2 with a' ha'
    split_ifs with h
    · rfl
    · rw [rc_of_not_mem Vv eL eU ζ hVb1 ν b h]
  intro c a x b e y hae hR
  have hν : ∀ ν : ZMod n, (1 - pw ζ (ν * (x + s c a))) * rc Vv ζ ν b e = 0 := by
    intro ν
    have := hprod ν c b x a e hae
    rw [mul_assoc] at this
    exact (mul_eq_zero.1 this).resolve_left hR
  have key : ∀ w : ZMod n, w = x + s c a →
      (n : F) * Vv b e (y + w) = (n : F) * Vv b e y := by
    intro w hw
    rw [fourier_inv hζ (Vv b e) (y + w), fourier_inv hζ (Vv b e) y]
    refine Finset.sum_congr rfl fun ν _ => ?_
    have := hν ν
    have e1 : (∑ y', Vv b e y' * pw ζ (-(ν * y'))) = rc Vv ζ ν b e := rfl
    rw [e1, mul_add, pw_add hζ, hw]
    linear_combination (-(pw ζ (ν * y))) * this
  exact mul_left_cancel₀ hn (key _ rfl)

end Assembly

section LambdaCase

open SkewRestorationClock.Operators SkewGluing

/-- **`real_invariance` over the letter field.** -/
theorem real_invariance_lambda {n : ℕ} [NeZero n] {g : ℕ} (sg C aL aU eL eU : ℤ)
    (s : Fin g → ℤ → ZMod n) (Rr Vv : Fin g → ℤ → ZMod n → LambdaField)
    (hRb : ∀ c a x, Rr c a x ≠ 0 → a ∈ Finset.Icc aL aU)
    (hVb : ∀ b e y, Vv b e y ≠ 0 → e ∈ Finset.Icc eL eU ∧ (g : ℤ) ∣ ((b : ℕ) : ℤ) + (e - sg))
    (hmean : ∀ c a, ∑ x, Rr c a x = 0)
    (hB : ∀ (x y : ZMod n) (c b : Fin g) (E : ℤ), E ≤ C →
      ∑ a ∈ Finset.Icc aL aU, (Rr c a x * (Vv b (E - a) y - Vv b (E - a) (y + x + s c a)) +
        Rr b a y * (Vv c (E - a) x - Vv c (E - a) (x + y + s b a))) = 0) :
    ∀ (c : Fin g) (a : ℤ) (x : ZMod n) (b : Fin g) (e : ℤ) (y : ZMod n), a + e ≤ C →
      Rr c a x ≠ 0 → Vv b e (y + (x + s c a)) = Vv b e y := by
  classical
  obtain ⟨σ, hσ⟩ := exists_inverting_aut (n := n)
  set K := CyclotomicField n LambdaField
  set ζ := IsCyclotomicExtension.zeta n LambdaField K
  have hprim : IsPrimitiveRoot ζ n := IsCyclotomicExtension.zeta_spec n LambdaField K
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap LambdaField K).injective
  have hinj : Function.Injective (algebraMap LambdaField K) := (algebraMap LambdaField K).injective
  have h := real_invariance (F := K) hprim σ.toRingEquiv hσ sg C aL aU eL eU s
    (fun c a x => algebraMap LambdaField K (Rr c a x))
    (fun b e y => algebraMap LambdaField K (Vv b e y))
    (fun c a x => σ.commutes _) (fun b e y => σ.commutes _)
    (fun c a x hne => hRb c a x (fun h0 => hne (by simp [h0])))
    (fun b e y hne => hVb b e y (fun h0 => hne (by simp [h0])))
    (fun c a => by rw [← map_sum, hmean, map_zero])
    (fun x y c b E hE => by
      have := congrArg (algebraMap LambdaField K) (hB x y c b E hE)
      simpa [map_sum, map_add, map_mul, map_sub] using this)
  intro c a x b e y hae hR
  exact hinj (h c a x b e y hae (fun h0 => hR (hinj (by simpa using h0))))

end LambdaCase

end SkewRestorationClock.Compensation
