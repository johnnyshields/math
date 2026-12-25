/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Coframe
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Partial derivatives in the complete letters, and Toeplitz matrices

The derivations `∂_{h_ℓ}` of `ℚ(h_1, h_2, …)`, and the multiplication matrices `M_f` of
`shields-2026-skew-existence-ayb.tex`, `sec:inputs`, with their entrywise derivatives.
-/

namespace SkewExistenceAyb

open SkewGluing MvPolynomial Matrix

/-! ## The derivation of the fraction field -/

private noncomputable abbrev φ : Lambda →+* HField := algebraMap Lambda HField

private theorem φ_ne_zero {b : Lambda} (hb : b ≠ 0) : φ b ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective Lambda HField)).mpr hb

private theorem exists_frac (z : HField) : ∃ p : Lambda × Lambda, p.2 ≠ 0 ∧ z = φ p.1 / φ p.2 := by
  obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (A := Lambda) z
  exact ⟨(a, b), nonZeroDivisors.ne_zero hb, h.symm⟩

/-- The partial derivative `∂_{h_ℓ}` on `ℚ(h_1, h_2, …)`. -/
noncomputable def dh (ℓ : ℕ+) (z : HField) : HField :=
  let p := Classical.choose (exists_frac z)
  φ (pderiv ℓ p.1 * p.2 - p.1 * pderiv ℓ p.2) / φ p.2 ^ 2

/-- The quotient rule, for any representation. -/
theorem dh_div (ℓ : ℕ+) (a : Lambda) {b : Lambda} (hb : b ≠ 0) :
    dh ℓ (algebraMap Lambda HField a / algebraMap Lambda HField b) =
      algebraMap Lambda HField (pderiv ℓ a * b - a * pderiv ℓ b) /
        algebraMap Lambda HField b ^ 2 := by
  have hp := Classical.choose_spec (exists_frac (φ a / φ b))
  unfold dh
  set p := Classical.choose (exists_frac (φ a / φ b)) with hpdef
  obtain ⟨hp2, he⟩ := hp
  have h : a * p.2 = p.1 * b := by
    refine IsFractionRing.injective Lambda HField ?_
    rw [div_eq_div_iff (φ_ne_zero hb) (φ_ne_zero hp2)] at he
    rw [map_mul, map_mul]; exact he
  have hd := congrArg (pderiv ℓ) h
  rw [pderiv_mul, pderiv_mul] at hd
  change φ (pderiv ℓ p.1 * p.2 - p.1 * pderiv ℓ p.2) / φ p.2 ^ 2
    = φ (pderiv ℓ a * b - a * pderiv ℓ b) / φ b ^ 2
  rw [div_eq_div_iff (pow_ne_zero 2 (φ_ne_zero hp2)) (pow_ne_zero 2 (φ_ne_zero hb)),
    ← map_pow, ← map_pow, ← map_mul, ← map_mul]
  refine congrArg _ ?_
  linear_combination (-(b * p.2)) * hd + (b * pderiv ℓ p.2 + p.2 * pderiv ℓ b) * h

theorem dh_algebraMap (ℓ : ℕ+) (a : Lambda) :
    dh ℓ (algebraMap Lambda HField a) = algebraMap Lambda HField (pderiv ℓ a) := by
  have := dh_div ℓ a (b := 1) one_ne_zero
  simpa using this

theorem dh_add (ℓ : ℕ+) (x y : HField) : dh ℓ (x + y) = dh ℓ x + dh ℓ y := by
  obtain ⟨⟨a, b⟩, hb, rfl⟩ := exists_frac x
  obtain ⟨⟨c, d⟩, hd, rfl⟩ := exists_frac y
  have hb' := φ_ne_zero hb
  have hd' := φ_ne_zero hd
  have e : φ a / φ b + φ c / φ d = φ (a * d + b * c) / φ (b * d) := by
    rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hb' hd']
  simp only [φ] at e hb' hd' ⊢
  rw [e, dh_div ℓ _ (mul_ne_zero hb hd), dh_div ℓ _ hb, dh_div ℓ _ hd]
  simp only [map_add, map_sub, map_mul, pderiv_mul]
  field_simp
  ring

theorem dh_mul (ℓ : ℕ+) (x y : HField) : dh ℓ (x * y) = dh ℓ x * y + x * dh ℓ y := by
  obtain ⟨⟨a, b⟩, hb, rfl⟩ := exists_frac x
  obtain ⟨⟨c, d⟩, hd, rfl⟩ := exists_frac y
  have hb' := φ_ne_zero hb
  have hd' := φ_ne_zero hd
  have e : φ a / φ b * (φ c / φ d) = φ (a * c) / φ (b * d) := by
    rw [map_mul, map_mul, div_mul_div_comm]
  simp only [φ] at e hb' hd' ⊢
  rw [e, dh_div ℓ _ (mul_ne_zero hb hd), dh_div ℓ _ hb, dh_div ℓ _ hd]
  simp only [map_add, map_sub, map_mul, pderiv_mul]
  field_simp
  ring

/-- `∂_{h_ℓ}` as an additive map. -/
noncomputable def dhHom (ℓ : ℕ+) : HField →+ HField := AddMonoidHom.mk' (dh ℓ) (dh_add ℓ)

theorem dh_zero (ℓ : ℕ+) : dh ℓ 0 = 0 := map_zero (dhHom ℓ)

theorem dh_one (ℓ : ℕ+) : dh ℓ 1 = 0 := by
  have := dh_algebraMap ℓ 1
  simpa using this

theorem dh_neg (ℓ : ℕ+) (x : HField) : dh ℓ (-x) = -dh ℓ x := map_neg (dhHom ℓ) x

theorem dh_sum (ℓ : ℕ+) {ι : Type*} (s : Finset ι) (f : ι → HField) :
    dh ℓ (∑ i ∈ s, f i) = ∑ i ∈ s, dh ℓ (f i) := map_sum (dhHom ℓ) f s

theorem dh_hK (ℓ : ℕ+) (n : ℕ) : dh ℓ (hK n) = if n = ℓ then 1 else 0 := by
  rw [hK, dh_algebraMap]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [hPos_zero, pderiv_one, map_zero, ite_eq_right ℓ.pos.ne]
  have e : hPos n = X ⟨n, hn⟩ := hPos_pnat ⟨n, hn⟩
  rw [e]
  split_ifs with h
  · have : (⟨n, hn⟩ : ℕ+) = ℓ := PNat.coe_injective h
    subst this
    exact (congrArg _ (pderiv_X_self _)).trans (map_one _)
  · exact (congrArg _ (pderiv_X_of_ne fun e => h (by rw [← e]; rfl))).trans (map_zero _)

/-! ## Entrywise derivatives -/

variable {m n o : Type*}

/-- The entrywise derivative of a matrix. -/
noncomputable def dM (ℓ : ℕ+) (A : Matrix m n HField) : Matrix m n HField := A.map (dh ℓ)

theorem dM_add (ℓ : ℕ+) (A B : Matrix m n HField) : dM ℓ (A + B) = dM ℓ A + dM ℓ B := by
  ext; simp [dM, dh_add]

theorem dM_neg (ℓ : ℕ+) (A : Matrix m n HField) : dM ℓ (-A) = -dM ℓ A := by
  ext; simp [dM, dh_neg]

theorem dM_one [DecidableEq n] (ℓ : ℕ+) : dM ℓ (1 : Matrix n n HField) = 0 := by
  ext i j
  simp only [dM, map_apply, one_apply, Matrix.zero_apply]
  split_ifs
  · exact dh_one ℓ
  · exact dh_zero ℓ

theorem dM_mul [Fintype n] (ℓ : ℕ+) (A : Matrix m n HField) (B : Matrix n o HField) :
    dM ℓ (A * B) = dM ℓ A * B + A * dM ℓ B := by
  ext i j
  simp only [dM, map_apply, mul_apply, Matrix.add_apply, dh_sum, dh_mul, Finset.sum_add_distrib]

/-! ## Multiplication matrices -/

open PowerSeries (coeff)

/-- The matrix `M_f` of multiplication by `f` modulo `z^{N+1}`. -/
noncomputable def toep (N : ℕ) (f : PowerSeries HField) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) HField :=
  Matrix.of fun i j => if j ≤ i then coeff (i.val - j.val) f else 0

/-- The column of a series modulo `z^{N+1}`. -/
noncomputable def vec (N : ℕ) (f : PowerSeries HField) : Fin (N + 1) → HField :=
  fun i => coeff i.val f

variable {N : ℕ}

theorem toep_mulVec_vec (f g : PowerSeries HField) :
    toep N f *ᵥ vec N g = vec N (f * g) := by
  funext i
  have h : ∑ j : Fin (N + 1), (if j.val ≤ i.val then coeff (i.val - j.val) f else 0) * coeff j.val g
      = ∑ j ∈ Finset.range (i.val + 1), coeff j g * coeff (i.val - j) f := by
    rw [Fin.sum_univ_eq_sum_range
      (fun j => (if j ≤ i.val then coeff (i.val - j) f else 0) * coeff j g)]
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.le_of_lt_succ i.isLt)))]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.mp hj
      rw [ite_eq_left (by omega), mul_comm]
    · intro j _ hj
      rw [Finset.mem_range] at hj
      rw [ite_eq_right (by omega), zero_mul]
  simp only [mulVec, dotProduct, toep, of_apply, vec]
  refine h.trans ?_
  rw [mul_comm f g, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem toep_apply_col (f : PowerSeries HField) (i j : Fin (N + 1)) :
    toep N f i j = vec N (f * PowerSeries.X ^ j.val) i := by
  simp only [toep, of_apply, vec, PowerSeries.coeff_mul_X_pow']
  rfl

theorem toep_mul (f g : PowerSeries HField) : toep N f * toep N g = toep N (f * g) := by
  ext i j
  have e : (fun k => toep N g k j) = vec N (g * PowerSeries.X ^ j.val) :=
    funext fun k => toep_apply_col g k j
  change (toep N f *ᵥ fun k => toep N g k j) i = _
  rw [e, toep_mulVec_vec, toep_apply_col, mul_assoc]

theorem toep_one : toep N 1 = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [toep]
  rw [one_apply_ne h]
  simp only [toep, of_apply]
  split_ifs with h1
  · have hlt : j.val < i.val :=
      lt_of_le_of_ne (α := ℕ) h1 fun e => h (Fin.ext e.symm)
    rw [PowerSeries.coeff_one, ite_eq_right (Nat.sub_ne_zero_of_lt hlt)]
  · rfl

theorem toep_comm (f g : PowerSeries HField) : toep N f * toep N g = toep N g * toep N f := by
  rw [toep_mul, toep_mul, mul_comm]

theorem toep_congr {f g : PowerSeries HField} (h : ∀ n ≤ N, coeff n f = coeff n g) :
    toep N f = toep N g := by
  ext i j
  simp only [toep, of_apply]
  split_ifs
  · exact h _ (by omega)
  · rfl

/-- The coefficientwise derivative of a series. -/
noncomputable def dS (ℓ : ℕ+) (f : PowerSeries HField) : PowerSeries HField :=
  PowerSeries.mk fun n => dh ℓ (coeff n f)

theorem dM_toep (ℓ : ℕ+) (f : PowerSeries HField) : dM ℓ (toep N f) = toep N (dS ℓ f) := by
  ext i j
  simp only [dM, toep, map_apply, of_apply, dS, PowerSeries.coeff_mk]
  split_ifs
  · rfl
  · exact dh_zero ℓ

/-- Reflection of both indices transposes a multiplication matrix. -/
theorem toep_rev (f : PowerSeries HField) (i j : Fin (N + 1)) :
    toep N f i.rev j.rev = toep N f j i := by
  have e : i.rev.val - j.rev.val = j.val - i.val := by
    have := i.isLt
    have := j.isLt
    simp only [Fin.val_rev]
    omega
  simp only [toep, of_apply, Fin.rev_le_rev, e]

end SkewExistenceAyb
