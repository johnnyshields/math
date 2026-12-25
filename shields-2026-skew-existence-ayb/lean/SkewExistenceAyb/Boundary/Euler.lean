/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Polarization

/-!
# Weighted Euler identity and vanishing rows

Formalizes `shields-2026-skew-existence-ayb.tex`, `subsec:pivot`: with `c = log R`, the whole
`i`th row of `X` vanishes if and only if `c_i = 0`.

The coefficient `i c_i` is read as `[z^i] (z R' / R)`, the difference of the logarithmic
derivatives of `U_G` and `U_F`.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words Matrix
open PowerSeries (coeff)

variable {N : ℕ}

/-- The weighted Euler operator `∑_{j ≤ M} j h_j ∂_{h_j}`. -/
noncomputable def eul (M : ℕ) (f : HField) : HField :=
  ∑ j ∈ Finset.range M, ((j + 1 : ℕ) : HField) * hK (j + 1) * dh (j + 1).toPNat' f

theorem eul_add (M : ℕ) (f g : HField) : eul M (f + g) = eul M f + eul M g := by
  simp only [eul, dh_add, mul_add, Finset.sum_add_distrib]

theorem eul_zero (M : ℕ) : eul M 0 = 0 := by simp [eul, dh_zero]

theorem eul_mul (M : ℕ) (f g : HField) : eul M (f * g) = eul M f * g + f * eul M g := by
  simp only [eul, dh_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem eul_sum (M : ℕ) {ι : Type*} (s : Finset ι) (f : ι → HField) :
    eul M (∑ i ∈ s, f i) = ∑ i ∈ s, eul M (f i) := by
  simp only [eul, dh_sum, Finset.mul_sum]
  exact Finset.sum_comm

private theorem toPNat_val (j : ℕ) : ((j + 1).toPNat' : ℕ) = j + 1 := by simp

theorem eul_hK {M k : ℕ} (hk : k ≤ M) : eul M (hK k) = k * hK k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [show hK 0 = 1 by simp [hK]]
    simp [eul, dh_one]
  rw [eul, Finset.sum_eq_single (k - 1)]
  · rw [dh_hK, toPNat_val, ite_eq_left (by omega), mul_one, show k - 1 + 1 = k by omega]
  · intro j _ hj
    rw [dh_hK, toPNat_val, ite_eq_right (by omega), mul_zero]
  · exact fun h => absurd (Finset.mem_range.mpr (by omega)) h

/-- **`U_A[n]` is homogeneous of weight `n`.** -/
theorem eul_uA {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N) (n : ℕ) :
    eul N (uA hA n) = n * uA hA n := by
  set z : ℕ → HField := fun k => eul N (uA hA k) - k * uA hA k with hz
  have hinput : IsInput A (fun k => uA hA k + z k) := by
    refine ⟨fun k hk => ?_, ?_, fun k hk hkN => ?_⟩
    · simp only [hz, (isInput_uA hA).support k hk, eul_zero, mul_zero, sub_zero, add_zero]
    · simp only [hz, uA_zero, Nat.cast_zero, zero_mul, sub_zero]
      rw [show eul N 1 = 0 by simp [eul, dh_one], add_zero]
    · have hkle : k ≤ N := by
        have := (Finset.mem_filter.mp hk).1
        rw [Finset.mem_range] at this
        omega
      have htest := (isInput_uA hA).test k hk hkN
      have e : heat (fun k => uA hA k + z k) k = heat (uA hA) k + heat z k := by
        simp only [heat, mul_add, Finset.sum_add_distrib]
      have ez : heat z k = eul N (heat (uA hA) k) - k * heat (uA hA) k := by
        rw [heat, heat, eul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j ≤ k := by have := Finset.mem_range.mp hj; omega
        rw [eul_mul, eul_hK (by omega), Nat.cast_sub hjk, hz]
        ring
      rw [e, ez, htest, eul_zero, mul_zero, sub_zero, add_zero]
  have := congrFun (eq_uA hA hinput) n
  have h0 : z n = 0 := add_left_cancel (this.trans (add_zero _).symm)
  exact sub_eq_zero.mp h0

/-! ## Logarithmic derivative -/

/-- `z U_A' / U_A`. -/
noncomputable def zlog {A : Diagram} (hA : IsConnectedSkew A) : PowerSeries HField :=
  PowerSeries.X * PowerSeries.derivative (uS hA) * (uS hA)⁻¹

private theorem coeff_X_mul_derivative (f : PowerSeries HField) (n : ℕ) :
    coeff n (PowerSeries.X * PowerSeries.derivative f) = n * coeff n f := by
  cases n with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast; ring

/-- `z U' / U = ∑_j j h_j ∂_{h_j} log U`. -/
theorem coeff_zlog {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N) (i : ℕ) :
    coeff i (zlog hA) = ∑ j ∈ Finset.range N,
      ((j + 1 : ℕ) : HField) * hK (j + 1) * coeff i (qS hA (j + 1).toPNat') := by
  have e : PowerSeries.X * PowerSeries.derivative (uS hA)
      = ∑ j ∈ Finset.range N, PowerSeries.C (((j + 1 : ℕ) : HField) * hK (j + 1))
          * dS (j + 1).toPNat' (uS hA) := by
    ext n
    rw [coeff_X_mul_derivative, map_sum]
    simp only [PowerSeries.coeff_C_mul, dS, uS, PowerSeries.coeff_mk]
    exact (eul_uA hA hN n).symm
  rw [zlog, e, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, PowerSeries.coeff_C_mul, qS]

/-- `∂_{h_ℓ} [z^i] (z U'/U) = i [z^i] ∂_{h_ℓ} log U`. -/
theorem dh_coeff_zlog {A : Diagram} (hA : IsConnectedSkew A) (ℓ : ℕ+) (i : ℕ) :
    dh ℓ (coeff i (zlog hA)) = i * coeff i (qS hA ℓ) := by
  set u := uS hA with hu
  have hunit := constantCoeff_uS hA
  have hinv : u * u⁻¹ = 1 := uS_mul_inv hA
  have hcomm : ∀ f : PowerSeries HField,
      dS ℓ (PowerSeries.derivative f) = PowerSeries.derivative (dS ℓ f) := by
    intro f
    ext n
    simp only [dS, PowerSeries.coeff_mk, PowerSeries.coeff_derivative, dh_mul]
    have : dh ℓ ((n : HField) + 1) = 0 := by
      have := dh_algebraMap ℓ ((n : Lambda) + 1)
      simpa using this
    rw [this, mul_zero, add_zero]
  have hdX : dS ℓ (PowerSeries.X : PowerSeries HField) = 0 := by
    ext n
    simp only [dS, PowerSeries.coeff_mk, PowerSeries.coeff_X, map_zero]
    split_ifs
    · exact dh_one ℓ
    · exact dh_zero ℓ
  have h1 : dS ℓ (1 : PowerSeries HField) = 0 := by
    ext n
    simp only [dS, PowerSeries.coeff_mk, PowerSeries.coeff_one, map_zero]
    split_ifs
    · exact dh_one ℓ
    · exact dh_zero ℓ
  have hdinv : dS ℓ u⁻¹ = -(dS ℓ u * u⁻¹ * u⁻¹) := by
    have h := congrArg (dS ℓ) hinv
    rw [dS_mul, h1] at h
    linear_combination (u⁻¹) * h - (dS ℓ u⁻¹) * hinv
  have hder : PowerSeries.derivative u⁻¹
      = -(PowerSeries.derivative u * u⁻¹ * u⁻¹) := by
    have h := congrArg (PowerSeries.derivative) hinv
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
    linear_combination (u⁻¹) * h - (PowerSeries.derivative u⁻¹) * hinv
  have key : dS ℓ (zlog hA) = PowerSeries.X * PowerSeries.derivative (qS hA ℓ) := by
    rw [zlog, qS, ← hu, dS_mul, dS_mul, hdX, hcomm, hdinv, Derivation.leibniz, hder,
      smul_eq_mul, smul_eq_mul]
    ring
  have := congrArg (coeff i) key
  rw [coeff_X_mul_derivative] at this
  simpa only [dS, PowerSeries.coeff_mk] using this

namespace Coequal

variable {F G : Diagram}

/-- **A row of `X` vanishes exactly when the logarithmic coefficient of `R` does**
(`subsec:pivot`). -/
theorem row_eq_zero_iff (h : Coequal F G N) {i : ℕ} (hi : i ≤ N) (hi0 : 0 < i) :
    (∀ a ≤ N, ent h.xM i a = 0) ↔ coeff i (zlog h.right) = coeff i (zlog h.left) := by
  have hi' : i < N + 1 := by omega
  have hlog : ∀ j < N, ((j + 1).toPNat' : ℕ) ≤ N := fun j hj => by simpa using hj
  constructor
  · intro hrow
    rw [coeff_zlog h.right h.span_right, coeff_zlog h.left h.span_left]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have := h.log_row (j + 1).toPNat' (hlog j hj') hi
    rw [Finset.sum_eq_zero fun a ha => by
      rw [hrow a (by have := Finset.mem_range.mp ha; omega), zero_mul], sub_eq_zero] at this
    rw [this]
  · intro hc
    have hd : ∀ ℓ : ℕ+, coeff i (qS h.right ℓ) = coeff i (qS h.left ℓ) := by
      intro ℓ
      have := congrArg (dh ℓ) hc
      rw [dh_coeff_zlog, dh_coeff_zlog] at this
      refine mul_left_cancel₀ ?_ this
      exact_mod_cast hi0.ne'
    have hcol : ∀ j : Fin (N + 1), j ≠ 0 → h.dQ ⟨i, hi'⟩ j = 0 := by
      intro j hj
      have hj0 : 0 < j.val := Nat.pos_of_ne_zero fun c => hj (Fin.ext c)
      set ℓ : ℕ+ := ⟨j.val, hj0⟩
      have e : j.val = (ℓ : ℕ) := rfl
      have : (h.dQ *ᵥ eVec N j.val) ⟨i, hi'⟩ = 0 := by
        rw [dQ, sub_mulVec, e, qM_mulVec_eVec, qM_mulVec_eVec, Pi.sub_apply]
        exact sub_eq_zero.mpr (hd ℓ)
      rwa [eVec_eq_single, mulVec_single_one] at this
    have hzero : h.dQ ⟨i, hi'⟩ 0 = 0 := by
      have hheat : h.dQ *ᵥ vec N hS = 0 := by
        rw [dQ, sub_mulVec, qM_mulVec_hS, qM_mulVec_hS, sub_self]
      have h0 := congrFun hheat ⟨i, hi'⟩
      change (∑ j, h.dQ ⟨i, hi'⟩ j * vec N hS j) = 0 at h0
      rw [Finset.sum_eq_single 0 (fun j _ hj => by rw [hcol j hj, zero_mul]) (by simp)] at h0
      have : vec N hS 0 = 1 := by simp [vec, hS, hK]
      rwa [this, mul_one] at h0
    intro a ha
    rw [ent_of_lt _ hi' (by omega), h.xM_eq, mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = 0
    · rw [hk, hzero, zero_mul]
    · rw [hcol k hk, zero_mul]

end Coequal

end SkewExistenceAyb
