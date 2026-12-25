/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Active
import SkewExistenceAyb.Layers.StoppedPower

/-!
# The amplitude of two coequal end pieces

The second half of `lem:cap-input`: `eq:cap-compensator` and `eq:cap-amplitude` for two coequal
words `P`, `Z` of span `t + c` cut from the comparison of `F` and `G`, given the value
`S[t] = α χ_P` of the intersection calculation.  The construction of `P` and `Z` from the two
natural heads and that value are hypotheses.
-/

namespace SkewExistenceAyb.Layers

open SkewGluing SkewRestorationClock.Words Matrix
open PowerSeries (coeff X)

/-- **`lem:cap-input`, the amplitude.**  Let `t` be the lag of `S = U_G / U_F`, let `P`, `Z` be
coequal of span `t + c` with `P` cut from the initial end of `F` before `t` and the turn of `Z`
from the initial end of the turn of `F`, let `S[t] = α χ_P` with `α` independent of the letters of
index in `(c, t + c]`, and let row `t` of the contrast have no support before column
`N - (t + c)`.  Then `U_P U_{P*} / (U_F U_{F*}) = U_Z / U_P` below `z^t`
(`eq:cap-compensator`), and the row is `α U_Z / U_P` there (`eq:cap-amplitude`). -/
theorem cap_amplitude {F G P Z : Diagram} {N t c : ℕ} (h : Coequal F G N)
    (hc : Coequal P Z (t + c)) (ht : 0 < t) (htc : t + c ≤ N)
    (lag : ∀ k < t, uA h.right k = uA h.left k) (α : HField)
    (value : coeff t (uS h.right * (uS h.left)⁻¹) = α * chi hc.left)
    (const : ∀ ℓ : ℕ+, c < (ℓ : ℕ) → (ℓ : ℕ) ≤ t + c → dh ℓ α = 0)
    (first : ∀ a < N - (t + c), ent h.xM t a = 0)
    (prefP : ∀ k < t, uA hc.left k = uA h.left k)
    (prefZ : ∀ k < t, uA (isConnectedSkew_rotate hc.right) k
      = uA (isConnectedSkew_rotate h.left) k) :
    (∀ k < t, coeff k (wS hc.left * (wS h.left)⁻¹) = coeff k (uS hc.right * (uS hc.left)⁻¹)) ∧
      ∀ j < t, ent h.xM t (N - (t + c) + j)
        = α * coeff j (uS hc.right * (uS hc.left)⁻¹) := by
  have dvd_of : ∀ f g : PowerSeries HField, (∀ k < t, coeff k f = coeff k g) → X ^ t ∣ f - g :=
    fun f g hfg => PowerSeries.X_pow_dvd_iff.2 fun k hk => by rw [map_sub, hfg k hk, sub_self]
  have of_dvd : ∀ f g : PowerSeries HField, X ^ t ∣ f - g → ∀ k < t, coeff k f = coeff k g :=
    fun f g hfg k hk => sub_eq_zero.1 (by rw [← map_sub]; exact PowerSeries.X_pow_dvd_iff.1 hfg k hk)
  have inv : ∀ {A : Diagram} (hA : IsConnectedSkew A), uS hA * (uS hA)⁻¹ = 1 := fun hA =>
    PowerSeries.mul_inv_cancel _ (uS_ne_zero hA)
  have compensator : ∀ k < t,
      coeff k (wS hc.left * (wS h.left)⁻¹) = coeff k (uS hc.right * (uS hc.left)⁻¹) := by
    have hP : X ^ t ∣ uS hc.left - uS h.left := dvd_of _ _ fun k hk => by
      rw [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, prefP k hk]
    have hZ : X ^ t ∣ uS (isConnectedSkew_rotate hc.right)
        - uS (isConnectedSkew_rotate h.left) := dvd_of _ _ fun k hk => by
      rw [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, prefZ k hk]
    have hW : X ^ t ∣ wS hc.left - wS hc.right := dvd_of _ _ fun k hk => by
      rw [coeff_wS, coeff_wS]
      exact paired_input hc.left hc.right hc.schur (by rw [hc.span_left]; omega)
    have w0 : wS h.left * (wS h.left)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (constantCoeff_wS _)
    -- `W_P U_P = U_Z W_F` below `z^t`
    have cross : X ^ t ∣ wS hc.left * uS hc.left - uS hc.right * wS h.left := by
      have e : wS hc.left * uS hc.left - uS hc.right * wS h.left
          = (wS hc.left - wS hc.right) * uS hc.left
            + uS hc.right * ((uS (isConnectedSkew_rotate hc.right)
                - uS (isConnectedSkew_rotate h.left)) * uS hc.left
              + uS (isConnectedSkew_rotate h.left) * (uS hc.left - uS h.left)) := by
        simp only [wS]; ring
      rw [e]
      exact dvd_add (hW.mul_right _)
        ((dvd_add (hZ.mul_right _) (hP.mul_left _)).mul_left _)
    refine of_dvd _ _ ?_
    have e : wS hc.left * (wS h.left)⁻¹ - uS hc.right * (uS hc.left)⁻¹
        = (wS hc.left * uS hc.left - uS hc.right * wS h.left)
          * ((wS h.left)⁻¹ * (uS hc.left)⁻¹) := by
      linear_combination (-(wS hc.left * (wS h.left)⁻¹)) * inv hc.left
        + (uS hc.right * (uS hc.left)⁻¹) * w0
    rw [e]
    exact cross.mul_right _
  refine ⟨compensator, fun j hj => ?_⟩
  -- the row against the paired input
  set R := uS h.right * (uS h.left)⁻¹ with hR
  set x : PowerSeries HField := PowerSeries.mk fun a => ent h.xM t (N - (t + c) + a) with hx
  have Rlow : ∀ k < t, coeff k (R - 1) = 0 := by
    have : X ^ t ∣ R - 1 := by
      have e : R - 1 = (uS h.right - uS h.left) * (uS h.left)⁻¹ := by
        rw [hR, sub_mul, inv h.left]
      rw [e]
      exact (dvd_of _ _ fun k hk => by
        rw [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, lag k hk]).mul_right _
    exact PowerSeries.X_pow_dvd_iff.1 this
  have R0 : PowerSeries.constantCoeff R = 1 := by
    have := Rlow 0 ht
    rw [map_sub, PowerSeries.coeff_one, if_pos rfl,
      PowerSeries.coeff_zero_eq_constantCoeff_apply] at this
    exact sub_eq_zero.1 this
  have row : ∀ i < t, coeff i (x * wS h.left) = α * coeff i (wS hc.left) := by
    intro i hi
    set ℓ : ℕ+ := ⟨t + c - i, by omega⟩ with hℓ
    have hℓv : (ℓ : ℕ) = t + c - i := rfl
    have hr := h.log_row ℓ (by omega) (i := t) (by omega)
    -- the left side is the derivative of `S[t]`
    have left : coeff t (qS h.right ℓ) - coeff t (qS h.left ℓ) = dh ℓ (coeff t R) := by
      have eR : uS h.right = R * uS h.left := by
        rw [hR, mul_assoc, mul_comm (uS h.left)⁻¹, inv h.left, mul_one]
      have Ri : R * R⁻¹ = 1 :=
        PowerSeries.mul_inv_cancel _ (by rw [R0]; exact one_ne_zero)
      have q : qS h.right ℓ = qS h.left ℓ + dS ℓ R * R⁻¹ := by
        have eG : qS h.right ℓ * uS h.right = dS ℓ (uS h.right) := by
          rw [qS, mul_assoc, PowerSeries.inv_mul_cancel _ (uS_ne_zero h.right), mul_one]
        have eF : qS h.left ℓ * uS h.left = dS ℓ (uS h.left) := by
          rw [qS, mul_assoc, PowerSeries.inv_mul_cancel _ (uS_ne_zero h.left), mul_one]
        have main : qS h.right ℓ * (R * uS h.left)
            = (qS h.left ℓ + dS ℓ R * R⁻¹) * (R * uS h.left) := by
          rw [← eR, eG]
          conv_lhs => rw [eR, dS_mul]
          rw [← eF, eR]
          linear_combination (-(dS ℓ R * uS h.left)) * Ri
        refine mul_right_cancel₀ (b := R * uS h.left) ?_ main
        rw [← eR]
        intro h0
        exact uS_ne_zero h.right (by rw [h0, map_zero])
      have low : ∀ k < t, coeff k (dS ℓ R) = 0 := fun k hk => by
        have := Rlow k hk
        rw [map_sub, sub_eq_zero] at this
        rw [dS, PowerSeries.coeff_mk, this, PowerSeries.coeff_one]
        split_ifs
        · exact dh_one ℓ
        · exact dh_zero ℓ
      have top : coeff t (dS ℓ R * R⁻¹) = coeff t (dS ℓ R) := by
        have : coeff t (dS ℓ R * (R⁻¹ - 1)) = 0 := by
          have h1 : ∀ k < 1, coeff k (R⁻¹ - 1) = 0 := fun k hk => by
            rw [show k = 0 by omega, map_sub, PowerSeries.coeff_zero_eq_constantCoeff_apply,
              PowerSeries.constantCoeff_inv, R0, inv_one, PowerSeries.coeff_one, if_pos rfl,
              sub_self]
          exact coeff_mul_eq_zero_below low h1 t (by omega)
        rw [mul_sub, mul_one, map_sub, sub_eq_zero] at this
        exact this
      rw [q, map_add, add_sub_cancel_left, top, dS, PowerSeries.coeff_mk]
    rw [left, value, dh_mul, const ℓ (by omega) (by omega), zero_mul, zero_add,
      dh_chi_eq_pairedW hc.left ℓ (by rw [hc.span_left]; omega), hc.span_left,
      show t + c - (ℓ : ℕ) = i by omega, ← coeff_wS] at hr
    rw [hr, show N - (ℓ : ℕ) + 1 = N - (t + c) + (i + 1) by omega, Finset.sum_range_add,
      Finset.sum_eq_zero fun a ha => by rw [first a (Finset.mem_range.1 ha), zero_mul], zero_add,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha
    rw [hx, PowerSeries.coeff_mk, show N - (ℓ : ℕ) - (N - (t + c) + a) = i - a by omega]
  have series : X ^ t ∣ x - PowerSeries.C α * (wS hc.left * (wS h.left)⁻¹) := by
    have h1 : X ^ t ∣ x * wS h.left - PowerSeries.C α * wS hc.left :=
      dvd_of _ _ fun k hk => by rw [row k hk, PowerSeries.coeff_C_mul]
    have w0 : wS h.left * (wS h.left)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (constantCoeff_wS _)
    have e : x - PowerSeries.C α * (wS hc.left * (wS h.left)⁻¹)
        = (x * wS h.left - PowerSeries.C α * wS hc.left) * (wS h.left)⁻¹ := by
      linear_combination (-x) * w0
    rw [e]
    exact h1.mul_right _
  have := of_dvd _ _ series j hj
  rw [hx, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, compensator j hj] at this
  exact this

/-- The unit assertion of `lem:cap-input`: when the positive grades below `b` of the contrast
vanish and `α ≠ 0`, `U_Z = U_P` through `z^(b-1)`. -/
theorem cap_unit {P Z : Diagram} (hP : IsConnectedSkew P) (hZ : IsConnectedSkew Z) {b : ℕ}
    (α : HField) (hα : α ≠ 0) (row : ℕ → HField)
    (amp : ∀ j < b, row j = α * coeff j (uS hZ * (uS hP)⁻¹)) (zero : ∀ j, 0 < j → j < b → row j = 0)
    (j : ℕ) (hj : j < b) : coeff j (uS hZ * (uS hP)⁻¹) = coeff j 1 := by
  rcases Nat.eq_zero_or_pos j with rfl | h
  · have u : ∀ {A : Diagram} (hA : IsConnectedSkew A), PowerSeries.constantCoeff (uS hA) = 1 :=
      fun hA => by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, uS, PowerSeries.coeff_mk, uA_zero]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_inv,
      u hZ, u hP, inv_one, mul_one, PowerSeries.coeff_zero_one]
  · rw [PowerSeries.coeff_one, if_neg h.ne']
    have := amp j hj
    rw [zero j h hj] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hα

/-- The hypotheses of `cap_amplitude` are consistent: on a literal pair, with `P = Z = F`,
`c = 0` and `α = 0`. -/
example {F : Diagram} (hF : IsConnectedSkew F) (ht : 0 < span F) :
    ∀ j < span F, ent (Coequal.xM (N := span F) ⟨hF, hF, rfl, rfl⟩) (span F)
      (span F - (span F + 0) + j) = 0 * coeff j (uS hF * (uS hF)⁻¹) := by
  have h : Coequal F F (span F) := ⟨hF, hF, rfl, rfl⟩
  have z : h.xM = 0 := by simp [Coequal.xM]
  have zent : ∀ i j, ent h.xM i j = 0 := fun i j => by
    rw [z]; unfold ent; split_ifs <;> rfl
  refine (cap_amplitude (c := 0) h h ht le_rfl (fun _ _ => rfl) 0 ?_ (fun ℓ _ _ => dh_zero ℓ)
    (fun a _ => zent _ _) (fun _ _ => rfl) (fun _ _ => rfl)).2
  rw [PowerSeries.mul_inv_cancel _ (uS_ne_zero hF), PowerSeries.coeff_one, zero_mul]
  exact if_neg ht.ne'

end SkewExistenceAyb.Layers
