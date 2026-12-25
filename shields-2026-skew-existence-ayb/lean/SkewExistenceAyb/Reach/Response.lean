/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Reach.PrincipalSquare

/-!
# The response at a scalar switch

Formalizes, in the proof of `lem:principal-prefix` of `shields-2026-skew-existence-ayb.tex`, the
first identity for the response `w = z^{-a} (L_F(z^a / U_{F*}) - L_G(z^a / U_{G*}))` at a scalar
switch `a = u p`: there is no earlier term, and `w = k_a U_F T^u` through `c`.

The response is written with the individual kernels: by `eq:individual`,
`L_A(z^a / U_{A*}) = -U_A ∑_i [C_A]_{ia} z^i`, so `z^a w = U_G ∑ [C_G]_{ia} z^i -
U_F ∑ [C_F]_{ia} z^i`.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words Matrix
open PowerSeries (coeff X)

variable {N p M c a : ℕ}

/-- `∑_i [C_A]_{ia} z^i`. -/
noncomputable def kernelColumn {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N) (a : ℕ) :
    PowerSeries HField :=
  PowerSeries.mk fun i => ent (cM hA hN) i (N - a)

theorem X_pow_dvd_kernelColumn {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N)
    (cut : IsCut A (a - 1)) (ha : 0 < a) (haN : a ≤ N) :
    (X : PowerSeries HField) ^ a ∣ kernelColumn hA hN a := by
  refine PowerSeries.X_pow_dvd_iff.mpr fun i hi => ?_
  rw [kernelColumn, PowerSeries.coeff_mk]
  exact cM_eq_zero_of_cut hA hN cut (by omega) (by omega) haN

namespace Coequal

variable {F G : Diagram}

/-- `z^a w`, the response at the column `a`. -/
noncomputable def response (h : Coequal F G N) (a : ℕ) : PowerSeries HField :=
  uS h.right * kernelColumn h.right h.span_right a
    - uS h.left * kernelColumn h.left h.span_left a

/-- There is no response before `a`. -/
theorem X_pow_dvd_response (h : Coequal F G N) (cutF : IsCut F (a - 1)) (cutG : IsCut G (a - 1))
    (ha : 0 < a) (haN : a ≤ N) : (X : PowerSeries HField) ^ a ∣ h.response a :=
  dvd_sub ((X_pow_dvd_kernelColumn h.right h.span_right cutG ha haN).mul_left _)
    ((X_pow_dvd_kernelColumn h.left h.span_left cutF ha haN).mul_left _)

end Coequal

namespace PrincipalSquare

variable {F G : Diagram} {h : Coequal F G N} {φ V : PowerSeries HField}

/-- **The response through `c`**: at a scalar switch `a = u p`, `u ≤ M - 2`,
`w[s] = k_a (U_F T^u)[s]` for `s ≤ c`. -/
theorem coeff_response (H : PrincipalSquare h p M c φ V) {u : ℕ} (hu : 1 ≤ u)
    (huM : u + 2 ≤ M) (cutF : IsCut F (u * p - 1)) (cutG : IsCut G (u * p - 1)) {s : ℕ}
    (hs : s ≤ c) :
    coeff (u * p + s) (h.response (u * p))
      = h.diagK (u * p) * coeff s (uS h.left * (V ^ p) ^ u) := by
  have hp := H.pos
  have hcp := H.lt_lag
  have hup : p ≤ u * p := Nat.le_mul_of_pos_left p hu
  have h2 : u * p + 2 * p ≤ N := by
    rw [H.span_eq, ← add_mul]; exact Nat.mul_le_mul_right p huM
  set a := u * p with ha
  set CF := kernelColumn h.left h.span_left a with hCF
  set CG := kernelColumn h.right h.span_right a with hCG
  have split : h.response a
      = uS h.left * ((CG - CF) + (h.ratio - 1) * CG) := by
    have e : uS h.left * h.ratio = uS h.right := by
      rw [Coequal.ratio, mul_left_comm, uS_mul_inv, mul_one]
    rw [Coequal.response, ← e]; ring
  have R1 : (X : PowerSeries HField) ^ p ∣ h.ratio - 1 := by
    refine PowerSeries.X_pow_dvd_iff.mpr fun d hd => ?_
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · rw [map_sub, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        ActiveFirst.constantCoeff_ratio, PowerSeries.coeff_one, ite_eq_left rfl, sub_self]
    · rw [map_sub, H.toActiveFirst.coeff_ratio_low hd0 hd, PowerSeries.coeff_one,
        ite_eq_right hd0.ne', sub_zero]
  have high : (X : PowerSeries HField) ^ (p + a) ∣ (h.ratio - 1) * CG := by
    rw [pow_add]
    exact mul_dvd_mul R1 (X_pow_dvd_kernelColumn _ _ cutG (by omega) (by omega))
  -- the column of `[X]`
  have col : ∀ t ≤ s, coeff (a + t) (CG - CF) = h.diagK a * coeff t ((V ^ p) ^ u) := by
    intro t ht
    rw [map_sub, hCG, hCF, kernelColumn, kernelColumn, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, ← h.ent_xM]
    have := H.entry_grid (i := a + t) (u := u) hu (by omega) (by omega) (by omega)
    rwa [← ha, Nat.add_sub_cancel_left] at this
  have colLow : (X : PowerSeries HField) ^ a ∣ CG - CF :=
    dvd_sub (X_pow_dvd_kernelColumn _ _ cutG (by omega) (by omega))
      (X_pow_dvd_kernelColumn _ _ cutF (by omega) (by omega))
  obtain ⟨Y, hY⟩ := colLow
  have agree : Agree s Y (PowerSeries.C (h.diagK a) * (V ^ p) ^ u) := by
    intro t ht
    have := col t ht
    rw [hY, add_comm a, PowerSeries.coeff_X_pow_mul] at this
    rw [this, PowerSeries.coeff_C_mul]
  have zero : coeff (a + s) (uS h.left * ((h.ratio - 1) * CG)) = 0 :=
    PowerSeries.X_pow_dvd_iff.mp (high.mul_left _) _ (by omega)
  rw [split, mul_add, map_add, zero, add_zero, hY, mul_left_comm, add_comm a,
    PowerSeries.coeff_X_pow_mul]
  have := (Agree.mul (n := s) (f := uS h.left) (f' := uS h.left) (fun _ _ => rfl) agree) s le_rfl
  rw [this, mul_left_comm, PowerSeries.coeff_C_mul]

end PrincipalSquare

end SkewExistenceAyb
