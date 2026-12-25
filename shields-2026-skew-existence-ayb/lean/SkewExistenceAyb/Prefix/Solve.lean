/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Reach.Response

/-!
# The two proper solves on common tests

Formalizes, in the proof of `lem:principal-prefix` of `shields-2026-skew-existence-ayb.tex`, the
identity `H w = -(R - 1) / U_{F*}` on the common tests, for the response `w` at any column `a`.
With `h.response a = z^a w` it reads `H (z^a w) = -z^a (R - 1) / U_{F*}` at the common tests.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words Matrix
open PowerSeries (coeff X)

variable {N a : ℕ}

/-- The column of `C_A` through the proper inverse:
`U_A ∑_i [C_A]_{ia} z^i = -L_A (z^a / U_{A*})` modulo `z^{N+1}`. -/
theorem vec_uS_mul_kernelColumn {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N)
    (haN : a ≤ N) :
    vec N (uS hA * kernelColumn hA hN a)
      = -(lM hA hN *ᵥ vec N (X ^ a * (uS (isConnectedSkew_rotate hA))⁻¹)) := by
  set g : PowerSeries HField := X ^ a * (uS (isConnectedSkew_rotate hA))⁻¹ with hg
  have ccU : PowerSeries.constantCoeff (uS hA) ≠ 0 := by
    rw [uS, PowerSeries.constantCoeff_mk, uA_zero]; exact one_ne_zero
  have inv : uS hA * (wS hA)⁻¹ = (uS (isConnectedSkew_rotate hA))⁻¹ := by
    rw [wS, PowerSeries.mul_inv_rev, mul_left_comm, uS_mul_inv, mul_one]
  have ev : ∀ (m : ℕ) (hm : m < N + 1), eVec N m = Pi.single ⟨m, hm⟩ 1 :=
    fun m hm => eVec_eq_single ⟨m, hm⟩
  -- the column of `C_A` is `-U_A^{-1} L_A g`
  have col : ∀ i : Fin (N + 1), vec N (kernelColumn hA hN a) i
      = -(toep N (uS hA)⁻¹ *ᵥ (lM hA hN *ᵥ vec N g)) i := by
    intro i
    have e1 : hankelInv N (wS hA) *ᵥ eVec N (N - a) = vec N ((wS hA)⁻¹ * X ^ a) := by
      rw [ev (N - a) (by omega), mulVec_single_one, ← toep_mulVec_vec]
      funext j
      change hankelInv N (wS hA) j ⟨N - a, by omega⟩ = (toep N (wS hA)⁻¹ *ᵥ eVec N a) j
      rw [ev a (by omega), mulVec_single_one]
      change toep N (wS hA)⁻¹ j (Fin.rev ⟨N - a, by omega⟩) = toep N (wS hA)⁻¹ j ⟨a, by omega⟩
      congr 1
      ext
      simp only [Fin.val_rev]
      omega
    have e2 : cM hA hN *ᵥ eVec N (N - a)
        = -(toep N (uS hA)⁻¹ *ᵥ (lM hA hN *ᵥ vec N g)) := by
      rw [cM, ← mulVec_mulVec, e1, qM, neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
        toep_mulVec_vec (uS hA), ← mul_assoc, inv, mul_comm (uS _)⁻¹, hg]
    have e3 := congrFun e2 i
    rw [ev (N - a) (by omega), mulVec_single_one] at e3
    change coeff i.val (kernelColumn hA hN a) = _
    rw [kernelColumn, PowerSeries.coeff_mk, ent_of_lt _ i.isLt (show N - a < N + 1 by omega)]
    exact e3
  change _ = -(lM hA hN *ᵥ vec N g)
  rw [← toep_mulVec_vec, show vec N (kernelColumn hA hN a)
    = -(toep N (uS hA)⁻¹ *ᵥ (lM hA hN *ᵥ vec N g)) from funext col, mulVec_neg,
    mulVec_mulVec, toep_mul, PowerSeries.mul_inv_cancel _ ccU, toep_one, one_mulVec]

/-- `U_A ∑_i [C_A]_{ia} z^i` is supported on `Y_A`. -/
theorem coeff_uS_mul_kernelColumn_eq_zero {A : Diagram} (hA : IsConnectedSkew A)
    (hN : span A = N) (haN : a ≤ N) {k : ℕ} (hkN : k ≤ N) (hk : k ∉ boundaryY A) :
    coeff k (uS hA * kernelColumn hA hN a) = 0 := by
  have e := congrFun (vec_uS_mul_kernelColumn hA hN haN) ⟨k, by omega⟩
  have z : (lM hA hN *ᵥ vec N (X ^ a * (uS (isConnectedSkew_rotate hA))⁻¹)) ⟨k, by omega⟩
      = 0 := by
    rw [mulVec, dotProduct]
    exact Finset.sum_eq_zero fun x _ => by
      rw [(isProperInv_lM hA hN).row_eq_zero (y := ⟨k, by omega⟩) (fun c => hk c.1), zero_mul]
  rw [Pi.neg_apply, z, neg_zero] at e
  exact e

/-- **One proper solve**: `H (U_A ∑_i [C_A]_{ia} z^i) = -z^a / U_{A*}` at the proper tests. -/
theorem coeff_heat_kernelColumn {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N)
    (haN : a ≤ N) {k : ℕ} (hk : k ∈ boundaryX A) (hkN : k < N) :
    coeff k (hS * (uS hA * kernelColumn hA hN a))
      = -coeff k (X ^ a * (uS (isConnectedSkew_rotate hA))⁻¹) := by
  set g : PowerSeries HField := X ^ a * (uS (isConnectedSkew_rotate hA))⁻¹ with hg
  have colV : vec N (uS hA * kernelColumn hA hN a) = -(lM hA hN *ᵥ vec N g) :=
    vec_uS_mul_kernelColumn hA hN haN
  have solve : toep N hS *ᵥ (lM hA hN *ᵥ vec N g) = (toep N hS * lM hA hN) *ᵥ vec N g :=
    mulVec_mulVec _ _ _
  have := congrFun (toep_mulVec_vec (N := N) hS (uS hA * kernelColumn hA hN a))
    ⟨k, by omega⟩
  rw [colV, mulVec_neg, solve] at this
  change -(∑ x, (toep N hS * lM hA hN) ⟨k, by omega⟩ x * vec N g x)
    = coeff k (hS * (uS hA * kernelColumn hA hN a)) at this
  have P := isProperInv_lM hA hN
  rw [← this, Finset.sum_eq_single ⟨k, by omega⟩]
  · rw [P.right _ _ hk (show k ≠ N by omega) hk (show k ≠ N by omega), one_apply_eq, one_mul]
    rfl
  · intro x _ hx
    by_cases t : x.val ∈ boundaryX A ∧ x.val ≠ N
    · rw [P.right _ _ hk (show k ≠ N by omega) t.1 t.2, one_apply_ne (Ne.symm hx), zero_mul]
    · have : (toep N hS * lM hA hN) ⟨k, by omega⟩ x = 0 := by
        rw [mul_apply]
        exact Finset.sum_eq_zero fun y _ => by rw [P.col_eq_zero t, mul_zero]
      rw [this, zero_mul]
  · exact fun c => absurd (Finset.mem_univ _) c

/-- **`H w = -(R - 1) / U_{F*}` on the common tests.** -/
theorem Coequal.coeff_heat_response {F G : Diagram} (h : Coequal F G N) (haN : a ≤ N) {k : ℕ}
    (hkF : k ∈ boundaryX F) (hkG : k ∈ boundaryX G) (hkN : k < N) :
    coeff k (hS * h.response a)
      = -coeff k (X ^ a * ((h.ratio - 1) * (uS (isConnectedSkew_rotate h.left))⁻¹)) := by
  have ccG : PowerSeries.constantCoeff (wS h.right) ≠ 0 := by
    rw [wS, map_mul, uS, uS, PowerSeries.constantCoeff_mk, PowerSeries.constantCoeff_mk, uA_zero,
      uA_zero, mul_one]; exact one_ne_zero
  have ccF : PowerSeries.constantCoeff (wS h.left) ≠ 0 := by
    rw [wS, map_mul, uS, uS, PowerSeries.constantCoeff_mk, PowerSeries.constantCoeff_mk, uA_zero,
      uA_zero, mul_one]; exact one_ne_zero
  have W := toep_wS_eq h.left h.right h.schur h.span_left
  have Winv := toep_inv_congr (constantCoeff_wS h.left) (constantCoeff_wS h.right) W
  have agreeW : ∀ n ≤ N, coeff n (wS h.right)⁻¹ = coeff n (wS h.left)⁻¹ := by
    intro n hn
    have := congrFun (congrFun Winv ⟨n, by omega⟩) 0
    simpa [toep] using this.symm
  have invG : (uS (isConnectedSkew_rotate h.right))⁻¹ = uS h.right * (wS h.right)⁻¹ := by
    rw [wS, PowerSeries.mul_inv_rev, mul_left_comm, uS_mul_inv, mul_one]
  have invF : h.ratio * (uS (isConnectedSkew_rotate h.left))⁻¹ = uS h.right * (wS h.left)⁻¹ := by
    rw [wS, PowerSeries.mul_inv_rev, Coequal.ratio]
    ring
  have key : coeff k (X ^ a * (uS (isConnectedSkew_rotate h.right))⁻¹)
      = coeff k (X ^ a * (h.ratio * (uS (isConnectedSkew_rotate h.left))⁻¹)) := by
    rw [invG, invF]
    exact (Agree.mul (n := N) (f := (X : PowerSeries HField) ^ a) (f' := X ^ a) (fun _ _ => rfl)
      (Agree.mul (n := N) (f := uS h.right) (f' := uS h.right) (fun _ _ => rfl) agreeW))
      k (by omega)
  rw [Coequal.response, mul_sub, map_sub,
    coeff_heat_kernelColumn h.right h.span_right haN hkG hkN,
    coeff_heat_kernelColumn h.left h.span_left haN hkF hkN, key, sub_mul, one_mul, mul_sub,
    map_sub]
  ring

end SkewExistenceAyb
